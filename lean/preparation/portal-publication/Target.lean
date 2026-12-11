import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let Move := Bool × ℕ
    let Position := ℕ → ℕ
    let Game := List Move
    let initial : ℕ → Position := fun N i => if i = 1 then N else 0
    let inputs : Move → ℕ × ℕ := fun move =>
      if move.1 then (move.2, move.2) else (max 1 (move.2 - 1), move.2)
    let legalMoves : ℕ → Position → Finset Move := fun N position =>
      ((Finset.univ : Finset Bool).product (Finset.Icc 1 N)).filter fun move =>
        (move.1 = false ∨ 2 ≤ move.2) ∧
          (let consumed := inputs move
           if consumed.1 = consumed.2 then 2 ≤ position consumed.1
           else 0 < position consumed.1 ∧ 0 < position consumed.2)
    let unitAt : ℕ → ℕ → ℕ := fun i j => if i = j then 1 else 0
    let advance : Position → Move → Position := fun position move i =>
      let consumed := inputs move
      let removed := unitAt i consumed.1 + unitAt i consumed.2
      let added := unitAt i (move.2 + 1) +
        (if move.1 then unitAt i (max 1 (move.2 - 2)) else 0)
      position i - removed + added
    let weight : ℕ → Game → ℝ := fun N game =>
      let step : Position × ℝ → Move → Position × ℝ := fun current move =>
        let moves := legalMoves N current.1
        if move ∈ moves then (advance current.1 move, current.2 / (moves.card : ℝ))
        else (current.1, 0)
      let finalPositionAndWeight := List.foldl step (initial N, 1) game
      if (legalMoves N finalPositionAndWeight.1).card = 0 then finalPositionAndWeight.2
      else 0
    let probability : ℕ → Set Game → ℝ := fun N event =>
      tsum fun game : Game => if game ∈ event then weight N game else 0
    let splitAt : Game → ℕ → Bool := fun game i =>
      if i = 0 then false else
        match game[i - 1]? with
        | some move => move.1
        | none => false
    let determinedBy : (ℕ → Prop) → Set Game → Prop := fun indices event =>
      ∀ g h : Game, (∀ i : ℕ, indices i → splitAt g i = splitAt h i) →
        (g ∈ event ↔ h ∈ event)
    let alpha : ℕ → ℕ → ℝ := fun N k =>
      sSup {x : ℝ | ∃ (m : ℕ) (A B : Set Game),
        determinedBy (fun i => 1 ≤ i ∧ i ≤ m) A ∧
        determinedBy (fun i => 1 ≤ i ∧ m + k ≤ i) B ∧
        x = |probability N (A ∩ B) - probability N A * probability N B|}
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ N : ℕ,
        let term : ℕ → ℝ := fun k =>
          ((k : ℝ) + 1) ^ (2 : ℕ) * Real.rpow (alpha N k) (δ / (4 + δ))
        Summable term ∧ tsum term < C
