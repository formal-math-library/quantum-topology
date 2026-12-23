/-
Invariants of the stacking procedure of `Canon.TemperleyLieb.Diagram`: a pairing with a set of
retired points, what one splice does to it, and what a whole run of splices does.
-/
import Canon.TemperleyLieb.Diagram
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Common

namespace TemperleyLiebB

variable {W : Type*} [DecidableEq W]

/-- `σ` is a pairing of the points outside `D`: an involution whose fixed points are exactly
the points of `D`. -/
def IsPairing (σ : W → W) (D : Set W) : Prop :=
  (∀ w, σ (σ w) = w) ∧ ∀ w, σ w = w ↔ w ∈ D

/-- A splice fixes the first of the two points that it joins. -/
theorem splice_left (σ : W → W) (y y' : W) : splice σ y y' y = y := by
  simp [splice]

/-- A splice fixes the second of the two points that it joins. -/
theorem splice_right (σ : W → W) (y y' : W) : splice σ y y' y' = y' := by
  simp [splice]

/-- Away from the two joined points and their partners a splice changes nothing. -/
theorem splice_of_ne {σ : W → W} {y y' w : W} (h1 : w ≠ y) (h2 : w ≠ y') (h3 : σ w ≠ y)
    (h4 : σ w ≠ y') : splice σ y y' w = σ w := by
  simp [splice, h1, h2, h3, h4]

/-- One splice keeps a pairing a pairing, and retires the two joined points. -/
theorem isPairing_splice {σ : W → W} {D : Set W} (h : IsPairing σ D) {y y' : W} (hy : y ∉ D)
    (hy' : y' ∉ D) (hne : y ≠ y') : IsPairing (splice σ y y') (insert y (insert y' D)) := by
  obtain ⟨hinv, hfix⟩ := h
  refine ⟨fun w => ?_, fun w => ?_⟩
  · unfold splice
    grind
  · unfold splice
    simp only [Set.mem_insert_iff]
    grind

/-- The points of a list of pairs. -/
def pairPoints (L : List (W × W)) : Set W :=
  {w | ∃ y ∈ L, w = y.1 ∨ w = y.2}

/-- A list of pairs of points may be joined in turn, starting from a pairing with retired set
`D`, when its points are distinct and none is retired. -/
def Joinable (D : Set W) : List (W × W) → Prop
  | [] => True
  | y :: L => y.1 ∉ D ∧ y.2 ∉ D ∧ y.1 ≠ y.2 ∧ Joinable (insert y.1 (insert y.2 D)) L

/-- The first component of one step of stacking. -/
theorem joinStep_fst (s : (W → W) × ℕ) (y : W × W) : (joinStep s y).1 = splice s.1 y.1 y.2 :=
  rfl

/-- The second component of one step of stacking. -/
theorem joinStep_snd (s : (W → W) × ℕ) (y : W × W) :
    (joinStep s y).2 = if s.1 y.1 = y.2 then s.2 + 1 else s.2 :=
  rfl

/-- Joining a list of pairs keeps a pairing a pairing and retires exactly their points. -/
theorem isPairing_foldl_joinStep (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L →
      IsPairing (L.foldl joinStep (σ, n)).1 (D ∪ pairPoints L) := by
  induction L with
  | nil =>
    intro σ n D h _
    have : D ∪ pairPoints ([] : List (W × W)) = D := by
      ext w; simp [pairPoints]
    rw [this]
    exact h
  | cons y L ih =>
    intro σ n D h hj
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have := ih (splice σ y.1 y.2) (if σ y.1 = y.2 then n + 1 else n) _
      (isPairing_splice h h1 h2 h3) h4
    have e : D ∪ pairPoints (y :: L) = insert y.1 (insert y.2 D) ∪ pairPoints L := by
      ext w
      simp only [pairPoints, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff,
        exists_eq_or_imp]
      grind
    rw [e]
    exact this

end TemperleyLiebB
