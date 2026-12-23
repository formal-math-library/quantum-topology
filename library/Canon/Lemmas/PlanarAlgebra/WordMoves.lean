/-
Isotopies of lists of slices: blocks that pass each other.
-/
import Canon.Lemmas.PlanarAlgebra.Isotopy

/-!
# Moves on lists of slices

A block of slices may be moved below any list of slices that lie on its right.
-/

namespace PlanarAlgebraB

universe u

variable {L : ℕ → Type u}

/-- A slice is a cup, a cap, or has as many end points above as below. -/
theorem Slice.top_bot_cases (g : Slice L) :
    (g.top = 2 ∧ g.bot = 0) ∨ (g.top = 0 ∧ g.bot = 2) ∨ g.top = g.bot := by
  rcases g with ⟨i, (_ | _) | x⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr rfl)

/-- A block of slices may be moved below a list of slices that lie on its right: the list
moves above the block, its positions changing by the number of strings that the block adds. -/
theorem IsotopicB.block_up_list {s s' : Bool} {a b : ℕ} (t : List (Slice L)) {a' b' : ℕ}
    (ht : Valid s' a' t b') (r u v : List (Slice L))
    (hw : Valid s a (u ++ (t ++ r.map (Slice.shift b')) ++ v) b) :
    IsotopicB s a b (u ++ (t ++ r.map (Slice.shift b')) ++ v)
      (u ++ (r.map (Slice.shift a') ++ t) ++ v) := by
  induction r generalizing u with
  | nil =>
    have e : u ++ (t ++ ([] : List (Slice L)).map (Slice.shift b')) ++ v
        = u ++ (([] : List (Slice L)).map (Slice.shift a') ++ t) ++ v := by simp
    rw [e]
    exact Relation.EqvGen.refl _
  | cons ρ r ih =>
    rcases ρ with ⟨q, κ⟩
    have e₁ : u ++ (t ++ ((q, κ) :: r).map (Slice.shift b')) ++ v
        = u ++ (t.map (Slice.shift 0) ++ [(0 + b' + q, κ)]) ++ (r.map (Slice.shift b') ++ v) := by
      rw [map_shift_zero, Nat.zero_add]
      simp [Slice.shift]
    rw [e₁] at hw ⊢
    have h₁ := IsotopicB.block_up t 0 q κ ht u (r.map (Slice.shift b') ++ v) hw
    have hw₁ := (IsotopicB.valid_iff h₁).1 hw
    have e₂ : u ++ ((0 + a' + q, κ) :: t.map (Slice.shift 0)) ++ (r.map (Slice.shift b') ++ v)
        = (u ++ [(a' + q, κ)]) ++ (t ++ r.map (Slice.shift b')) ++ v := by
      rw [map_shift_zero, Nat.zero_add]
      simp
    rw [e₂] at h₁ hw₁
    have h₂ := ih (u ++ [(a' + q, κ)]) hw₁
    have e₃ : (u ++ [(a' + q, κ)]) ++ (r.map (Slice.shift a') ++ t) ++ v
        = u ++ (((q, κ) :: r).map (Slice.shift a') ++ t) ++ v := by
      simp [Slice.shift]
    rw [e₃] at h₂
    exact Relation.EqvGen.trans _ _ _ h₁ h₂

end PlanarAlgebraB
