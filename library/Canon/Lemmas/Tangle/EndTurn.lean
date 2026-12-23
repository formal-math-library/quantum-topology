/-
The turn about the region outside the strip.
-/
import Canon.Lemmas.Tangle.Pieces

/-!
# The turn about the region outside the strip

## Main results

* `Equiv.Perm.SameCycle.apply_eq_of_invariant`
* `finRotate_invariant_const`
* `TangleB.RawPD.sameCycle_rotPerm_inr`
-/

open Equiv

/-- A function that is invariant under a permutation is constant on its cycles. -/
theorem Equiv.Perm.SameCycle.apply_eq_of_invariant {α K : Type*} [Finite α] {f : Perm α}
    {u : α → K} (hu : ∀ d, u (f d) = u d) {x y : α} (h : f.SameCycle x y) : u x = u y := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  induction i with
  | zero => exact Eq.refl _
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, hu]
    exact ih ⟨i, Eq.refl _⟩

/-- A function on `Fin n` that is invariant under the rotation is constant. -/
theorem finRotate_invariant_const {n : ℕ} {K : Type*} (u : Fin n → K)
    (h : ∀ i, u (finRotate n i) = u i) (i j : Fin n) : u i = u j := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have key : ∀ k (hk : k < m + 1), u ⟨k, hk⟩ = u 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h1 := h ⟨k, by omega⟩
        rw [finRotate_of_lt (by omega)] at h1
        rw [h1]
        exact ih _
    exact (key i.1 i.2).trans (key j.1 j.2).symm

namespace TangleB

namespace RawPD

variable {a b : ℕ} (D : RawPD a b)

/-! ### The checkerboard colouring of a planar code -/

/-- The end points form one cycle of the turn about the region outside the strip. -/
theorem sameCycle_rotPerm_inr (p q : Fin a ⊕ Fin b) :
    D.rotPerm.SameCycle (Sum.inr p) (Sum.inr q) := by
  have h := finRotate_invariant_const (fun i : Fin (a + b) =>
    Quotient.mk (Perm.SameCycle.setoid D.rotPerm) (Sum.inr ((boundaryEquiv a b).symm i))) ?_
    (boundaryEquiv a b p) (boundaryEquiv a b q)
  · have h' : D.rotPerm.SameCycle
        (Sum.inr ((boundaryEquiv a b).symm (boundaryEquiv a b p)))
        (Sum.inr ((boundaryEquiv a b).symm (boundaryEquiv a b q))) := Quotient.exact h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  · intro i
    refine Quotient.sound ⟨1, ?_⟩
    rw [zpow_one, rotPerm_apply_inr, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

end RawPD

end TangleB
