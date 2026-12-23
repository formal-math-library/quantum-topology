/-
Constants that are quotients of the values of a function.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Quot
import Mathlib.Data.Set.Basic

/-!
# Constants as quotients

## Main results

* `StatementNotions.BVBFV.exists_div_mem`: constants between the elements of a set that can be
  inverted and multiplied are quotients of the values of a function.
-/

namespace StatementNotions.BVBFV

/-- **Constants that can be inverted and multiplied are quotients** of a function. -/
theorem exists_div_mem {X K : Type*} [DivisionCommMonoid K] (T : X → X → Set K)
    (hinv : ∀ x y, ∀ t ∈ T x y, t⁻¹ ∈ T y x)
    (hmul : ∀ x y z, ∀ t ∈ T x y, ∀ s ∈ T y z, t * s ∈ T x z) :
    ∃ F : X → K, (∀ x, F x = 1 ∨ ∃ y, F x ∈ T y x) ∧
      ∀ x y, (T x y).Nonempty → F y / F x ∈ T x y := by
  classical
  have hrefl : ∀ x y, (T x y).Nonempty → (T y y).Nonempty := fun x y ⟨t, ht⟩ =>
    ⟨_, hmul y x y _ (hinv x y t ht) t ht⟩
  let s : Setoid X := ⟨fun x y => x = y ∨ (T x y).Nonempty, fun _ => Or.inl rfl, fun {x y} h =>
    h.imp Eq.symm fun ⟨t, ht⟩ => ⟨_, hinv x y t ht⟩, fun {x y z} h h' => by
      rcases h with rfl | ⟨t, ht⟩
      · exact h'
      · rcases h' with rfl | ⟨t', ht'⟩
        exacts [Or.inr ⟨t, ht⟩, Or.inr ⟨_, hmul x y z t ht t' ht'⟩]⟩
  let b : X → X := fun x => (Quotient.mk s x).out
  have hb : ∀ x, (T x x).Nonempty → (T (b x) x).Nonempty := fun x hx =>
    (Quotient.exact (Quotient.out_eq (Quotient.mk s x))).elim
      (fun h => (show b x = x from h).symm ▸ hx) id
  refine ⟨fun x => if h : (T (b x) x).Nonempty then h.some else 1, fun x => ?_, fun x y h => ?_⟩
  · dsimp only
    split_ifs with h
    exacts [Or.inr ⟨_, h.some_mem⟩, Or.inl rfl]
  · obtain ⟨t, ht⟩ := h
    have hy := hb y (hrefl x y ⟨t, ht⟩)
    have hx := hb x (hrefl y x ⟨_, hinv x y t ht⟩)
    have hxy : b x = b y := congrArg Quotient.out (Quotient.sound (s := s) (Or.inr ⟨t, ht⟩))
    dsimp only
    rw [dif_pos hx, dif_pos hy, div_eq_inv_mul]
    exact hmul x (b x) y _ (hinv _ _ _ hx.some_mem) _
      ((congrArg (T · y) hxy).superset hy.some_mem)

end StatementNotions.BVBFV
