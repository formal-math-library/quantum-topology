import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic.Push

/-!
# Objects without maps of negative degree
-/

open CategoryTheory Limits

/-- Let there be no maps of negative degree between the objects with the property `P`. If an object
is not zero, then at most one of its shifts has the property `P`. -/
theorem WebsterWilliamson.eq_of_prop_shift {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {P : ObjectProperty C}
    (h : ∀ {K L : C}, P K → P L → ∀ {a : ℤ}, a < 0 → ∀ f : K ⟶ L⟦a⟧, f = 0) {K : C}
    (hK : ¬ IsZero K) {a b : ℤ} (ha : P (K⟦a⟧)) (hb : P (K⟦b⟧)) : a = b := by
  have key {a b : ℤ} (ha : P (K⟦a⟧)) (hb : P (K⟦b⟧)) : b ≤ a := by
    by_contra! hab
    let e := (shiftFunctorAdd' C b (a - b) a (by lia)).app K
    have := h ha hb (by lia) e.hom
    exact hK (((shiftFunctor _ (-a)).map_isZero ((IsZero.iff_id_eq_zero _).2 (by
      rw [← e.hom_inv_id, this, zero_comp]))).of_iso
        ((shiftFunctorCompIsoId _ a (-a) (by simp)).symm.app K))
  exact (key hb ha).antisymm (key ha hb)
