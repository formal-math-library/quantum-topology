import Canon.Lemmas.ClassicalLanglands.CurveField.DivisorClass
import Canon.MainEquivalence.RationalFrame

/-!
# Orders of differentials and expansions

At a rational point of a curve a differential is a multiple of the differential of a uniformiser.
Its order is that of the expansion of the coefficient.

## Main results

* `ClassicalLanglands.FunctionField.order_expansion`: the order of a rational function.
* `ClassicalLanglands.FunctionField.formOrder_smul_D`: the order of a differential.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet CurveField KaehlerDifferential

namespace ClassicalLanglands.FunctionField

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- **The order of a rational function** is that of its expansion. -/
theorem order_expansion {f : FunctionField X} (hf : f ≠ 0) :
    (expansion ht f).order = ord (place x) f := by
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact (ht.order_laurentExpansion hf).trans (CurveBridge.ord_toPlace X.hom
    ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩ f)

include ht in
/-- A uniformiser has order one. -/
theorem ord_ofGerm : ord (place x) (ofGerm t : FunctionField X) = 1 :=
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  (SatakeTheory.CoarseFunctor.isExpansion_laurentExpansion ht).1

/-- **The order of a differential** is that of the expansion of its coefficient. -/
theorem formOrder_smul_D [CharZero k] {f : FunctionField X} (hf : f ≠ 0) :
    formOrder (place x) (f • D k (FunctionField X) (ofGerm t)) = (expansion ht f).order := by
  have h := ord_ofGerm ht
  have h₀ := D_ne_zero_of_ord_eq_one (place x) h
  have ht₀ : (ofGerm t : FunctionField X) ≠ 0 := fun h' => by simp [h'] at h
  have h₁ : formOrder (place x) (D k (FunctionField X) (ofGerm t)) = 0 := by
    have h₁ (n : ℤ) : -formOrder (place x) (D k (FunctionField X) (ofGerm t)) ≤ n ↔ 0 ≤ n := by
      have h₂ := (smul_mem_regularForms_iff (place x) h₀ (ofGerm t ^ n)).symm.trans
        (smul_D_mem_regularForms_iff (place x) h (ofGerm t ^ n))
      rwa [mem_ordGE, or_iff_right (zpow_ne_zero _ ht₀), mem_ring_iff _ (zpow_ne_zero _ ht₀),
        ord_zpow, h, mul_one] at h₂
    have h₂ := (h₁ _).1 le_rfl
    have h₃ := (h₁ 0).2 le_rfl
    omega
  rw [← formDivisor_apply, formDivisor_smul hf h₀, Finsupp.add_apply, principal_apply,
    formDivisor_apply, h₁, add_zero, order_expansion ht hf]

end ClassicalLanglands.FunctionField
