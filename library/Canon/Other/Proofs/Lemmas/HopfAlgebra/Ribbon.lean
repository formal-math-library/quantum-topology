import Canon.Other.Proofs.HopfAlgebra.Ribbon

/-!
# The balanced element of a ribbon Hopf algebra is pivotal
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

lemma balancedElement_mul_ribbon {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) :
    balancedElement hv * v = drinfeldElement R := by
  rw [balancedElement, mul_assoc, hv.isUnit.val_inv_mul, mul_one]

/-- The balanced element is pivotal. -/
theorem isPivotalElement_balancedElement {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) :
    IsPivotalElement k (balancedElement hv) := by
  have hR := hv.isUniversalRMatrix
  have hg := balancedElement_mul_ribbon hv
  set g := balancedElement hv
  have hε : counit (R := k) g = 1 := by
    have h := congrArg (counit (R := k) (A := H)) hg
    rwa [Bialgebra.counit_mul, hv.counit_eq, mul_one, hR.counit_drinfeldElement] at h
  refine ⟨⟨hε, ?_⟩, fun x => ?_⟩
  · obtain ⟨q, hq⟩ : IsUnit (monodromy R) := (hR.isUnit.map (tensorFlip k)).mul hR.isUnit
    have hu := hR.comul_drinfeldElement_mul
    have hv' := hv.monodromy_mul_comul
    rw [← hq] at hu hv'
    have hcomm : ∀ z : H ⊗[k] H, z * (v ⊗ₜ[k] v) = (v ⊗ₜ[k] v) * z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hv.mem_center]
      | add a b ha hb => rw [add_mul, mul_add, ha, hb]
    have hΔv : comul v = (v ⊗ₜ[k] v) * ((q⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) := by
      rw [← hcomm, ← hv', Units.inv_mul_cancel_left]
    have hcv : IsUnit (comul (R := k) v) := hv.isUnit.map (Bialgebra.comulAlgHom k H)
    apply hcv.mul_right_cancel
    rw [← Bialgebra.comul_mul, hg, hΔv, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, hg,
      ← hu, Units.mul_inv_cancel_right]
  · apply hv.isUnit.mul_right_cancel
    rw [mul_assoc, ← hv.mem_center, ← mul_assoc, hg, hR.drinfeldElement_mul, mul_assoc, hg]

end Canon
