import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Canon.Other.Proofs.Lemmas.HopfAlgebra.ReverseRMatrix

/-!
# The ribbon element of the reverse structure

The inverse of a ribbon element for `R` is a ribbon element for `R₂₁⁻¹`.
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The inverse of a ribbon element for `R` is a ribbon element for `R₂₁⁻¹`. -/
theorem IsRibbonElement.reverse (hv : IsRibbonElement R v) :
    IsRibbonElement hv.isUniversalRMatrix.reverseElement ((hv.isUnit.unit⁻¹ : Hˣ) : H) := by
  have hR := hv.isUniversalRMatrix
  set w : H := ((hv.isUnit.unit⁻¹ : Hˣ) : H) with hw
  have hvw : v * w = 1 := hv.isUnit.mul_val_inv
  have hwv : w * v = 1 := hv.isUnit.val_inv_mul
  have hwc : ∀ x : H, w * x = x * w := fun x =>
    (Commute.units_inv_left (u := hv.isUnit.unit) (hv.mem_center x)).eq
  have hD := hR.drinfeldElement_reverse
  set u := drinfeldElement R with hu
  set u' := drinfeldElement hR.reverseElement with hu'
  have comm : ∀ a b : H, IsUnit a → (a * b = 1 ↔ b * a = 1) := by
    rintro _ b ⟨a, rfl⟩
    rw [Units.mul_eq_one_iff_inv_eq, Units.mul_eq_one_iff_eq_inv]
    exact eq_comm
  have hu0 : IsUnit u := hR.isUnit_drinfeldElement
  have hSu0 : IsUnit (antipode k u) := by
    obtain ⟨a, ha⟩ := hu0
    exact ⟨⟨antipode k (a : H), antipode k ((a⁻¹ : Hˣ) : H),
      by rw [← antipode_mul_antidistrib, Units.inv_mul, antipode_one],
      by rw [← antipode_mul_antidistrib, Units.mul_inv, antipode_one]⟩, by simp [ha]⟩
  have hSSu' : antipode k u' * u = 1 := by
    have h := congrArg (antipode k) hD
    rw [antipode_mul_antidistrib, antipode_one] at h
    -- `S² u = u`
    have hSS : antipode k (antipode k u) = u := by
      have := hR.drinfeldElement_mul u
      rw [← hu] at this
      exact (hR.isUnit_drinfeldElement.mul_right_cancel this).symm
    rw [hSS] at h
    exact (comm _ _ hu0).1 h
  refine ⟨hR.reverse, hwc, ?_, ?_, ?_, ?_⟩
  · refine left_inv_eq_right_inv (a := v * v) ?_ ?_
    · rw [mul_assoc, ← mul_assoc w v v, hwv, one_mul, hwv]
    · rw [hv.mul_self, ← hu, ← hu']
      have hd : antipode k u * u' = 1 := (comm _ _ hSu0).2 hD
      rw [mul_assoc, ← mul_assoc (antipode k u), hd, one_mul]
      exact (comm _ _ hu0).2 hSSu'
  · have h := congrArg (antipode k) hvw
    rw [antipode_mul_antidistrib, antipode_one, hv.antipode_eq] at h
    exact left_inv_eq_right_inv h hvw
  · have h := congrArg (counit (R := k) (A := H)) hvw
    rwa [Bialgebra.counit_mul, hv.counit_eq, one_mul, Bialgebra.counit_one] at h
  · set q : (H ⊗[k] H)ˣ := hR.isUnit.unit with hq
    have hqR : (q : H ⊗[k] H) = R := hR.isUnit.unit_spec
    have hM : monodromy hR.reverseElement * monodromy R = 1 := by
      have e : tensorFlip k hR.reverseElement = ((q⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) :=
        TensorProduct.comm_comm _ _ _ _
      rw [monodromy, monodromy, e, IsUniversalRMatrix.reverseElement, mul_assoc,
        ← mul_assoc (tensorFlip k _), ← map_mul, ← hq, ← hqR, Units.inv_mul, map_one, one_mul,
        Units.inv_mul]
    have hcw : comul (R := k) w = (w ⊗ₜ[k] w) * monodromy R := by
      refine (left_inv_eq_right_inv (a := comul (R := k) v) ?_ ?_).symm
      · rw [mul_assoc, hv.monodromy_mul_comul, Algebra.TensorProduct.tmul_mul_tmul, hwv]
        rfl
      · rw [← Bialgebra.comul_mul, hvw, Bialgebra.comul_one]
    have hcomm : ∀ z : H ⊗[k] H, z * (w ⊗ₜ[k] w) = (w ⊗ₜ[k] w) * z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hwc]
      | add a b ha hb => rw [add_mul, mul_add, ha, hb]
    rw [hcw, ← mul_assoc, hcomm, mul_assoc, hM, mul_one]

end Canon
