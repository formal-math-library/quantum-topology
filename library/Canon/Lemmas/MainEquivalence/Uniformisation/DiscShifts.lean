import Canon.Lemmas.MainEquivalence.Uniformisation.DualShift

/-!
# The change of the coordinate on the disc is invertible

## Main results

* `SatakeTheory.MainEquivalence.discShift_comp`: the change by `- c` is inverse to the change by `c`.
* `SatakeTheory.MainEquivalence.discOverMap_discShift`: at `ε = 0` nothing changes.
* `SatakeTheory.MainEquivalence.algHomEquivSpec_dualShift_comp`: the change on the punctured disc.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open scoped LaurentSeries PowerSeries

/-- For a constant `c` the map `f ↦ f - c D f` is inverse to `f ↦ f + c D f`. -/
theorem HopfAlgebra.flowAlong_comp {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {D : Derivation k R R} {c c' : R} (hc : c * c = 0) (hc' : c' * c' = 0) (h : c + c' = 0)
    (h' : D c' = 0) : (flowAlong D hc).comp (flowAlong D hc') = AlgHom.id k R := by
  refine AlgHom.ext fun f => ?_
  obtain rfl := eq_neg_of_add_eq_zero_left h
  simp only [AlgHom.comp_apply, flowAlong_apply, map_add, Derivation.leibniz, h', smul_eq_mul,
    AlgHom.id_apply]
  linear_combination (- D (D f)) * hc'

/-- The derivative of a power series is that of the Laurent series. -/
theorem LaurentSeries.derivationT_ofPowerSeries {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] (f : R⟦X⟧) :
    derivationT k R (f : R⸨X⸩) = (PowerSeries.derivationT k R f : R⟦X⟧) := by
  ext m
  rw [derivationT_apply, derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy m (-1) with h | rfl | h
  · rw [if_pos (by lia), if_pos (by lia), smul_zero]
  · simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by lia)
    rw [if_neg (by lia), if_neg (by lia), Int.natAbs_natCast]
    refine Eq.trans ?_ (PowerSeries.coeff_derivative f m).symm
    rw [zsmul_eq_mul, mul_comm]
    norm_cast

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {K : CommAlgCat.{u} k} {c c' : K}

/-- The change of the coordinate by `- c` is inverse to the change by `c`. -/
theorem discShift_comp (h : c + c' = 0) :
    discShift c ≫ discShift c' = 𝟙 (discOver k (dualNumbers K)) := by
  refine (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    (flowAlong_comp (C_inr_mul_self' c) (C_inr_mul_self' c') ?_ ?_)).trans algHomEquivSpec_id)
  · rw [← map_add, ← TrivSqZeroExt.inr_add, h, TrivSqZeroExt.inr_zero, map_zero]
  · simp [PowerSeries.derivationT]

/-- At `ε = 0` the coordinate does not change. -/
theorem discOverMap_discShift (c : K) :
    discOverMap (ofDualNumbers K) ≫ discShift c = discOverMap (ofDualNumbers K) := by
  have h : PowerSeries.mapAlgHom (ofDualNumbers K).hom
      (PowerSeries.C (TrivSqZeroExt.inr c : DualNumber K)) = 0 := by
    rw [PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
    exact map_zero _
  refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun f => ?_))
  rw [AlgHom.comp_apply, flowAlong_apply, map_add, map_mul, h, zero_mul, add_zero]

instance isIso_discShift (c : K) : IsIso (discShift c) :=
  ⟨discShift (-c), discShift_comp (add_neg_cancel c), discShift_comp (neg_add_cancel c)⟩

theorem dualShift_comp (h : c + c' = 0) : (dualShift c).comp (dualShift c') = AlgHom.id k _ := by
  refine flowAlong_comp (D := LaurentSeries.derivationT k (DualNumber K)) (C_inr_mul_self c)
    (C_inr_mul_self c') ?_ (derivative_C _)
  rw [← map_add, ← TrivSqZeroExt.inr_add, h, TrivSqZeroExt.inr_zero, map_zero]

instance isIso_dualShift (c : K) : IsIso (algHomEquivSpec (dualShift c) :
    puncturedDiscOver k (dualNumbers K) ⟶ puncturedDiscOver k (dualNumbers K)) :=
  ⟨algHomEquivSpec (dualShift (-c)),
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
      (dualShift_comp (add_neg_cancel c))).trans algHomEquivSpec_id),
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
      (dualShift_comp (neg_add_cancel c))).trans algHomEquivSpec_id)⟩

/-- The change of the coordinate on the punctured disc. -/
theorem algHomEquivSpec_dualShift_comp (c : K) : algHomEquivSpec (dualShift c) ≫
    puncturedDiscInclusion k (dualNumbers K) = puncturedDiscInclusion k (dualNumbers K) ≫
      discShift c := by
  refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans (congrArg algHomEquivSpec
    (AlgHom.ext fun f => ?_)) (algHomEquivSpec_comp _ _))
  refine (flowAlong_apply _ (C_inr_mul_self c) _).trans (Eq.trans ?_ (congrArg
    (HahnSeries.ofPowerSeries ℤ (DualNumber K)) (flowAlong_apply
      (PowerSeries.derivationT k (DualNumber K)) (C_inr_mul_self' c) f)).symm)
  rw [map_add, map_mul, HahnSeries.ofPowerSeries_C]
  exact congrArg (_ + _ * ·) (LaurentSeries.derivationT_ofPowerSeries f)

end SatakeTheory.MainEquivalence

end
