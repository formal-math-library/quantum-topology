/-
The dual complex of a space of residual fields has the other relative cohomology.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualBasis
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dual complex of residual fields

The structure of a space of residual fields asks that the complex of its `A`-forms has the
cohomology relative to the `A`-part of the boundary.  By the duality of the two relative
cohomologies the complex of its `B`-forms then has that relative to the `B`-part.

## Main results

* `QuantisationTheory.BVBFV.exists_cocycle`: every class relative to the `B`-part is that of a
  cocycle.
* `QuantisationTheory.BVBFV.exists_coboundary`: a cocycle with the class zero is a coboundary.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- **Every class of `H(M, ∂₂M)` is the class of a cocycle of the dual complex.** -/
theorem exists_cocycle {p : ℕ} (hp : p ≤ n + 1) (y : P.cohomologyB (n + 1 - p)) :
    ∃ (b : W.Res → ℝ) (hb : IsHomogeneous W p b) (h : differentialB W b = 0),
      P.classB (n + 1 - p) (cocycleForm W p b hb h) = y := by
  obtain ⟨b, hb, h, hval⟩ := exists_coefficients W p (classPairing P p (n + 1 - p) y)
  exact ⟨b, hb, h, classB_cocycleForm W p hp b hb h y hval⟩

/-- **A cocycle of the dual complex with the class zero is a coboundary.** -/
theorem exists_coboundary {p : ℕ} (hp : p ≤ n + 1) (b : W.Res → ℝ) (hb : IsHomogeneous W p b)
    (h : differentialB W b = 0)
    (h0 : P.classB (n + 1 - p) (cocycleForm W p b hb h) = 0) :
    ∃ c : W.Res → ℝ, differentialB W c = b := by
  let f : (W.Res → ℝ) →ₗ[ℝ] ℝ := ∑ r, b r • LinearMap.proj r
  have hf : ∀ v, f v = ∑ r, b r * v r := fun v => by simp [f]
  have hker : f ∈ (LinearMap.ker (differentialA W)).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun v hv => ?_
    let a : W.Res → ℝ := fun r => if W.deg r = p then v r else 0
    have ha : IsHomogeneous W p a := fun r hr => if_neg hr
    have hcyc : differentialA W a = 0 := funext fun s => by
      rw [differentialA_apply, Pi.zero_apply]
      by_cases hs : W.deg s = p + 1
      · refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
          ((differentialA_apply W v s).symm.trans (congrFun (LinearMap.mem_ker.1 hv) s))
        by_cases hr : W.deg r = p
        · rw [show a r = v r from if_pos hr]
        · rw [W.differential_eq_zero r s (by omega), mul_zero, mul_zero]
      · refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : W.deg r = p
        · rw [W.differential_eq_zero r s (by omega), mul_zero]
        · rw [ha r hr, zero_mul]
    have hpair := classPairing_apply P (cocycleForm W p b hb h) (cycleForm W p ⟨a, ha, hcyc⟩)
    rw [h0, map_zero, LinearMap.zero_apply] at hpair
    rw [hf, show ∑ r, b r * v r = ∑ r, b r * a r from Finset.sum_congr rfl fun r _ => by
      by_cases hr : W.deg r = p
      · rw [show a r = v r from if_pos hr]
      · rw [hb r hr, zero_mul, zero_mul]]
    exact ((wedgeIntegral_form W hp a b ha).symm.trans hpair.symm)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨g, hg⟩ := hker
  refine ⟨fun s => g (Pi.single s 1), funext fun r => ?_⟩
  have e := LinearMap.congr_fun hg (Pi.single r 1)
  rw [hf, LinearMap.dualMap_apply] at e
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at e
  rw [differentialB_apply, ← e, pi_eq_sum_univ' (differentialA W _), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, differentialA_apply]
  simp [Pi.single_apply, Finset.sum_ite_eq']

end QuantisationTheory.BVBFV
