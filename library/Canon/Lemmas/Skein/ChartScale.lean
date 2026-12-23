/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Determinant

/-!
# A chart of space precomposed with a homothety

A map of `ℝ³` which is smooth and injective with positive Jacobian determinant on an open set
stays so when it is read in rescaled coordinates: `p ↦ χ (r • p)` with `0 < r` has the Jacobian
determinant `r ^ 3` times that of `χ` (`Skein.TwoStrand.chart_comp_smul`).
-/

open Set Function

open scoped ContDiff

noncomputable section

namespace Skein

namespace TwoStrand

/-- **A chart precomposed with a homothety.**  If `χ` is smooth and injective with positive
Jacobian determinant on the open set `Z`, with values in `S`, then so is `p ↦ χ (r • p)`,
`0 < r`, on the preimage of `Z` under the homothety. -/
theorem chart_comp_smul {Z S : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z S)
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) {r : ℝ} (hr : 0 < r) :
    IsOpen ((fun p : EuclideanSpace ℝ (Fin 3) => r • p) ⁻¹' Z) ∧
      ContDiffOn ℝ ∞ (fun p => χ (r • p)) ((fun p : EuclideanSpace ℝ (Fin 3) => r • p) ⁻¹' Z) ∧
      MapsTo (fun p => χ (r • p)) ((fun p : EuclideanSpace ℝ (Fin 3) => r • p) ⁻¹' Z) S ∧
      (∀ p ∈ (fun p : EuclideanSpace ℝ (Fin 3) => r • p) ⁻¹' Z,
        0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          fun j => fderiv ℝ (fun p => χ (r • p)) p (EuclideanSpace.single j (1 : ℝ))) ∧
      InjOn (fun p => χ (r • p)) ((fun p : EuclideanSpace ℝ (Fin 3) => r • p) ⁻¹' Z) := by
  have hsm : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => r • p := contDiff_const_smul r
  refine ⟨hZ.preimage (continuous_const_smul r), hχ.comp hsm.contDiffOn (mapsTo_preimage _ _),
    fun p hp => hχU hp, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · -- the Jacobian determinant is multiplied by `r ^ 3`
    have hd : DifferentiableAt ℝ χ (r • p) :=
      (hχ.differentiableOn (by simp) _ hp).differentiableAt (hZ.mem_nhds hp)
    have hs : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => r • q)
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p :=
      (hasFDerivAt_id p).const_smul r
    have hcomp : fderiv ℝ (fun q => χ (r • q)) p =
        (fderiv ℝ χ (r • p)).comp (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
      (hd.hasFDerivAt.comp p hs).fderiv
    have hcol : (fun j => fderiv ℝ (fun q => χ (r • q)) p (EuclideanSpace.single j (1 : ℝ))) =
        fun j => r • fderiv ℝ χ (r • p) (EuclideanSpace.single j (1 : ℝ)) := by
      funext j
      rw [hcomp]
      simp
    rw [hcol, AlternatingMap.map_smul_univ, Finset.prod_const, smul_eq_mul]
    exact mul_pos (pow_pos hr _) (hχdet _ hp)
  · exact smul_right_injective _ hr.ne' (hχi hp hq hpq)

end TwoStrand

end Skein
