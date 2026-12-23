/-
One-forms in front of alternating forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Slot
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# One-forms in front of alternating forms

The product of a one-form and a form of degree `q` has degree `q + 1`.  A form pulled back by the
identity plus a map of rank one changes by such a product.

## Main definitions

* `QuantisationTheory.BVBFV.oneWedge`: the product.
* `QuantisationTheory.BVBFV.faceProjection`: the projection to the kernel of a one-form.

## Main results

* `QuantisationTheory.BVBFV.compContinuousLinearMap_id_add_smulRight`

This file contains lemmas and auxiliary definitions only.
-/

open Function ContinuousAlternatingMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {q n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The product of a one-form and an alternating form. -/
def oneWedge (ℓ : E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) : E [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  alternatizeUncurryFin (ℓ.smulRight α)

theorem oneWedge_apply (ℓ : E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (q + 1) → E) :
    oneWedge ℓ α v = ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * (ℓ (v i) * α (i.removeNth v)) := by
  rw [oneWedge, alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ]
  simp

/-- The product is natural. -/
theorem oneWedge_compContinuousLinearMap (ℓ : F →L[ℝ] ℝ) (α : F [⋀^Fin q]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    (oneWedge ℓ α).compContinuousLinearMap L =
      oneWedge (ℓ.comp L) (α.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, oneWedge_apply]
  rfl

theorem oneWedge_add_left (ℓ ℓ' : E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) :
    oneWedge (ℓ + ℓ') α = oneWedge ℓ α + oneWedge ℓ' α := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, oneWedge_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [_root_.add_apply]
  ring

theorem oneWedge_add_right (ℓ : E →L[ℝ] ℝ) (α α' : E [⋀^Fin q]→L[ℝ] ℝ) :
    oneWedge ℓ (α + α') = oneWedge ℓ α + oneWedge ℓ α' := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, oneWedge_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem oneWedge_smul_left (c : ℝ) (ℓ : E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) :
    oneWedge (c • ℓ) α = c • oneWedge ℓ α := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, oneWedge_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

theorem oneWedge_smul_right (c : ℝ) (ℓ : E →L[ℝ] ℝ) (α : E [⋀^Fin q]→L[ℝ] ℝ) :
    oneWedge ℓ (c • α) = c • oneWedge ℓ α := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, oneWedge_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The product is smooth in both factors. -/
theorem contDiff_oneWedge :
    ContDiff ℝ ∞ fun p : (E →L[ℝ] ℝ) × (E [⋀^Fin q]→L[ℝ] ℝ) => oneWedge p.1 p.2 :=
  (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp
    (ContinuousLinearMap.smulRightL ℝ E (E [⋀^Fin q]→L[ℝ] ℝ)).isBoundedBilinearMap.contDiff

/-- The projection along `e` to the kernel of `ℓ`, for `ℓ e = 1`. -/
def faceProjection (ℓ : E →L[ℝ] ℝ) (e : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ℓ.smulRight e

/-- **Pulled back by the identity plus a map of rank one**, a form changes by the product of the
one-form with its contraction. -/
theorem compContinuousLinearMap_id_add_smulRight (ξ : E [⋀^Fin (q + 1)]→L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ)
    (e : E) :
    ξ.compContinuousLinearMap (ContinuousLinearMap.id ℝ E + ℓ.smulRight e) =
      ξ + oneWedge ℓ (ξ.curryLeft e) := by
  set K := ℓ.smulRight e
  have h1 : HasDerivAt (fun s : ℝ => ξ.compContinuousLinearMap (ContinuousLinearMap.id ℝ E + s • K))
      (ξ.compContinuousLinearMap (ContinuousLinearMap.id ℝ E + K) - ξ) 0 := by
    have h : (fun s : ℝ => ξ.compContinuousLinearMap (ContinuousLinearMap.id ℝ E + s • K)) =
        fun s => ξ + s • (ξ.compContinuousLinearMap (ContinuousLinearMap.id ℝ E + K) - ξ) :=
      funext fun s => compContinuousLinearMap_add_smul_smulRight ξ _ ℓ e s
    rw [h]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (ξ.compContinuousLinearMap (ContinuousLinearMap.id ℝ E + K) - ξ)).const_add ξ
  have h2 := ((hasFDerivAt_const ξ (0 : ℝ)).continuousAlternatingMapCompContinuousLinearMap
    (((hasDerivAt_id (0 : ℝ)).smul_const K).const_add
      (ContinuousLinearMap.id ℝ E)).hasFDerivAt).hasDerivAt
  have h3 := h1.unique h2
  rw [fderivCompContinuousLinearMap_eq_alternatizeUncurryFin] at h3
  rw [← sub_eq_iff_eq_add', h3]
  ext v
  simp [oneWedge, alternatizeUncurryFin_apply, K]

end QuantisationTheory.BVBFV

end
