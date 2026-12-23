/-
Signs of volumes in the charts of the product of a line and a framed three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.SeibergWitten.SpinorFlow.PathDegree

/-!
# Volumes in charts

## Main results

* `SeibergWitten.SpinorFlow.sign_volume_eq`: the form `ds ∧ α ∧ dα` is positive in the charts.
-/

open EmbeddedContact Manifold Manifold3 Module Set
open InstantonFloer.Closed (OrientedFrame)
open InstantonFloer (cylinderFrame)
open FurtherProofs.PropertyP (quaternionBasis)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The derivative of the chart at `p`. -/
def chartDeriv (p : ℝ × M) :
    ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (cylinderChart e p) p

/-- The form `ds ∧ α ∧ dα` of a contact form is positive in the charts. -/
theorem sign_volume_eq (hα : IsContactForm o α) (p : ℝ × M)
    (w : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) : SignType.sign (volume α p.2 w) =
      SignType.sign ((quaternionBasis.map realAndVector).det (chartDeriv e p ∘ w)) := by
  let v : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) := ![(1, 0), (0, e.toFun 0 p.2), (0, e.toFun 1 p.2),
    (0, e.toFun 2 p.2)]
  have hv (l : Fin 4) : chartDeriv e p (v l) = (quaternionBasis.map realAndVector) l := by
    rw [← frameDeriv_cylinderChart_self e p]
    refine congrArg (chartDeriv e p) ?_
    fin_cases l <;> rfl
  have h0 : 0 < volume α p.2 v := by
    refine (hα.2 p.2 ((e.isFrame.toBasisAt (mem_univ p.2)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)) (e.positive p.2)).trans_eq ?_
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (volume_line p.2 _ _ _).symm
    simp only [Basis.coe_reindex, Function.comp_apply, IsLocalFrameOn.toBasisAt_coe]
    fin_cases i <;> rfl
  let c : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank ((volume_ne_zero_iff hα p.2).1 h0.ne') (by simp)
  have hc : ⇑c = v := by simp [c]
  have h1 (η : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→ₗ[ℝ] ℝ) : η w = η v * c.det w := by
    have h := congrArg (fun η : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→ₗ[ℝ] ℝ => η w)
      (η.eq_smul_basis_det c)
    rwa [hc] at h
  have h2 := h1 ((quaternionBasis.map realAndVector).det.compLinearMap (chartDeriv e p))
  have h3 : volume α p.2 w = volume α p.2 v * c.det w := by
    rw [← volumeForm_apply, ← volumeForm_apply]
    exact h1 (volumeForm α p.2).toAlternatingMap
  have h4 : (quaternionBasis.map realAndVector).det (chartDeriv e p ∘ v) = 1 := by
    rw [show chartDeriv e p ∘ v = quaternionBasis.map realAndVector from funext hv, Basis.det_self]
  have h5 : (quaternionBasis.map realAndVector).det (chartDeriv e p ∘ w) = c.det w :=
    h2.trans ((congrArg (· * c.det w) h4).trans (one_mul _))
  rw [h3, h5, sign_mul, sign_pos h0, one_mul]

end SeibergWitten.SpinorFlow
