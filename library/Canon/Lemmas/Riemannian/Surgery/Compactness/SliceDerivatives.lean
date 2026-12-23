/-
Space derivatives of a map that is smooth in time and space, up to the ends of the time interval.
-/
import Canon.Lemmas.Riemannian.FlowLimit.SmoothLimit
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Space derivatives of the slices

`SmoothLimit.contDiffOn_iteratedFDeriv_slice`: the iterated space derivatives of a map smooth on a
product of a set of times with unique derivatives and an open set are smooth there as well, so in
particular continuous up to the ends of an interval of times.
-/

open Set
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace SmoothLimit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {I : Set ℝ} {U : Set E} {f : ℝ → E → F}

/-- The iterated space derivatives of a map smooth in time and space are smooth in time and
space. -/
theorem contDiffOn_iteratedFDeriv_slice (hI : UniqueDiffOn ℝ I) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (I ×ˢ U)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ k (f p.1) p.2) (I ×ˢ U) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      hf
  | succ k ih =>
    let Φ : ℝ × E → E [×k]→L[ℝ] F := fun p => iteratedFDeriv ℝ k (f p.1) p.2
    have hS : UniqueDiffOn ℝ (I ×ˢ U) := UniqueDiffOn.prod hI hU.uniqueDiffOn
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm
    let P : (ℝ × E →L[ℝ] E [×k]→L[ℝ] F) →L[ℝ] E →L[ℝ] E [×k]→L[ℝ] F :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) (E [×k]→L[ℝ] F)).flip (ContinuousLinearMap.inr ℝ ℝ E)
    refine ((L.toContinuousLinearEquiv.contDiff.comp P.contDiff).comp_contDiffOn
      (ih.fderivWithin (m := ∞) hS (by simp))).congr fun p hp => ?_
    obtain ⟨t, x⟩ := p
    have h := ((ih.differentiableOn (by simp)) (t, x) hp).hasFDerivWithinAt.comp
      (f := fun z : E => (t, z)) x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
      fun z (hz : z ∈ U) => (show (t, z) ∈ I ×ˢ U from ⟨hp.1, hz⟩)
    exact congrArg L (h.hasFDerivAt (hU.mem_nhds hp.2)).fderiv

/-- At each point the iterated space derivatives of a map smooth in time and space depend
continuously on time. -/
theorem continuousOn_iteratedFDeriv_slice (hI : UniqueDiffOn ℝ I) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (I ×ˢ U)) (k : ℕ) {y : E} (hy : y ∈ U) :
    ContinuousOn (fun t => iteratedFDeriv ℝ k (f t) y) I :=
  (contDiffOn_iteratedFDeriv_slice hI hU hf k).continuousOn.comp (f := fun t : ℝ => (t, y))
    (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht, hy⟩

end SmoothLimit
