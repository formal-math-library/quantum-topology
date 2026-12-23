/-
The symmetry of a propagator up to smooth forms.
-/
import Canon.FieldTheory.BVBFV.SymmetricPropagator
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs

/-!
# Symmetry up to smooth forms

## Main results

* `QuantisationTheory.BVBFV.isSymmetricUpToSmooth_add`: a smooth form does not spoil it.
-/

open scoped Manifold ContDiff
open Manifold BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **A smooth form does not spoil the symmetry up to smooth forms.** -/
theorem isSymmetricUpToSmooth_add {η γ : P.PairForm n} (h : IsSymmetricUpToSmooth η)
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) :
    IsSymmetricUpToSmooth (η + γ) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨D, hD, hv⟩ := h
  set E : P.PairForm n := γ - (-1 : ℝ) ^ (n + 1) • transposeForm γ
  have hE : Manifold.IsSmoothFormOn II Set.univ E :=
    (hγ.isSmoothFormOn _).sub (((hγ.isSmoothFormOn _).pullback isOpen_univ
      (fun q _ => contMDiff_swap q) (Set.mapsTo_univ _ _)).smul _)
  refine ⟨fun q => D q + E q, fun x hx => ?_, fun q hq w => ?_⟩
  · rw [show formInChartB II (x, x) (fun y => D y + E y) =
      fun z => formInChartB II (x, x) D z + formInChartB II (x, x) E z from
      funext fun z => by ext v; rfl]
    refine (hD x hx).add ((hE _ (Set.mem_univ _)).contDiffAt (Filter.mem_of_superset
      (mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 ?_))
      (extChartAt_target_subset_range _)))
    show _ ∈ II.interior (P.M × P.M)
    rw [ModelWithCorners.interior_prod]
    exact ⟨hx, hx⟩
  · show D q w + (γ q w - (-1) ^ (n + 1) * transposeForm γ q w) =
      η q w + γ q w - (-1) ^ (n + 1) *
        ((η q.swap fun i => ((w i).2, (w i).1)) + γ q.swap fun i => ((w i).2, (w i).1))
    rw [hv q hq w, transposeForm_apply]
    ring

end QuantisationTheory.BVBFV

end
