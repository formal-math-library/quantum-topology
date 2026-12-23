/-
The values of test fields as paths of sections.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LinePaths

/-!
# The values of test fields as paths

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_coeFn_squarePath`: the value at a time is that of
  the field at this time.
-/

open FarTopology.InstantonClosed Manifold MeasureTheory FurtherProofs.InstantonKnot
open SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The path of a test field** has at each time the value that belongs to the field at this
time. -/
theorem exists_coeFn_squarePath (D : SliceDatum) :
    ∃ ι : (D.Slice → SpinorPair) → Completion (SmoothSection D.pairs),
      (∀ V, IsTestField univ V → D.squarePath V =ᵐ[volume] fun t => ι (V t)) ∧
        ∀ (x : ℝ) (V : D.Slice → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
          ι (x • V) = x • ι V := by
  classical
  choose A hA using D.exists_isometry
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have h1 (V : ℝ → D.Slice → SpinorPair) (p : ℝ × D.Slice) :
      slicePair (D.quaternionPath V p) = ((A p.2).trans slicePair) (V p.1 p.2) :=
    congrArg slicePair ((hA p.2 p.1 _ _).trans (congrArg (A p.2)
      (congrFun (extendedSection.apply_symm_apply (V p.1)) p.2)))
  have h2 (g : FrameFields D.isLocalFrameOn SpinorPair) (y : D.Slice) :
      D.sectionEquiv g y = ((A y).trans slicePair) (g y) := h1 (fun _ => g) (0, y)
  refine ⟨fun V => if h : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V then
    (D.sectionEquiv (.mk D.isLocalFrameOn V h) : Completion (SmoothSection D.pairs)) else 0,
      fun V hV => ?_, fun x V hV => ?_⟩
  · have h3 : D.pairs.cylinder.IsSmooth fun p => slicePair (D.quaternionPath V p) :=
      D.isParallel_slicePair.isSmooth (isSmooth_path.2 (isSmoothFamily_triple hV.1))
    have h4 : D.pairLp (D.quaternionLp V) =ᵐ[D.metric.cylinder.volume]
        fun p => slicePair (D.quaternionPath V p) := by
      filter_upwards [coeFn_pairLp (D.quaternionLp V),
        coeFn_quaternionLp hU (IsTestField.isCompactPath hV)] with p h5 h6
      rw [h5, h6]
      exact congrArg slicePair ((hU _ _ p).trans (congrArg (U p)
        (congrFun (extendedSection.apply_symm_apply (V p.1)) p.2))).symm
    refine (h3.coeFn_sliceEquiv h4).trans (.of_forall fun t => ?_)
    have h5 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (V t) :=
      hV.1.comp (contMDiff_const.prodMk contMDiff_id)
    dsimp only
    rw [dif_pos h5]
    exact congrArg _ (DFunLike.ext _ _ fun y =>
      (h1 V (t, y)).trans (h2 (.mk D.isLocalFrameOn (V t) h5) y).symm)
  · dsimp only
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (x • V) :=
      FrameFields.contMDiff (x • FrameFields.mk D.isLocalFrameOn V hV)
    rw [dif_pos hV, dif_pos h3, ← Completion.coe_smul, ← map_smul]
    rfl

end FurtherProofs.MonopoleKnot.SliceDatum
