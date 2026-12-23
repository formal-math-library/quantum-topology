/-
Gauge transformations of paths over the cylinder which decay at both ends.
-/
import Canon.Lemmas.MonopoleFloer.Push.PhaseTurns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedEquation

/-!
# Gauge transformations of decaying paths

A path of triples on a slice which decays at both ends is a square integrable section over the
cylinder.  A phase over the cylinder multiplies the spinors of both.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.coeFn_pathLp`: the values of the section.
* `FurtherProofs.MonopoleKnot.SliceDatum.Phase.turnedPath_mem_decayingPaths`: the product decays.
* `FurtherProofs.MonopoleKnot.SliceDatum.Phase.turnLp_pathLp`: **the product** as a section.
-/

open scoped Manifold ContDiff
open MeasureTheory MonopoleFloer UniformSpace
open SeibergWitten (direction direction_sq_add_sq_add_sq norm_spinorSMul spinorSMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {u : ℝ × N → V}

/-- A smooth section over the cylinder is square integrable if it is so as a path. -/
theorem IsSmooth.memLp_of_path (hu : F.cylinder.IsSmooth u)
    (h : MemLp (fun t => (hu.path t : Completion (SmoothSection F))) 2 volume) :
    MemLp u 2 T.cylinder.volume := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hm := hu.stronglyMeasurable.aestronglyMeasurable (μ := T.cylinder.volume)
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  rw [T.volume_cylinder] at hm ⊢
  refine (integrable_prod_iff (hm.norm.pow 2)).2 ⟨.of_forall fun t => ?_, ?_⟩
  · exact (((hu.path t).isSmooth.memLp 2 (.of_compactSpace _)).norm).integrable_sq
  · have h1 := h.norm.integrable_sq
    simpa only [Completion.norm_coe, IsSmooth.norm_path_sq, Pi.pow_apply, norm_pow,
      norm_norm] using h1

/-- A square integrable section is smooth if it is so as a path. -/
theorem IsSmooth.ae_eq_of_sliceEquiv (hu : F.cylinder.IsSmooth u) {f : Lp V 2 T.cylinder.volume}
    (h : F.sliceEquiv f =ᵐ[volume] fun t => (hu.path t : Completion (SmoothSection F))) :
    f =ᵐ[T.cylinder.volume] u := by
  have h1 := hu.memLp_of_path ((Lp.memLp (F.sliceEquiv f)).ae_eq h)
  have h2 : h1.toLp = f := F.sliceEquiv.injective
    (Lp.ext ((hu.coeFn_sliceEquiv h1.coeFn_toLp).trans h.symm))
  exact h2 ▸ h1.coeFn_toLp

end InstantonKnot.MetricBundle

namespace MonopoleKnot.SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- The values of a decaying path as a square integrable section. -/
theorem coeFn_pathLp {v : ExtendedPath D.Slice} (hv : v ∈ decayingPaths D.Slice) :
    D.pathLp v =ᵐ[D.metric.cylinder.volume] D.pathEquiv (fun t => (v t).1, fun t => (v t).2) := by
  have h1 : D.pairs.cylinder.IsSmooth fun p => D.toSection (v p.1) p.2 :=
    funext (D.slicePair_pathEquiv (fun t => (v t).1) fun t => (v t).2) ▸
      D.isParallel_slicePair.isSmooth (isSmooth_path.2 ⟨hv.1.1, hv.1.2.1⟩)
  have h2 : D.decayingSpaces.value ⟨v, hv⟩ =ᵐ[D.metric.cylinder.volume]
      fun p => D.toSection (v p.1) p.2 := by
    refine h1.ae_eq_of_sliceEquiv ((isSquareSpace_decayingPaths.coeFn_sliceEquiv_value
      contDiff_const ⟨v, hv⟩).trans (.of_forall fun t => ?_))
    simp only [Real.exp_zero, one_smul]
    refine congrArg _ (DFunLike.ext _ _ fun y => ?_)
    exact congrArg (D.toSection · y) (extendedSection.symm_apply_apply _)
  have h3 : D.pairLp (D.pathLp v) = D.decayingSpaces.value ⟨v, hv⟩ := by
    rw [pathLp, dif_pos hv]
    exact D.pairLp.apply_symm_apply _
  filter_upwards [coeFn_pairLp (D.pathLp v), h2] with p h4 h5
  refine slicePair.injective (h4.symm.trans ?_)
  rw [h3, h5]
  exact (D.slicePair_pathEquiv (fun t => (v t).1) (fun t => (v t).2) p).symm

namespace Phase

variable (η : D.Phase) (w : ExtendedPath D.Slice)

/-- The action on fields over the cylinder. -/
private theorem turnPair_pathEquiv (p : ℝ × D.Slice) :
    turnPair (η.gauge.1 p) (D.pathEquiv (fun t => (w t).1, fun t => (w t).2) p) =
      D.pathEquiv (fun t => (w t).1, fun t => turnField D.isLocalFrameOn D.field
        (fun y => Complex.exp (η.toFun t y * Complex.I)) (w t).2) p := by
  refine slicePair.injective ((turnTriple_slicePair _ _).symm.trans ?_)
  refine Eq.trans ?_ (D.slicePair_pathEquiv _ _ p).symm
  refine (congrArg (turnTriple _) (D.slicePair_pathEquiv _ _ p)).trans ?_
  exact (toSection_turnField (fun y => Complex.exp (η.toFun p.1 y * Complex.I)) (w p.1) p.2).symm

variable {w}

/-- The path whose spinors are multiplied decays. -/
theorem turnedPath_mem_decayingPaths (hw : w ∈ decayingPaths D.Slice) :
    (fun t => ((w t).1, turnField D.isLocalFrameOn D.field
      (fun y => Complex.exp (η.toFun t y * Complex.I)) (w t).2)) ∈ decayingPaths D.Slice := by
  obtain ⟨C, hC⟩ := exists_isJetField D.spinc η.gauge
  obtain ⟨h1, h2⟩ := isSmooth_path.1
    (funext (turnPair_pathEquiv η w) ▸ hC.isSmooth (isSmooth_path.2 ⟨hw.1.1, hw.1.2.1⟩))
  have h3 (t : ℝ) (y : D.Slice) : |(w t).1 y| + ‖(w t).2.1 y‖ + ‖spinorSMul (direction
      D.isLocalFrameOn D.field y) (Complex.exp (η.toFun t y * Complex.I)) ((w t).2.2 y)‖ =
        |(w t).1 y| + ‖(w t).2.1 y‖ + ‖(w t).2.2 y‖ := by
    rw [norm_spinorSMul (direction_sq_add_sq_add_sq D.isLocalFrameOn D.field (D.field_ne_zero y))
      (Complex.norm_exp_ofReal_mul_I _)]
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × D.Slice => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨⟨h1, h2, ?_, ?_⟩, h1.comp h4, ⟨h2.1.comp h4, h2.2.comp h4⟩, ?_, ?_⟩
  · simpa only [turnField, h3] using hw.1.2.2.1
  · simpa only [turnField, h3] using hw.1.2.2.2
  · simpa only [turnField, LinearMap.funLeft_apply, h3] using hw.2.2.2.1
  · simpa only [turnField, LinearMap.funLeft_apply, h3] using hw.2.2.2.2

/-- **Gauge transformations of decaying paths** as sections over the cylinder. -/
theorem turnLp_pathLp (hw : w ∈ decayingPaths D.Slice) : turnLp η.gauge (D.pathLp w) =
    D.pathLp fun t => ((w t).1, turnField D.isLocalFrameOn D.field
      (fun y => Complex.exp (η.toFun t y * Complex.I)) (w t).2) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_turnLp η.gauge (D.pathLp w), coeFn_pathLp hw,
    coeFn_pathLp (η.turnedPath_mem_decayingPaths hw)] with p h1 h2 h3
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2]
  exact turnPair_pathEquiv η w p

end Phase

end MonopoleKnot.SliceDatum

end FurtherProofs
