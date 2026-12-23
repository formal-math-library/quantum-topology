/-
The pull-back of a generalised spin structure is a composite of homomorphisms.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.FramePush
import Canon.Manifold.GeneralisedSpinStructure

/-!
# Pull-backs of generalised spin structures

A generalised spin structure of an oriented manifold is a homomorphism from the fundamental group
of its space of frames.  An orientation preserving map `f` carries frames to frames by its
differential, and the pull-back by `f` is the composite with the homomorphism of fundamental groups
that this map of frames induces.

## Main results

* `Manifold.GeneralisedSpinStructure.isPullback_iff_eq_comp`: pull-backs are composites.
-/

open scoped Manifold
open FundamentalGroup

namespace Manifold.GeneralisedSpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] [ConnectedSpace M']
  {o : Orientation I M} {o' : Orientation I' M'} {p₀ : OrientedFrameBundle o}
  {p₀' : OrientedFrameBundle o'} {G : Type*} [CommGroup G] {c : G}

/-- **The pull-back is the composite with the induced homomorphism.**  Let `f : M → M'` be a
continuously differentiable map that preserves the orientation, and let `q` be a path from the image
of the base frame of `M` to the base frame of `M'`.  Then `σ` is the pull-back of `σ'` by `f` if and
only if it is the composite of `σ'` with the homomorphism of fundamental groups that is induced by
the differential of `f` and moved along `q`. -/
theorem isPullback_iff_eq_comp {f : M → M'} (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (q : Path (OrientedFrameBundle.pushMap hf hc rfl p₀) p₀')
    (σ : GeneralisedSpinStructure o p₀ c) (σ' : GeneralisedSpinStructure o' p₀' c) :
    IsPullback σ f σ' ↔ σ.1 = σ'.1.comp ((fundamentalGroupMulEquivOfPath q).toMonoidHom.comp
      (FundamentalGroup.map (OrientedFrameBundle.pushMap hf hc rfl) p₀)) := by
  constructor
  · intro h
    refine MonoidHom.ext fun g => ?_
    obtain ⟨γ, hγ⟩ := exists_representsLoop_self g
    obtain ⟨γ', hi, hv⟩ := h γ
    have e : γ' = (OrientedFrameBundle.pushMap hf hc rfl).comp γ := ContinuousMap.ext fun z =>
      Subtype.ext (Prod.ext (hi z).1 (funext (hi z).2))
    exact hv g _ hγ ((representsLoop_mulEquivOfPath_iff q).2 (e ▸ hγ.map _))
  · intro h γ
    refine ⟨(OrientedFrameBundle.pushMap hf hc rfl).comp γ, fun z => ⟨rfl, fun _ => rfl⟩,
      fun g g' hg hg' => ?_⟩
    rw [h]
    exact ((representsLoop_mulEquivOfPath_iff q).2 (hg.map _)).map_eq σ'.1 hg'

end Manifold.GeneralisedSpinStructure
