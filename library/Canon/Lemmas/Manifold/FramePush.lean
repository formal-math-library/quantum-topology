/-
Frames and spin structures carried along orientation-preserving maps.
-/
import Canon.Manifold.SpinBoundary
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SpinTorsor

/-!
# Frames and spin structures along orientation-preserving maps

A continuously differentiable map that preserves orientation, between manifolds over any models
of one dimension, carries positively oriented frames to positively oriented frames by its
differential and turns of planes to turns of planes.  So it pulls spin structures back, and along
a diffeomorphism a spin boundary stays one.

## Main results

* `Manifold.OrientedFrameBundle.pushMap`: the map of frame bundles.
* `Manifold.SpinStructureB.pullMap`: the pull back of spin structures.
* `Manifold.SpinStructureB.IsBoundaryOf.pullMap`: spin boundaries along diffeomorphisms.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}

namespace OrientedFrameBundle

/-- The differential of an orientation-preserving map sends a positively oriented frame to a
positively oriented frame. -/
theorem isOrientedFrame_tangentMap (hf : o.Preserves o' f) (h : finrank ℝ E = finrank ℝ E')
    (p : OrientedFrameBundle o) :
    IsOrientedFrame o' (f p.1.1, fun i => tangentMap I I' f (p.1.2 (Fin.cast h.symm i))) := by
  obtain ⟨b, hb, hv⟩ := p.2
  obtain ⟨A, hA, hAo⟩ := hf p.1.1
  refine ⟨(b.map A).reindex (finCongr h), ?_, fun i => ?_⟩
  · rw [Basis.orientation_reindex, Basis.orientation_map, hb]
    exact hAo
  · show tangentMap I I' f (p.1.2 (Fin.cast h.symm i)) = _
    rw [hv, Basis.reindex_apply, Basis.map_apply, hA]
    rfl

/-- The map of oriented frame bundles by the differential of an orientation-preserving map. -/
def pushMap (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') : C(OrientedFrameBundle o, OrientedFrameBundle o') where
  toFun p := ⟨(f p.1.1, fun i => tangentMap I I' f (p.1.2 (Fin.cast h.symm i))),
    isOrientedFrame_tangentMap hf h p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (hc.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_pi fun i => (hc.continuous_tangentMap le_rfl).comp
        ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)))

variable {hf : o.Preserves o' f} {hc : ContMDiff I I' 1 f} {h : finrank ℝ E = finrank ℝ E'}

/-- The vectors of the image frame. -/
theorem vec_pushMap (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E')) :
    (vec (pushMap hf hc h p) i : E') = mfderiv I I' f p.1.1 (vec p (Fin.cast h.symm i)) := by
  show ((tangentMap I I' f (p.1.2 _)).2 : E') = _
  rw [← totalSpaceMk_vec p]
  rfl

/-- The image of a turn of a plane of a frame is the turn of a plane of the image frame. -/
theorem pushMap_comp_rotationLoop (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)}
    (hij : i ≠ j) :
    (pushMap hf hc h).comp (rotationLoop p i j hij) =
      rotationLoop (pushMap hf hc h p) (Fin.cast h i) (Fin.cast h j)
        (fun e => hij (Fin.cast_injective h e)) := by
  refine ContinuousMap.ext fun z => eq_of_forall_vec_eq _ _ rfl fun k => ?_
  obtain ⟨k, rfl⟩ : ∃ l, k = Fin.cast h l := ⟨Fin.cast h.symm k, by simp⟩
  show (vec (pushMap hf hc h (rotationLoop p i j hij z)) (Fin.cast h k) : E') =
    rotatedVec (pushMap hf hc h p) _ _ z (Fin.cast h k)
  rw [vec_pushMap]
  show (mfderiv I I' f p.1.1 (rotatedVec p i j z (Fin.cast h.symm (Fin.cast h k))) : E') = _
  simp only [rotatedVec, Fin.cast_cast, Fin.cast_eq_self, (Fin.cast_injective h).eq_iff]
  split_ifs <;> simp [vec_pushMap, -neg_smul] <;> rfl

end OrientedFrameBundle

namespace SpinStructureB

open OrientedFrameBundle

variable [ConnectedSpace M] [ConnectedSpace M'] (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
  (h : finrank ℝ E = finrank ℝ E') {p₀ : OrientedFrameBundle o}

/-- The pull back of a spin structure along an orientation-preserving map. -/
def pullMap (σ : SpinStructureB o' (pushMap hf hc h p₀)) : SpinStructureB o p₀ :=
  ⟨σ.1.comp (FundamentalGroup.map (pushMap hf hc h) p₀), fun p i j hij g hg => by
    have h1 := hg.map (pushMap hf hc h)
    rw [pushMap_comp_rotationLoop p hij] at h1
    exact σ.2 _ _ _ _ _ h1⟩

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H'' W] [IsManifold J 1 W] [ConnectedSpace W]
  {oW : Orientation J W}

/-- A spin boundary stays one when the boundary manifold is replaced by a diffeomorphic copy. -/
theorem IsBoundaryOf.pullMap {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} (hΦ : o.Preserves o' Φ)
    (hc : ContMDiff I I' 1 Φ) {j : M' → W}
    {F : C(OrientedFrameBundle o', OrientedFrameBundle oW)}
    {σ : SpinStructureB o' (pushMap hΦ hc h p₀)} {τ : SpinStructureB oW (F (pushMap hΦ hc h p₀))}
    (hb : σ.IsBoundaryOf j F τ) :
    (SpinStructureB.pullMap hΦ hc h σ).IsBoundaryOf (j ∘ Φ) (F.comp (pushMap hΦ hc h)) τ := by
  obtain ⟨h1, h2, h3, ⟨hd, hF, hex⟩, h5⟩ := hb
  refine ⟨h1.comp hc, h2.comp Φ.toHomeomorph.isEmbedding, ?_,
    ⟨by omega, fun p => ⟨(hF _).1, (hF (pushMap hΦ hc h p)).2.1, fun i => ?_⟩,
      fun x q hq hout => ?_⟩, fun g => ?_⟩
  · rw [Set.range_comp, EquivLike.range_eq_univ, Set.image_univ, h3]
  · show (F (pushMap hΦ hc h p)).1.2 _ = _
    refine Eq.trans ((congrArg _ (Fin.ext rfl)).trans
      ((hF (pushMap hΦ hc h p)).2.2 (Fin.cast h i))) ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv I' J j (Φ p.1.1) (vec (pushMap hΦ hc h p) (Fin.cast h i)) =
      mfderiv I J (j ∘ Φ) p.1.1 (vec p i)
    rw [mfderiv_comp p.1.1 ((h1.mdifferentiable (by simp)) _) (Φ.mdifferentiable (by simp) _)]
    refine congrArg (mfderiv I' J j (Φ p.1.1)) ?_
    exact vec_pushMap p (Fin.cast h i)
  · obtain ⟨p', hp'⟩ := hex (Φ x) q hq hout
    refine ⟨pushMap hΦ.diffeomorph_symm (Φ.symm.contMDiff.of_le (by simp)) h.symm p', ?_⟩
    show Φ.symm p'.1.1 = x
    rw [hp', Φ.symm_apply_apply]
  · show σ.1 _ = τ.1 _
    rw [h5, FundamentalGroup.map_comp_apply]

end SpinStructureB

end Manifold

end
