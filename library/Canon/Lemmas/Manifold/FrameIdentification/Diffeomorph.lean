/-
Sobolev classes along a diffeomorphism which carries one frame to another.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Manifold.SobolevJets
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms of framed manifolds

Let the differential of a diffeomorphism `F : N → M` carry the frame `e'` to the frame `e`, so
that `e'` is the pulled back frame.  Then `F` preserves the volumes of the frames, and
composition with `F` is a bijection of weak derivatives, of Sobolev classes and of the spaces of
jets.

## Main results

* `Manifold.isFrameIdentification_of_diffeomorph`: `F` is an identification.
* `Manifold.measurePreserving_of_diffeomorph`: the volumes.
* `Manifold.isWeakFrameDeriv_comp_diffeomorph_iff`: weak derivatives.
* `Manifold.memFrameL2Sobolev_comp_diffeomorph_iff`: the classes `L²_k`.
* `Manifold.exists_sobolevJetsEquiv_of_diffeomorph`: the spaces `L²_1`.
-/

open scoped Manifold ContDiff
open MeasureTheory Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I' x}
  {F : N ≃ₘ^∞⟮I', I⟯ M}

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- A diffeomorphism which carries one frame to another is an identification of the manifolds. -/
theorem isFrameIdentification_of_diffeomorph
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) :
    IsFrameIdentification e' e F.toHomeomorph.toOpenPartialHomeomorph where
  contMDiffOn := F.contMDiff.contMDiffOn
  contMDiffOn_symm := F.symm.contMDiff.contMDiffOn
  mfderiv_eq x _ i := hF x i

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The inverse carries the second frame to the first. -/
theorem mfderiv_symm_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) (y : M)
    (i : ι) : mfderiv I I' F.symm y (e i y) = e' i (F.symm y) :=
  (isFrameIdentification_of_diffeomorph hF).symm.mfderiv_eq y (mem_univ y) i

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N] [Fintype ι]
  [SigmaCompactSpace N]

/-- **The volumes of the frames correspond.** -/
theorem measurePreserving_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) :
    MeasurePreserving F (frameVolume e') (frameVolume e) := by
  refine ⟨F.continuous.measurable, ?_⟩
  have h := (isFrameIdentification_of_diffeomorph hF).map_restrict
  rwa [Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_target,
    Measure.restrict_univ, Measure.restrict_univ] at h

variable [BoundarylessManifold I M] [SigmaCompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [NormedSpace ℝ V] [CompleteSpace V] in
/-- Almost everywhere on the second manifold is almost everywhere on the first. -/
theorem ae_comp_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) {p : M → Prop}
    (h : ∀ᵐ y ∂frameVolume e, p y) : ∀ᵐ x ∂frameVolume e', p (F x) :=
  (measurePreserving_of_diffeomorph hF).quasiMeasurePreserving.ae h

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [NormedSpace ℝ V] [CompleteSpace V] in
/-- A property holds almost everywhere exactly when it does along the diffeomorphism. -/
theorem ae_comp_diffeomorph_iff (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    {p : M → Prop} : (∀ᵐ x ∂frameVolume e', p (F x)) ↔ ∀ᵐ y ∂frameVolume e, p y := by
  rw [← (measurePreserving_of_diffeomorph hF).map_eq]
  exact (F.toHomeomorph.measurableEmbedding.ae_map_iff).symm

omit [SigmaCompactSpace M] in
/-- **Weak derivatives are carried to weak derivatives.** -/
theorem isWeakFrameDeriv_comp_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    {i : ι} {f g : M → V} (hfg : IsWeakFrameDeriv he i f g) :
    IsWeakFrameDeriv he' i (f ∘ F) (g ∘ F) := by
  intro w hw hc
  set u : M → ℝ := w ∘ F.symm with hu
  have hus : ContMDiff I 𝓘(ℝ) ∞ u := hw.comp F.symm.contMDiff
  have huc : HasCompactSupport u := hc.comp_homeomorph F.symm.toHomeomorph
  obtain ⟨h1, h2, h3⟩ := hfg u hus huc
  have hmp := measurePreserving_of_diffeomorph hF
  have hemb : MeasurableEmbedding F := F.toHomeomorph.measurableEmbedding
  have hj := isFrameIdentification_of_diffeomorph hF
  have hx0 : ∀ x, u (F x) = w x := fun x => congrArg w (F.symm_apply_apply x)
  have hd : ∀ x, frameDeriv e i u (F x) + frameDivergence he i (F x) * u (F x) =
      frameDeriv e' i w x + frameDivergence he' i x * w x := fun x => by
    have hw' : u ∘ F = w := funext hx0
    rw [hx0, hj.frameDivergence_eq (he := he) (he' := he') (mem_univ x) i]
    have h := hj.frameDeriv_comp (mem_univ x) i (hus.mdifferentiableAt (by simp) (x := F x))
    rw [show u ∘ (F.toHomeomorph.toOpenPartialHomeomorph : N → M) = w from hw'] at h
    rw [h]
    rfl
  have e1 : (fun y => u y • g y) ∘ F = fun x => w x • (g ∘ F) x :=
    funext fun x => by simp [hx0]
  have e2 : (fun y => (frameDeriv e i u y + frameDivergence he i y * u y) • f y) ∘ F =
      fun x => (frameDeriv e' i w x + frameDivergence he' i x * w x) • (f ∘ F) x :=
    funext fun x => by simp [hd]
  refine ⟨e1 ▸ (hmp.integrable_comp_emb hemb).2 h1, e2 ▸ (hmp.integrable_comp_emb hemb).2 h2, ?_⟩
  calc ∫ x, w x • (g ∘ F) x ∂frameVolume e' = ∫ y, u y • g y ∂frameVolume e := by
        rw [← hmp.integral_comp hemb]
        exact congrArg _ e1.symm
    _ = _ := by
        rw [h3, ← hmp.integral_comp hemb]
        exact congrArg (fun G : N → V => -∫ x, G x ∂frameVolume e') e2

/-- **Weak derivatives correspond.** -/
theorem isWeakFrameDeriv_comp_diffeomorph_iff (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    {i : ι} {f g : M → V} :
    IsWeakFrameDeriv he' i (f ∘ F) (g ∘ F) ↔ IsWeakFrameDeriv he i f g := by
  refine ⟨fun h => ?_, isWeakFrameDeriv_comp_diffeomorph hF⟩
  have h' := isWeakFrameDeriv_comp_diffeomorph (he := he') (he' := he)
    (F := F.symm) (mfderiv_symm_of_diffeomorph hF) h
  simpa [Function.comp_def] using h'

omit [SigmaCompactSpace M] in
/-- The classes `L²_k` are carried to the classes `L²_k`. -/
theorem memFrameL2Sobolev_comp_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) :
    ∀ (k : ℕ) {f : M → V}, MemFrameL2Sobolev he k f → MemFrameL2Sobolev he' k (f ∘ F)
  | 0, _, h => h.comp_measurePreserving (measurePreserving_of_diffeomorph hF)
  | k + 1, _, ⟨h, g, hg⟩ => ⟨h.comp_measurePreserving (measurePreserving_of_diffeomorph hF),
      fun i => g i ∘ F, fun i => ⟨isWeakFrameDeriv_comp_diffeomorph hF (hg i).1,
        memFrameL2Sobolev_comp_diffeomorph hF k (hg i).2⟩⟩

/-- **The classes `L²_k` correspond.** -/
theorem memFrameL2Sobolev_comp_diffeomorph_iff
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) {k : ℕ} {f : M → V} :
    MemFrameL2Sobolev he' k (f ∘ F) ↔ MemFrameL2Sobolev he k f := by
  refine ⟨fun h => ?_, memFrameL2Sobolev_comp_diffeomorph hF k⟩
  have h' := memFrameL2Sobolev_comp_diffeomorph (he := he') (he' := he)
    (F := F.symm) (mfderiv_symm_of_diffeomorph hF) k h
  simpa [Function.comp_def] using h'

/-- **Composition with the diffeomorphism is a bijection of the spaces of jets.** -/
theorem exists_sobolevJetsEquiv_of_diffeomorph
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) :
    ∃ R : ↥(frameSobolevJets V he) ≃ₗ[ℝ] ↥(frameSobolevJets V he'),
      ∀ J, ∀ᵐ x ∂frameVolume e', (R J).1 x = J.1 (F x) := by
  have hF' := mfderiv_symm_of_diffeomorph hF
  have hmp := measurePreserving_of_diffeomorph hF
  have hmp' := measurePreserving_of_diffeomorph (e := e') (e' := e) (F := F.symm) hF'
  have hmem : ∀ J : ↥(frameSobolevJets V he),
      Lp.compMeasurePreserving F hmp J.1 ∈ frameSobolevJets V he' := fun J i => by
    refine (isWeakFrameDeriv_comp_diffeomorph (he' := he') hF (J.2 i)).congr ?_ ?_
    · filter_upwards [Lp.coeFn_compMeasurePreserving J.1 hmp] with x hx
      rw [hx]
      rfl
    · filter_upwards [Lp.coeFn_compMeasurePreserving J.1 hmp] with x hx
      rw [hx]
      rfl
  have hmem' : ∀ J : ↥(frameSobolevJets V he'),
      Lp.compMeasurePreserving F.symm hmp' J.1 ∈ frameSobolevJets V he := fun J i => by
    refine (isWeakFrameDeriv_comp_diffeomorph (he' := he) hF' (J.2 i)).congr ?_ ?_
    · filter_upwards [Lp.coeFn_compMeasurePreserving J.1 hmp'] with x hx
      rw [hx]
      rfl
    · filter_upwards [Lp.coeFn_compMeasurePreserving J.1 hmp'] with x hx
      rw [hx]
      rfl
  refine ⟨{
      toFun := fun J => ⟨Lp.compMeasurePreserving F hmp J.1, hmem J⟩
      map_add' := fun J K => Subtype.ext (map_add _ _ _)
      map_smul' := fun c J => Subtype.ext (Lp.ext ?_)
      invFun := fun J => ⟨Lp.compMeasurePreserving F.symm hmp' J.1, hmem' J⟩
      left_inv := fun J => Subtype.ext (Lp.ext ?_)
      right_inv := fun J => Subtype.ext (Lp.ext ?_) }, fun J => ?_⟩
  · filter_upwards [Lp.coeFn_compMeasurePreserving (c • J.1) hmp,
      Lp.coeFn_smul c (Lp.compMeasurePreserving F hmp J.1),
      Lp.coeFn_compMeasurePreserving J.1 hmp,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c J.1)] with x h1 h2 h3 h4
    simp only [SetLike.val_smul, RingHom.id_apply, h1, h2, Pi.smul_apply, h3, Function.comp_apply,
      h4]
  · filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving F hmp J.1) hmp',
      hmp'.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving J.1 hmp)] with x h1 h2
    simp only [h1, Function.comp_apply, h2, F.apply_symm_apply]
  · filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving F.symm hmp' J.1) hmp,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving J.1 hmp')] with x h1 h2
    simp only [h1, Function.comp_apply, h2, F.symm_apply_apply]
  · exact Lp.coeFn_compMeasurePreserving J.1 hmp

end Manifold
