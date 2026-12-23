/-
Frames carried along the maps of a smooth family.
-/
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Frames along the maps of a smooth family

The maps of a smooth family that preserve the orientation carry loops of frames to homotopic loops.

## Main results

* `Manifold.Orientation.preservesAt_restrictOpens_of_det_pos`: maps between open parts of Euclidean
  space, by their determinant.
* `Manifold.OrientedFrameBundle.homotopic_pushMap`: the maps of a smooth family.
* `Manifold.OrientedFrameBundle.pushMap_comp_pushMap`: frames along a composition of maps.
* `Manifold.OrientedFrameBundle.homotopic_pushMap_of_segment`: maps between open parts of Euclidean
  space that are joined by segments.
-/

open Module Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

/-- **Linear maps with a positive quadratic form** have positive determinant. -/
theorem ContinuousLinearMap.det_pos_of_inner_pos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {D : V →L[ℝ] V} (h : ∀ v ≠ 0, 0 < ⟪D v, v⟫) :
    0 < D.det := by
  by_contra! h0
  have h1 : Continuous fun t : ℝ => ((1 - t) • ContinuousLinearMap.id ℝ V + t • D).det :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  obtain ⟨t, ht, h2⟩ := intermediate_value_Icc' zero_le_one h1.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using h0, by simp [ContinuousLinearMap.det]⟩)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h2)
  refine (mem_Ioi.1 (convex_Ioi (0 : ℝ) (real_inner_self_pos.2 hv0) (h v hv0) (sub_nonneg.2 ht.2)
    ht.1 (sub_add_cancel _ _))).ne' ?_
  rw [smul_eq_mul, smul_eq_mul, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
  exact (congrArg (⟪·, v⟫) (LinearMap.mem_ker.1 hv)).trans (inner_zero_left v)

namespace Manifold

section Opens

open TopologicalSpace

variable {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
  [ChartedSpace H' M'] {D : E →L[ℝ] E'}

/-- A map to an open part has the derivatives that it has as a map to the whole manifold. -/
theorem hasMFDerivAt_opens_iff {V : Opens M'} {f : M → V} {p : M} :
    HasMFDerivAt I I' f p D ↔ HasMFDerivAt I I' (fun q => (f q : M')) p D :=
  and_congr Topology.IsInducing.subtypeVal.continuousAt_iff Iff.rfl

/-- The restriction of a map to an open part has the derivatives of the map. -/
theorem hasMFDerivAt_restrict_opens [IsManifold I 1 M] {U : Opens M} {f : M → M'} {p : U}
    (hf : HasMFDerivAt I I' f p D) : HasMFDerivAt I I' (fun q : U => f q) p D := by
  have h := ((contMDiff_subtype_val (I := I) (U := U) (n := 1)).mdifferentiableAt one_ne_zero
    (x := p)).hasMFDerivAt
  rw [mfderiv_opens_subtype_val] at h
  exact hf.comp p h

end Opens

/-- Maps between open parts of Euclidean space preserve the orientation where their determinant is
positive. -/
theorem Orientation.preservesAt_restrictOpens_of_det_pos {n : ℕ}
    {U V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {f : U → V} {p : U}
    {D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf : HasMFDerivAt (𝓡 n) (𝓡 n) f p D) (hD : 0 < D.det) :
    ((Orientation.euclidean n).restrictOpens U).PreservesAt
      ((Orientation.euclidean n).restrictOpens V) f p := by
  let A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.equivOfDetNeZero (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) hD.ne'
  have hA : (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = D :=
    LinearEquiv.coe_ofIsUnitDet _
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [hf.mfderiv]
    exact DFunLike.congr_fun hA v
  · refine (Orientation.reindex_finCongr_self _ _).trans ?_
    exact (_root_.Orientation.map_eq_iff_det_pos _ A (by simp)).2 (by rwa [hA])

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'}

/-- **The maps of a smooth family carry frames to homotopic frames**, if they preserve the
orientation. -/
theorem homotopic_pushMap {θ : ℝ → M → M'}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I' 1 fun q : ℝ × M => θ q.1 q.2)
    (ho : ∀ t, o.Preserves o' (θ t)) {f g : M → M'} (h0 : θ 0 = f) (h1 : θ 1 = g)
    {hf : o.Preserves o' f} {hcf : ContMDiff I I' 1 f} {hg : o.Preserves o' g}
    {hcg : ContMDiff I I' 1 g} {h : finrank ℝ E = finrank ℝ E'} :
    (pushMap hf hcf h).Homotopic (pushMap hg hcg h) := by
  subst h0 h1
  have h1 : Continuous fun p : ℝ × TangentBundle I M => tangentMap I I' (θ p.1) p.2 := by
    refine ((hθ.continuous_tangentMap le_rfl).comp
      (((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M)
        (n := 0)).continuous).comp (f := fun p : ℝ × TangentBundle I M =>
          ((⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ) ℝ), p.2)) ?_)).congr fun p => ?_
    · exact ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) (M := ℝ)) (IB := 𝓘(ℝ))
        (n := 0)).continuous.comp continuous_fst).prodMk continuous_snd
    · refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show mfderiv (𝓘(ℝ).prod I) I' (fun q : ℝ × M => θ q.1 q.2) (p.1, p.2.proj) (0, p.2.2) =
        mfderiv I I' (θ p.1) p.2.proj p.2.2
      refine (mfderiv_prod_eq_add_apply (hθ.mdifferentiableAt one_ne_zero)).trans ?_
      exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  refine ⟨⟨⟨fun q => pushMap (ho q.1) (hθ.comp (contMDiff_const.prodMk contMDiff_id)) h q.2,
    Continuous.subtype_mk ?_ _⟩,
    fun _ => rfl, fun _ => rfl⟩⟩
  refine (hθ.continuous.comp (f := fun q : unitInterval × OrientedFrameBundle o =>
    ((q.1 : ℝ), q.2.1.1)) (by fun_prop)).prodMk (continuous_pi fun i => h1.comp
      (f := fun q : unitInterval × OrientedFrameBundle o => ((q.1 : ℝ), q.2.1.2 _)) (by fun_prop))

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  {o'' : Orientation I'' M''}

/-- Frames along a composition of maps. -/
theorem pushMap_comp_pushMap {f : M → M'} {g : M' → M''} {k : M → M''} (hgf : g ∘ f = k)
    {hf : o.Preserves o' f} {hcf : ContMDiff I I' 1 f} {h : finrank ℝ E = finrank ℝ E'}
    {hg : o'.Preserves o'' g} {hcg : ContMDiff I' I'' 1 g} {h' : finrank ℝ E' = finrank ℝ E''}
    {hk : o.Preserves o'' k} {hck : ContMDiff I I'' 1 k} {h'' : finrank ℝ E = finrank ℝ E''} :
    (pushMap hg hcg h').comp (pushMap hf hcf h) = pushMap hk hck h'' := by
  subst hgf
  exact ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl (funext fun i =>
    (tangentMap_comp_at _ (hcg.mdifferentiable one_ne_zero _)
      (hcf.mdifferentiable one_ne_zero _)).symm))

/-- **Frames along a straight line**: two maps between open parts of Euclidean space carry frames to
homotopic frames if the segments between their values and between their derivatives do not leave the
open part and the matrices of positive determinant. -/
theorem homotopic_pushMap_of_segment {n : ℕ}
    {U V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {f g : U → V}
    (hf : ContMDiff (𝓡 n) (𝓡 n) 1 f) (hg : ContMDiff (𝓡 n) (𝓡 n) 1 g)
    (hV : ∀ p, segment ℝ (f p : EuclideanSpace ℝ (Fin n)) (g p) ⊆ V)
    (hD : ∀ p, ∃ D D' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasMFDerivAt (𝓡 n) (𝓡 n) f p D ∧ HasMFDerivAt (𝓡 n) (𝓡 n) g p D' ∧
        ∀ t ∈ Icc (0 : ℝ) 1, 0 < ((1 - t) • D + t • D').det) :
    ∃ (ho : ((Orientation.euclidean n).restrictOpens U).Preserves
        ((Orientation.euclidean n).restrictOpens V) f)
      (ho' : ((Orientation.euclidean n).restrictOpens U).Preserves
        ((Orientation.euclidean n).restrictOpens V) g),
      (pushMap ho hf rfl).Homotopic (pushMap ho' hg rfl) := by
  let τ := Real.smoothTransition
  have hτ (t) : τ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let θ (t : ℝ) (p : U) : V := ⟨(1 - τ t) • (f p : EuclideanSpace ℝ (Fin n)) + τ t • (g p).1,
    hV p ⟨1 - τ t, τ t, sub_nonneg.2 (hτ t).2, (hτ t).1, sub_add_cancel _ _, rfl⟩⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1 fun q : ℝ × U => θ q.1 q.2 := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) 1 fun q : ℝ × U => τ q.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact contMDiff_opens_iff.2 (((contMDiff_const.sub h2).smul
      ((contMDiff_opens_iff.1 hf).comp contMDiff_snd)).add
        (h2.smul ((contMDiff_opens_iff.1 hg).comp contMDiff_snd)))
  have h2 (t) : ((Orientation.euclidean n).restrictOpens U).Preserves
      ((Orientation.euclidean n).restrictOpens V) (θ t) := fun p => by
    obtain ⟨D, D', h3, h4, h5⟩ := hD p
    exact Orientation.preservesAt_restrictOpens_of_det_pos (hasMFDerivAt_opens_iff.2
      (((hasMFDerivAt_opens_iff.1 h3).const_smul _).add
        ((hasMFDerivAt_opens_iff.1 h4).const_smul _))) (h5 _ (hτ t))
  have h3 : θ 0 = f := funext fun p => Subtype.ext (by simp [θ, τ])
  have h4 : θ 1 = g := funext fun p => Subtype.ext (by simp [θ, τ])
  exact ⟨h3 ▸ h2 0, h4 ▸ h2 1, homotopic_pushMap h1 h2 h3 h4⟩

/-- **Maps that do not turn**: a map of an open part of Euclidean space to itself carries frames to
homotopic frames if the segments from the points to their images do not leave the open part and the
derivatives have positive quadratic forms. -/
theorem homotopic_pushMap_id {n : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {f : U → U} (hf : ContMDiff (𝓡 n) (𝓡 n) 1 f)
    (hU : ∀ p : U, segment ℝ (p : EuclideanSpace ℝ (Fin n)) (f p) ⊆ U)
    (hD : ∀ p, ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasMFDerivAt (𝓡 n) (𝓡 n) f p D ∧ ∀ v ≠ 0, 0 < ⟪D v, v⟫) :
    ∃ ho : ((Orientation.euclidean n).restrictOpens U).Preserves
        ((Orientation.euclidean n).restrictOpens U) f,
      (ContinuousMap.id _).Homotopic (pushMap ho hf rfl) := by
  obtain ⟨ho, ho', h⟩ := homotopic_pushMap_of_segment contMDiff_id hf hU fun p => by
    obtain ⟨D, hD, h⟩ := hD p
    refine ⟨_, D, hasMFDerivAt_id p, hD, fun t ht =>
      ContinuousLinearMap.det_pos_of_inner_pos fun v hv => ?_⟩
    refine (mem_Ioi.1 (convex_Ioi (0 : ℝ) (real_inner_self_pos.2 hv) (h v hv) (sub_nonneg.2 ht.2)
      ht.1 (sub_add_cancel _ _))).trans_eq ?_
    rw [smul_eq_mul, smul_eq_mul, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
    rfl
  refine ⟨ho', ?_⟩
  convert h
  exact ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl (funext fun i =>
    (congrFun tangentMap_id _).symm))

end OrientedFrameBundle

end Manifold
