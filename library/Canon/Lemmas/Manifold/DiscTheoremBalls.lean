/-
The disc theorem in a connected open set of interior points.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Port.Manifold.Supported.Diffeomorph
import Canon.Manifold.Orientation.Euclidean

/-!
# The disc theorem

In a connected open set `W` of interior points of an oriented manifold any two positively oriented
balls correspond on their closed unit balls under a diffeomorphism with compact support in `W`.

## Main results

* `Manifold.exists_diffeomorph_extend_ball`: a compactly supported diffeomorphism of Euclidean
  space extends along a ball.
* `Manifold.exists_diffeomorph_apply_eq_compactlySupported`: homogeneity with compact supports.
* `Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected`: the disc theorem.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- An orientation-preserving map of Euclidean space has positive Jacobian. -/
theorem Orientation.det_pos_of_preservesAt_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (h : (Orientation.euclidean n).PreservesAt (Orientation.euclidean n) f x) :
    0 < LinearMap.det (fderiv ℝ f x).toLinearMap := by
  obtain ⟨B₀, hB, hBo⟩ := h
  let B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := B₀
  have hB' : (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (fderiv ℝ f x).toLinearMap := by
    ext v : 1
    exact (hB v).trans (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x)) v :)
  rw [← hB']
  let oV : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
    _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  exact (_root_.Orientation.map_eq_iff_det_pos oV B (Fintype.card_fin _)).1
    ((Orientation.reindex_finCongr_self _ _).symm.trans hBo)

/-- A map which embeds a neighbourhood of the closed unit ball with positive Jacobian at the
centre agrees on the ball with a diffeomorphism of compact support. -/
theorem exists_compactlySupported_diffeomorph_eqOn_ball {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hDU : closedBall 0 1 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f U)
    (hbij : ∀ x ∈ U, Bijective (fderiv ℝ f x)) (hdet : 0 < (fderiv ℝ f 0).det) :
    ∃ (g : EuclideanSpace ℝ (Fin n) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n))
      (C : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact C ∧ (∀ x ∉ C, g x = x) ∧ ∀ x ∈ closedBall 0 1, g x = f x := by
  obtain ⟨Θ, hΘ, hag⟩ := exists_supportedFamily_eqOn_ball hU hDU hf hinj hbij hdet
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨C, hC, -, hid⟩ := hΘ.2.2.2
  exact ⟨⟨⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩, (hΘ.contDiff 1).contMDiff,
    (hΘ'.contDiff 1).contMDiff⟩, C, hC, hid 1, fun x hx => hag.self_of_nhdsSet x hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ}

/-- A diffeomorphism of Euclidean space with compact support extends along an embedding of the
space to a diffeomorphism which preserves every orientation and is fixed off the image of the
support. -/
theorem exists_diffeomorph_extend_ball {i : EuclideanSpace ℝ (Fin n) → M}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ i) (hinj : Injective i)
    (h : EuclideanSpace ℝ (Fin n) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n))
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (hhC : ∀ v ∉ C, h v = v) :
    ∃ g : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Orientation I M, o.Preserves o g) ∧
      (∀ v, g (i v) = i (h v)) ∧ ∀ x ∉ i '' C, g x = x := by
  have hemb : IsOpenEmbedding i :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap
  obtain ⟨Φ, -, hΦ, -, hout⟩ := Port.exists_diffeomorph_extend (P := ℝ) hemb hi.contMDiff
    (fun v => ((hi v).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (g := fun _ => h) (h.contMDiff.comp contMDiff_snd) (fun _ => h.bijective)
    (fun _ v => ((h.isLocalDiffeomorph v).mfderivToContinuousLinearEquiv (by simp)).bijective)
    hC fun _ v hv => hhC v hv
  refine ⟨Φ 0, fun o => Orientation.preserves_iff_forall_preservesAt.2 fun x => ?_, hΦ 0, hout 0⟩
  have hloc := (Φ 0).isLocalDiffeomorph
  set S := {y | o.PreservesAt o (Φ 0) y}
  have hS : IsClopen S :=
    ⟨isClosed_of_closure_subset fun y hy =>
        Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) (hloc y) hy,
      isOpen_iff_mem_nhds.2 fun y hy => hy.eventually ((hloc y).contMDiffAt.of_le (by simp))⟩
  have hoff : ∀ y ∉ i '' C, y ∈ S := fun y hy =>
    (o.preservesAt_id y).congr_of_eventuallyEq (eventually_of_mem
      ((hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds hy) fun z hz =>
        (hout 0 z hz).symm)
  by_cases hx : x ∈ i '' C
  · obtain ⟨v, hv, rfl⟩ := hx
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hE | hE
    · refine (o.preservesAt_id (i v)).congr_of_eventuallyEq ?_
      filter_upwards [hemb.isOpen_range.mem_nhds (mem_range_self v)] with y hy
      obtain ⟨u, rfl⟩ := hy
      rw [hΦ, Subsingleton.elim (h u) u]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w, w ∉ C := by
        by_contra! hall
        exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n))
          (hC.isBounded.subset fun u _ => hall u)
      exact (isPreconnected_range hemb.continuous).subset_isClopen hS
        ⟨i w, mem_range_self w, hoff _ fun ⟨u, hu, e⟩ => hw (hinj e ▸ hu)⟩ (mem_range_self v)
  · exact hoff x hx

/-- Two points of a connected open set `W` of interior points are exchanged by a diffeomorphism
with compact support in `W` which preserves every orientation. -/
theorem exists_diffeomorph_apply_eq_compactlySupported {W : Set M} (hWo : IsOpen W)
    (hW : IsPreconnected W) (hWi : ∀ x ∈ W, I.IsInteriorPoint x) {a b : M} (ha : a ∈ W)
    (hb : b ∈ W) :
    ∃ φ : M ≃ₘ^∞⟮I, I⟯ M, φ a = b ∧ (∀ o : Orientation I M, o.Preserves o φ) ∧
      ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ x ∉ K, φ x = x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine hW.induction₂' (fun x y => ∃ φ : M ≃ₘ^∞⟮I, I⟯ M, φ x = y ∧
    (∀ o : Orientation I M, o.Preserves o φ) ∧
      ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ z ∉ K, φ z = z) (fun x hx => ?_) ?_ ha hb
  · obtain ⟨K, hK, hxK, hKW⟩ := exists_compact_subset hWo hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_exists_diffeomorph_apply_eq (hWi x hx)
      (mem_interior_iff_mem_nhds.1 hxK))] with y hy
    obtain ⟨φ, hφ, hφK, hφo, -⟩ := hy
    refine ⟨⟨φ, hφ, hφo, K, hK, hKW, hφK⟩, φ.symm, ?_, fun o => ?_, K, hK, hKW, fun z hz => ?_⟩
    · rw [← hφ]
      exact φ.symm_apply_apply x
    · exact (hφo o).of_inverse φ.apply_symm_apply (φ.contMDiff.mdifferentiable (by simp))
        (φ.symm.contMDiff.mdifferentiable (by simp))
    · exact (congrArg φ.symm (hφK z hz)).symm.trans (φ.symm_apply_apply z)
  · rintro x y z - - - ⟨φ, hφ, hφo, K, hK, hKW, hφK⟩ ⟨ψ, hψ, hψo, L, hL, hLW, hψL⟩
    refine ⟨φ.trans ψ, (congrArg ψ hφ).trans hψ, fun o => ?_, K ∪ L, hK.union hL,
      union_subset hKW hLW, fun w hw => ?_⟩
    · exact (hψo o).comp (hφo o) (ψ.contMDiff.mdifferentiable (by simp))
        (φ.contMDiff.mdifferentiable (by simp))
    · exact (congrArg ψ (hφK w fun h => hw (Or.inl h))).trans (hψL w fun h => hw (Or.inr h))

/-- **The disc theorem.**  Two positively oriented balls in a connected open set `W` of interior
points correspond on their closed unit balls under a diffeomorphism with compact support in `W`
which preserves every orientation. -/
theorem exists_diffeomorph_eqOn_ball_of_isPreconnected (o : Orientation I M) {W : Set M}
    (hWo : IsOpen W) (hW : IsPreconnected W) (hWi : ∀ x ∈ W, I.IsInteriorPoint x)
    {i i' : EuclideanSpace ℝ (Fin n) → M}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ i) (hinj : Injective i)
    (hio : (Orientation.euclidean n).Preserves o i) (hiW : ∀ v, i v ∈ W)
    (hi' : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ i') (hinj' : Injective i')
    (hio' : (Orientation.euclidean n).Preserves o i') (hiW' : ∀ v, i' v ∈ W) :
    ∃ g : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Orientation I M, o.Preserves o g) ∧
      (∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ x ∉ K, g x = x) ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g (i v) = i' v := by
  obtain ⟨φ, hφ, hφo, L, hL, hLW, hφL⟩ :=
    exists_diffeomorph_apply_eq_compactlySupported hWo hW hWi (hiW 0) (hiW' 0)
  let hloc := hi' 0
  set f := hloc.localInverse ∘ φ ∘ i with hf
  have hf0 : f 0 = 0 := by
    show hloc.localInverse (φ (i 0)) = 0
    rw [hφ]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  set U := (φ ∘ i) ⁻¹' hloc.localInverse.source with hU
  have hUo : IsOpen U :=
    hloc.localInverse.open_source.preimage (φ.continuous.comp hi.contMDiff.continuous)
  have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := by
    show φ (i 0) ∈ hloc.localInverse.source
    rw [hφ]
    exact hloc.localInverse_mem_source
  have hfs : ContDiffOn ℝ ∞ f U :=
    contMDiffOn_iff_contDiffOn.1 (hloc.contmdiffOn_localInverse.comp
      (φ.contMDiff.comp hi.contMDiff).contMDiffOn fun v hv => hv)
  have hev : i' ∘ f =ᶠ[𝓝 0] φ ∘ i := by
    filter_upwards [hUo.mem_nhds h0U] with v hv
    exact hloc.localInverse_right_inv hv
  have hdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap := by
    refine Orientation.det_pos_of_preservesAt_euclidean ?_
    refine Orientation.PreservesAt.of_comp_left
      (Orientation.preserves_iff_forall_preservesAt.1 hio' (f 0)) ?_
      ((hi' _).contMDiffAt.mdifferentiableAt (by simp))
      ((hfs.contDiffAt (hUo.mem_nhds h0U)).differentiableAt (by simp)).mdifferentiableAt
    exact (Orientation.PreservesAt.comp
      (Orientation.preserves_iff_forall_preservesAt.1 (hφo o) (i 0))
      (Orientation.preserves_iff_forall_preservesAt.1 hio 0)
      (φ.contMDiff.mdifferentiable (by simp) _)
      ((hi 0).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm
  obtain ⟨δ, hball, hδ0⟩ :=
    ((eventually_smul_mem_closedBall hUo h0U).and self_mem_nhdsWithin).exists
  have hδ : δ ≠ 0 := (hδ0 : 0 < δ).ne'
  have hd : ∀ v, δ • v ∈ U →
      fderiv ℝ (fun w => f (δ • w)) v = δ • fderiv ℝ f (δ • v) := fun v hv => by
    rw [fderiv_comp_smul]
  obtain ⟨ρ, C, hC, hρout, hρin⟩ :=
    exists_compactlySupported_diffeomorph_eqOn_ball (n := n) (f := fun v => δ • v) isOpen_univ
      (subset_univ _) (contDiff_id.const_smul δ).contDiffOn
      (smul_right_injective _ hδ).injOn
      (fun x _ => by
        rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin n) => δ • v) x =
          δ • ContinuousLinearMap.id ℝ _ from ((hasFDerivAt_id x).const_smul δ).fderiv]
        exact ⟨smul_right_injective _ hδ, fun y => ⟨δ⁻¹ • y, smul_inv_smul₀ hδ y⟩⟩)
      (by
        rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin n) => δ • v) 0 =
          δ • ContinuousLinearMap.id ℝ _ from
            ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).const_smul δ).fderiv]
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
        exact pow_pos hδ0 _)
  obtain ⟨Γ, K, hK, hΓK, hΓ⟩ :=
    exists_compactlySupported_diffeomorph_eqOn_ball (f := fun v => f (δ • v))
      (hUo.preimage (continuous_const_smul δ)) (fun v hv => hball v hv)
      (hfs.comp (contDiff_id.const_smul δ).contDiffOn fun _ h => h)
      (fun v (hv : δ • v ∈ U) w (hw : δ • w ∈ U) (e : f (δ • v) = f (δ • w)) => by
        refine smul_right_injective _ hδ (hinj (φ.injective ?_))
        exact (hloc.localInverse_right_inv hv).symm.trans
          ((congrArg i' e).trans (hloc.localInverse_right_inv hw)))
      (fun v (hv : δ • v ∈ U) => by
        rw [hd v hv]
        have hl : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f (δ • v) :=
          IsLocalDiffeomorphAt.comp _ _
            (IsLocalDiffeomorphAt.comp _ _ (hi _) (φ.isLocalDiffeomorph _))
            (PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ hloc.localInverse hv)
        have hb : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f (δ • v)) :=
          (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
        rw [mfderiv_eq_fderiv] at hb
        refine ⟨(smul_right_injective _ hδ).comp hb.1, fun y => ?_⟩
        obtain ⟨z, hz⟩ := hb.2 (δ⁻¹ • y)
        exact ⟨z, (congrArg (δ • ·) hz).trans (smul_inv_smul₀ hδ y)⟩)
      (by
        have h0 : δ • (0 : EuclideanSpace ℝ (Fin n)) ∈ U := by rwa [smul_zero]
        rw [hd 0 h0, smul_zero]
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          LinearMap.det_smul]
        exact mul_pos (pow_pos hδ0 _) hdet)
  obtain ⟨q, hq, hqi, hqout⟩ :=
    exists_diffeomorph_extend_ball hi hinj ρ hC hρout
  obtain ⟨r, hr, hri, hrout⟩ :=
    exists_diffeomorph_extend_ball hi' hinj' Γ hK hΓK
  refine ⟨(q.trans φ).trans r.symm, fun o' => ?_, ⟨i '' C ∪ L ∪ i' '' K,
    ((hC.image hi.contMDiff.continuous).union hL).union
      (hK.image hi'.contMDiff.continuous),
    union_subset (union_subset (image_subset_iff.2 fun v _ => hiW v) hLW)
      (image_subset_iff.2 fun v _ => hiW' v), fun x hx => ?_⟩, fun v hv => ?_⟩
  · exact ((hr o').of_inverse r.apply_symm_apply (r.contMDiff.mdifferentiable (by simp))
      (r.symm.contMDiff.mdifferentiable (by simp))).comp
        ((hφo o').comp (hq o') (φ.contMDiff.mdifferentiable (by simp))
          (q.contMDiff.mdifferentiable (by simp)))
        (r.symm.contMDiff.mdifferentiable (by simp))
        ((q.trans φ).contMDiff.mdifferentiable (by simp))
  · simp only [mem_union, not_or] at hx
    show r.symm (φ (q x)) = x
    rw [hqout x hx.1.1, hφL x hx.1.2]
    exact (congrArg r.symm (hrout x hx.2).symm).trans (r.symm_apply_apply x)
  · show r.symm (φ (q (i v))) = i' v
    have h1 : φ (i (δ • v)) = r (i' v) := by
      rw [hri, hΓ v hv]
      exact (hloc.localInverse_right_inv (hball v hv)).symm
    rw [hqi, hρin v hv, h1, r.symm_apply_apply]
where
  eventually_smul_mem_closedBall {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
      (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, δ • v ∈ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU 0 h0
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)]
      with δ (h1 : 0 < δ) (h2 : δ < ε) v hv
    rw [mem_closedBall_zero_iff] at hv
    refine hεU ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h1.le]
    exact (mul_le_of_le_one_right h1.le hv).trans_lt h2

end Manifold

end
