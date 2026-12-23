import Canon.Other.Proofs.Lemmas.Manifold.Collar.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.FollowPoints
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.TQFT.Bordism
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Collars in which given curves run straight

A curve of a bordism that starts at the outgoing boundary, not tangent to it, is for a short time
the graph of a curve of the boundary over the height in the collar. Composing the collar with a
diffeomorphism that follows these curves gives a collar, of arbitrarily small range and with the
same parametrisation of the boundary, in which they run straight.

## Main results

* `Canon.exists_heightParam`
* `Canon.Bordism.exists_graph_over_height`
* `Canon.Bordism.exists_straightCollar`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

/-- A function that leaves zero with positive slope is, for a short time, a parameter. -/
theorem exists_heightParam {h : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hh : ContDiffOn ℝ ∞ h (Icc 0 ε))
    (h0 : h 0 = 0) (hd : 0 < derivWithin h (Icc 0 ε) 0) :
    ∃ a ∈ Ioc 0 ε, ∃ δ > 0, ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Icc 0 δ) ∧
      (∀ t ∈ Icc 0 a, h t ∈ Icc 0 δ ∧ θ (h t) = t ∧ 0 < derivWithin h (Icc 0 ε) t) ∧
      ∀ z ∈ Icc 0 δ, θ z ∈ Icc 0 a ∧ h (θ z) = z := by
  have hu := uniqueDiffOn_Icc hε
  have hc : ContinuousOn (derivWithin h (Icc 0 ε)) (Icc 0 ε) :=
    (hh.continuousOn_derivWithin hu (by simp))
  obtain ⟨τ, hτ, hτs⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc 0 (left_mem_Icc.2 hε.le)).eventually (lt_mem_nhds hd))
  set a : ℝ := min ε (τ / 2)
  have ha : 0 < a := lt_min hε (by positivity)
  have hsub : Icc 0 a ⊆ Icc 0 ε := Icc_subset_Icc_right (min_le_left _ _)
  have hpos : ∀ t ∈ Icc 0 a, 0 < derivWithin h (Icc 0 ε) t := fun t ht => hτs ⟨by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_right ε (τ / 2)], hsub ht⟩
  have hmono : StrictMonoOn h (Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a) (hh.continuousOn.mono hsub) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [← derivWithin_of_mem_nhds (f := h) (s := Icc 0 ε)
      (Icc_mem_nhds ht.1 (ht.2.trans_le (min_le_left _ _)))]
    exact hpos t (Ioo_subset_Icc_self ht)
  have hδ : 0 < h a := h0 ▸ hmono (left_mem_Icc.2 ha.le) (right_mem_Icc.2 ha.le) ha
  have himg : ∀ z ∈ Icc 0 (h a), ∃ t ∈ Icc 0 a, h t = z := fun z hz =>
    intermediate_value_Icc ha.le (hh.continuousOn.mono hsub) (by rwa [h0])
  have hmaps : ∀ t ∈ Icc 0 a, h t ∈ Icc 0 (h a) := fun t ht =>
    ⟨h0 ▸ hmono.monotoneOn (left_mem_Icc.2 ha.le) ht ht.1,
      hmono.monotoneOn ht (right_mem_Icc.2 ha.le) ht.2⟩
  let θ : ℝ → ℝ := invFunOn h (Icc 0 a)
  have hθ : ∀ z ∈ Icc 0 (h a), θ z ∈ Icc 0 a ∧ h (θ z) = z := fun z hz =>
    ⟨invFunOn_mem (himg z hz), invFunOn_eq (himg z hz)⟩
  have hθl : ∀ t ∈ Icc 0 a, θ (h t) = t := fun t ht =>
    hmono.injOn (hθ _ (hmaps t ht)).1 ht (hθ _ (hmaps t ht)).2
  have hθc : ContinuousOn θ (Icc 0 (h a)) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨h '' (Icc 0 a ∩ C),
      (((isCompact_Icc.inter_right hC)).image_of_continuousOn
        (hh.continuousOn.mono (inter_subset_left.trans hsub))).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      exact ⟨⟨θ z, ⟨(hθ z hz').1, hz⟩, (hθ z hz').2⟩, hz'⟩
    · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, hz'⟩
      exact ⟨by rw [mem_preimage, hθl t ht]; exact htC, hz'⟩
  refine ⟨a, ⟨ha, min_le_left _ _⟩, h a, hδ, θ, fun z hz => ?_,
    fun t ht => ⟨hmaps t ht, hθl t ht, hpos t ht⟩, hθ⟩
  refine contDiffWithinAt_of_rightInvOn (uniqueDiffOn_Icc ha) (uniqueDiffOn_Icc hδ) (hh.mono hsub)
    hθc (fun w hw => (hθ w hw).1) (fun w hw => (hθ w hw).2) hz ?_
  have hd' : derivWithin h (Icc 0 a) (θ z) = derivWithin h (Icc 0 ε) (θ z) :=
    derivWithin_subset hsub (uniqueDiffOn_Icc ha _ (hθ z hz).1)
      ((hh.differentiableOn (by simp)) _ (hsub (hθ z hz).1))
  have hne : fderivWithin ℝ h (Icc 0 a) (θ z) 1 ≠ 0 := by
    rw [fderivWithin_derivWithin, hd']
    exact (hpos _ (hθ z hz).1).ne'
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
  · rw [show w = w • (1 : ℝ) by simp, map_smul, smul_eq_zero] at hw
    simpa using hw.resolve_right hne
  · exact ⟨(w / fderivWithin ℝ h (Icc 0 a) (θ z) 1) • (1 : ℝ), by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]⟩

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The inverse of the outgoing collar is smooth on its range. -/
lemma contMDiffOn_invFun_outCollar [Nonempty Y.carrier] :
    ContMDiffOn (collarModel d) (collarModel d) ∞ (invFun W.outCollar) (range W.outCollar) := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨Φ, hq, hΦ⟩ := W.isLocalDiffeomorph_outCollar q
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hmem : W.outCollar q ∈ Φ.target := by rw [hΦ hq]; exact Φ.map_source hq
  refine (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds hmem] with w hw
  have hs : Φ.toPartialEquiv.symm w ∈ Φ.source := Φ.map_target hw
  conv_lhs => rw [← Φ.right_inv hw]
  show invFun W.outCollar (Φ (Φ.toPartialEquiv.symm w)) = _
  rw [← hΦ hs]
  exact leftInverse_invFun W.isOpenEmbedding_outCollar.injective _

/-- The height of a point in the collar of the outgoing boundary, smooth. -/
lemma contMDiffOn_height [Nonempty Y.carrier] : ContMDiffOn (collarModel d) 𝓘(ℝ) ∞
    (fun w => halfLineCoord (invFun W.outCollar w).2) (range W.outCollar) :=
  (contMDiff_halfLineCoord.comp contMDiff_snd).comp_contMDiffOn W.contMDiffOn_invFun_outCollar

/-- A curve that starts at a point of the outgoing boundary, not tangent to it, is for a short
time the graph of a curve of the boundary over the height in the collar. -/
theorem exists_graph_over_height {γ : ℝ → W.carrier} {p : Y.carrier}
    (hγ : ContMDiffOn 𝓘(ℝ) (collarModel d) ∞ γ (Icc 0 1)) (h0 : γ 0 = W.outCollar (p, 0))
    (hv : mfderivWithin 𝓘(ℝ) (collarModel d) γ (Icc 0 1) 0 (1 : ℝ) ∉
      range (differential (𝓡 d) (collarModel d) (fun y => W.outCollar (y, 0)) p)) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ δ > 0, ∃ (x : ℝ → Y.carrier) (θ ζ : ℝ → ℝ),
      ContMDiffOn 𝓘(ℝ) (𝓡 d) ∞ x (Icc 0 δ) ∧ x 0 = p ∧ ContDiffOn ℝ ∞ ζ (Icc 0 a) ∧
      (∀ t ∈ Icc 0 a, ζ t ∈ Icc 0 δ ∧ θ (ζ t) = t ∧ 0 < derivWithin ζ (Icc 0 a) t ∧
        γ t = W.outCollar (x (ζ t), halfLineMk (ζ t))) ∧
      ∀ z ∈ Icc 0 δ, θ z ∈ Icc 0 a ∧ ζ (θ z) = z := by
  have : Nonempty Y.carrier := ⟨p⟩
  have hopen := W.isOpenEmbedding_outCollar.isOpen_range
  obtain ⟨τ, hτ, hτs⟩ := Metric.mem_nhdsWithin_iff.1
    ((hγ 0 (left_mem_Icc.2 zero_le_one)).continuousWithinAt.eventually
      (hopen.mem_nhds ⟨(p, 0), h0.symm⟩))
  set ε : ℝ := min 1 (τ / 2)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hsub : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (min_le_left _ _)
  have hin : ∀ t ∈ Icc 0 ε, γ t ∈ range W.outCollar := fun t ht => hτs ⟨by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_right 1 (τ / 2)], hsub ht⟩
  let q : ℝ → Y.Collar := fun t => invFun W.outCollar (γ t)
  have hq : ContMDiffOn 𝓘(ℝ) (collarModel d) ∞ q (Icc 0 ε) :=
    W.contMDiffOn_invFun_outCollar.comp (hγ.mono hsub) hin
  have hqe : ∀ t ∈ Icc 0 ε, W.outCollar (q t) = γ t := fun t ht => invFun_eq (hin t ht)
  have hq0 : q 0 = (p, 0) := by
    show invFun W.outCollar (γ 0) = _
    rw [h0]
    exact leftInverse_invFun W.isOpenEmbedding_outCollar.injective _
  let h : ℝ → ℝ := fun t => halfLineCoord (q t).2
  have hh : ContDiffOn ℝ ∞ h (Icc 0 ε) :=
    ((contMDiff_halfLineCoord.comp contMDiff_snd).comp_contMDiffOn hq).contDiffOn
  have hh0 : h 0 = 0 := by simp [h, hq0]
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) ε) 0 :=
    ((uniqueDiffOn_Icc hε) 0 (left_mem_Icc.2 hε.le)).uniqueMDiffWithinAt
  have hge : 0 ≤ derivWithin h (Icc 0 ε) 0 := by
    have hd0 := ((hh.differentiableOn (by simp)) 0 (left_mem_Icc.2 hε.le)).hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope, Icc_sdiff_left] at hd0
    have : (𝓝[Ioc 0 ε] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot hε
    refine ge_of_tendsto hd0 (eventually_nhdsWithin_of_forall fun t ht => ?_)
    rw [slope_def_field, hh0, sub_zero, sub_zero]
    exact div_nonneg (halfLineCoord_nonneg _) ht.1.le
  have hd : 0 < derivWithin h (Icc 0 ε) 0 := by
    refine lt_of_le_of_ne hge fun he => hv ?_
    have hdq := hq.mdifferentiableOn (by simp) 0 (left_mem_Icc.2 hε.le)
    have hcd : MDifferentiableAt (collarModel d) (collarModel d) W.outCollar (q 0) :=
      W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _
    set w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
      mfderivWithin 𝓘(ℝ) (collarModel d) q (Icc 0 ε) 0 (1 : ℝ)
    have hH : HasMFDerivAt (collarModel d) 𝓘(ℝ) (fun u : Y.Collar => halfLineCoord u.2) (q 0)
        ((EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1)))) :=
      (((EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp (q 0).2
          (𝓡∂ 1).hasMFDerivAt).comp (q 0) (hasMFDerivAt_snd (q 0))
    have hw : w.2 = 0 := by
      have hc := mfderiv_comp_mfderivWithin (g := fun u : Y.Collar => halfLineCoord u.2) 0
        hH.mdifferentiableAt hdq hu
      rw [hH.mfderiv, mfderivWithin_eq_fderivWithin] at hc
      have h1 := DFunLike.congr_fun hc (1 : ℝ)
      ext j
      rw [Subsingleton.elim j 0]
      exact (h1.symm.trans
        ((fderivWithin_derivWithin (f := h) (s := Icc 0 ε) (x := 0)).trans he.symm) :)
    have hface : HasMFDerivAt (𝓡 d) (collarModel d) (fun y => W.outCollar (y, 0)) p
        ((mfderiv (collarModel d) (collarModel d) W.outCollar (p, 0)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0)) :=
      (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) (p, 0)).hasMFDerivAt.comp p
        ((hasMFDerivAt_id p).prodMk (hasMFDerivAt_const (0 : EuclideanHalfSpace 1) p))
    have hc := mfderiv_comp_mfderivWithin (g := W.outCollar) 0 hcd hdq hu
    have hγ' : mfderivWithin 𝓘(ℝ) (collarModel d) γ (Icc 0 1) 0 =
        mfderivWithin 𝓘(ℝ) (collarModel d) (W.outCollar ∘ q) (Icc 0 ε) 0 := by
      rw [mfderivWithin_congr (f := γ) (f₁ := W.outCollar ∘ q) (fun t ht => hqe t ht)
        (hqe 0 (left_mem_Icc.2 hε.le))]
      exact (mfderivWithin_subset hsub hu
        (hγ.mdifferentiableOn (by simp) 0 (left_mem_Icc.2 zero_le_one))).symm
    refine ⟨w.1, ?_⟩
    rw [differential, hface.mfderiv, hγ', hc, ← hq0]
    show mfderiv (collarModel d) (collarModel d) W.outCollar (q 0) (w.1, 0) = _
    exact congrArg _ (Prod.ext rfl hw.symm : ((w.1, 0) : _ × EuclideanSpace ℝ (Fin 1)) = w)
  obtain ⟨a, ha, δ, hδ, θ, hθ, ht, hz⟩ := exists_heightParam hε hh hh0 hd
  refine ⟨a, ⟨ha.1, ha.2.trans (min_le_left _ _)⟩, δ, hδ, fun z => (q (θ z)).1, θ, h, ?_, ?_,
    hh.mono (Icc_subset_Icc_right ha.2), fun t htm => ?_, hz⟩
  · exact contMDiff_fst.comp_contMDiffOn (hq.comp hθ.contMDiffOn fun z hz' =>
      Icc_subset_Icc_right ha.2 (hz z hz').1)
  · show (q (θ 0)).1 = p
    rw [← hh0, (ht 0 (left_mem_Icc.2 ha.1.le)).2.1, hq0]
  · obtain ⟨h1, h2, h3⟩ := ht t htm
    refine ⟨h1, h2, ?_, ?_⟩
    · rwa [derivWithin_subset (Icc_subset_Icc_right ha.2) (uniqueDiffOn_Icc ha.1 t htm)
        (hh.differentiableOn (by simp) t (Icc_subset_Icc_right ha.2 htm))]
    · show γ t = W.outCollar ((q (θ (h t))).1, halfLineMk (halfLineCoord (q t).2))
      rw [h2, halfLineMk_coord]
      exact (hqe t (Icc_subset_Icc_right ha.2 htm)).symm

/-- In some collar of the outgoing boundary, with range of any small height in the old one and
with the same parametrisation of the boundary, the given graphs over the height run straight. -/
theorem exists_straightCollar {ι : Type*} [Finite ι] {p : ι → Y.carrier} (hp : Injective p)
    {x : ι → ℝ → Y.carrier} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hx : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 d) ∞ (x i) (Icc 0 δ₀)) (hx0 : ∀ i, x i 0 = p i) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ c : Y.Collar → W.carrier,
      IsOpenEmbedding c ∧ IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c ∧
      IsOrientationReversing Y.collarOrientation W.orientation c ∧
      (∀ y, c (y, 0) = W.outCollar (y, 0)) ∧
      range c = W.outCollar '' {q | halfLineCoord q.2 < δ} ∧
      ∀ i z, c (p i, z) = W.outCollar
        (x i (halfLineCoord (shrinkCoord δ z)), shrinkCoord δ z) := by
  filter_upwards [exists_family_follow_points (E := EuclideanSpace ℝ (Fin d)) hp hδ₀ hx hx0,
    self_mem_nhdsWithin] with δ hf (hδ : 0 < δ)
  obtain ⟨f, hf, hfb, hfd, hf0, hfp⟩ := hf
  let T : ℝ → EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun s z =>
    ⟨halfLineCoord (shrinkCoord δ z) / δ * Real.smoothTransition s,
      mul_nonneg (div_nonneg (halfLineCoord_nonneg _) hδ.le) (Real.smoothTransition.nonneg s),
      mul_le_one₀ ((div_le_one hδ).2 (halfLineCoord_shrinkCoord_lt hδ z).le)
        (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)⟩
  have hS : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (shrinkCoord δ) :=
    (isLocalDiffeomorph_shrinkCoord hδ).contMDiff
  have hT : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) (𝓡∂ 1) ∞ fun q : ℝ × EuclideanHalfSpace 1 =>
      T q.1 q.2 := by
    have h : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ fun q : ℝ × EuclideanHalfSpace 1 =>
        halfLineCoord (shrinkCoord δ q.2) / δ * Real.smoothTransition q.1 :=
      (contDiff_fst.mul contDiff_snd).contMDiff.comp
        ((((contDiff_id.div_const δ).contMDiff.comp (contMDiff_halfLineCoord.comp hS)).comp
          contMDiff_snd).prodMk_space
            (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst))
    exact contMDiff_iff_comp_subtypeVal_Icc.2 ⟨h.continuous.subtype_mk _, h⟩
  let G : ℝ → Y.Collar → Y.Collar := fun s q => (f (q.1, T s q.2), q.2)
  have hG : ContMDiff (𝓘(ℝ).prod (collarModel d)) (collarModel d) ∞ fun q : ℝ × Y.Collar =>
      G q.1 q.2 :=
    (hf.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
      (hT.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hGs : ∀ s, ContMDiff (collarModel d) (collarModel d) ∞ (G s) := fun s =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hGd : ∀ s q, Bijective (differential (collarModel d) (collarModel d) (G s) q) := by
    intro s q
    set L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      mfderiv (collarModel d) (𝓡 d) (fun q : Y.Collar => f (q.1, T s q.2)) q
    have hfs : ContMDiff (collarModel d) (𝓡 d) ∞ fun q : Y.Collar => f (q.1, T s q.2) :=
      contMDiff_fst.comp (hGs s)
    have h₁ : differential (collarModel d) (collarModel d) (G s) q = L.prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1))) :=
      ((hfs.mdifferentiable (by simp) q).hasMFDerivAt.prodMk (hasMFDerivAt_snd q)).mfderiv
    have hs : mfderiv (𝓡 d) (𝓡 d) (fun y => f (y, T s q.2)) q.1 = L.comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin 1))) :=
      ((hfs.mdifferentiable (by simp) q).hasMFDerivAt.comp q.1
        ((hasMFDerivAt_id q.1).prodMk (hasMFDerivAt_const q.2 q.1))).mfderiv
    have hb := hfd (T s q.2) q.1
    rw [hs] at hb
    rw [h₁]
    have hl : ∀ u v, L (u, v) = L (u, 0) + L (0, v) := fun u v => by rw [← map_add]; simp
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · obtain ⟨hw₁, hw₂⟩ := Prod.ext_iff.1 hw
      obtain ⟨u, v⟩ := w
      obtain rfl : v = 0 := hw₂
      exact Prod.ext ((injective_iff_map_eq_zero _).1 hb.1 u hw₁) rfl
    · obtain ⟨u, hu⟩ := hb.2 (w.1 - L (0, w.2))
      refine ⟨(u, w.2), Prod.ext ?_ rfl⟩
      show L (u, w.2) = w.1
      exact (hl u w.2).trans
        (by rw [show L (u, 0) = w.1 - L (0, w.2) from hu, sub_add_cancel])
  have hG0 : G 0 = id := funext fun q => Prod.ext
    (show f (q.1, T 0 q.2) = q.1 by
      rw [show T 0 q.2 = 0 from Subtype.ext (by simp [T, Real.smoothTransition.zero])]
      exact hf0 q.1) rfl
  have hGo : IsOrientationPreserving Y.collarOrientation Y.collarOrientation (G 1) := fun q => by
    refine preservesOrientation_family (f := fun z : ℝ × Y.Collar => G z.1 z.2)
      (fun s => (hG.of_le (by simp)).contMDiffAt) (fun s => hGd s q) _ _ ?_
    rw [show (fun z => G 0 z) = id from hG0, hG0]
    exact isOrientationPreserving_id _ q
  have hGb : Bijective (G 1) := by
    refine ⟨fun u v e => ?_, fun u => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      obtain ⟨u₁, u₂⟩ := u
      obtain ⟨v₁, v₂⟩ := v
      obtain rfl : u₂ = v₂ := e₂
      exact Prod.ext ((hfb _).1 e₁) rfl
    · obtain ⟨y, hy⟩ := (hfb (T 1 u.2)).2 u.1
      exact ⟨(y, u.2), Prod.ext hy rfl⟩
  have hinvc : Continuous (Equiv.ofBijective (G 1) hGb).symm := by
    set e := Equiv.ofBijective (G 1) hGb
    refine continuous_iff_isClosed.2 fun C hC => ?_
    rw [← Equiv.image_eq_preimage_symm]
    let R : Set ((Y.carrier × EuclideanHalfSpace 1) × Y.carrier) :=
      {r | f (r.2, T 1 r.1.2) = r.1.1 ∧ (r.2, r.1.2) ∈ C}
    have hR : IsClosed R :=
      (isClosed_eq (hf.continuous.comp (continuous_snd.prodMk
          ((hT.comp (contMDiff_const.prodMk contMDiff_id)).continuous.comp
            (continuous_snd.comp continuous_fst)))) (continuous_fst.comp continuous_fst)).inter
        (hC.preimage (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    convert isClosedMap_fst_of_compactSpace R hR using 1
    ext ⟨y, z⟩
    constructor
    · rintro ⟨⟨u, z'⟩, hu, huz⟩
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 huz
      exact ⟨((y, z'), u), ⟨h₁, hu⟩, rfl⟩
    · rintro ⟨⟨⟨y', z'⟩, u⟩, ⟨h₁, h₂⟩, h₃⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₃
      exact ⟨(u, z'), h₂, Prod.ext h₁ rfl⟩
  have hGh : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ (G 1) :=
    (show Y.Collar ≃ₘ^∞⟮collarModel d, collarModel d⟯ Y.Collar from
      { toEquiv := Equiv.ofBijective (G 1) hGb
        contMDiff_toFun := hGs 1
        contMDiff_invFun := contMDiffOn_univ.1 <| contMDiffOn_of_rightInvOn isOpen_univ isOpen_univ
          (hGs 1).contMDiffOn hinvc.continuousOn (fun _ _ => mem_univ _)
          (fun u _ => (Equiv.ofBijective (G 1) hGb).apply_symm_apply u)
          fun u _ => hGd 1 _ }).isLocalDiffeomorph
  let S : Y.Collar → Y.Collar := Prod.map id (shrinkCoord δ)
  have hSl : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ S :=
    (Diffeomorph.refl (𝓡 d) Y.carrier ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_shrinkCoord hδ)
  have hSh : IsOrientationPreserving (ManifoldOrientation.halfSpace 1)
      (ManifoldOrientation.halfSpace 1) (shrinkCoord δ) := by
    intro z
    have : PreconnectedSpace (EuclideanHalfSpace 1) :=
      (Surjective.denseRange fun s => ⟨_, halfLineMk_coord s⟩).preconnectedSpace
        continuous_halfLineMk
    have h0 : shrinkCoord δ =ᶠ[𝓝 (0 : EuclideanHalfSpace 1)] id := by
      filter_upwards [continuous_halfLineCoord.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show halfLineCoord 0 < δ / 8 by rw [halfLineCoord_zero]; positivity))]
        with u hu using shrinkCoord_of_le hδ (le_of_lt hu)
    exact PreservesOrientationAt.of_isPreconnected (x := 0) isPreconnected_univ
      (fun y _ => (hS y).of_le (by simp))
      (fun y _ => bijective_differential (isLocalDiffeomorph_shrinkCoord hδ y) (by simp))
      (mem_univ _) ((preservesOrientationAt_id _).congr h0) (mem_univ z)
  have hSo : IsOrientationPreserving Y.collarOrientation Y.collarOrientation S :=
    (isOrientationPreserving_id Y.orientation).prodMap hSh mdifferentiable_id
      (hS.mdifferentiable (by simp))
  have hSd := hSl.mdifferentiable (by simp)
  refine ⟨W.outCollar ∘ S ∘ G 1, ?_, fun q => ((hGh q).comp _ _ (hSl _)).comp _ _
    (W.isLocalDiffeomorph_outCollar _), ?_, fun y => ?_, ?_, fun i z => ?_⟩
  · exact W.isOpenEmbedding_outCollar.comp
      ((hSl.isOpenEmbedding (injective_id.prodMap (shrinkCoord_injective hδ))).comp
        (hGh.isOpenEmbedding hGb.1))
  · exact IsOrientationPreserving.comp W.isOrientationReversing_outCollar
      (hSo.comp hGo hSd ((hGs 1).mdifferentiable (by simp)))
      (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))
      (hSd.comp ((hGs 1).mdifferentiable (by simp)))
  · show W.outCollar (f (y, T 1 0), shrinkCoord δ 0) = _
    rw [show T 1 0 = 0 from Subtype.ext (by simp [T, shrinkCoord_zero hδ]), hf0,
      shrinkCoord_zero hδ]
  · rw [range_comp, range_comp, hGb.2.range_eq, image_univ]
    congr 1
    ext ⟨y, w⟩
    refine ⟨fun ⟨u, hu⟩ => ?_, fun hw => ⟨(y, (shrinkPartialDiffeomorph hδ).invFun w),
      Prod.ext rfl ((shrinkPartialDiffeomorph hδ).right_inv hw)⟩⟩
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 hu
    exact halfLineCoord_shrinkCoord_lt hδ u.2
  · show W.outCollar (f (p i, T 1 z), shrinkCoord δ z) = _
    rw [hfp]
    congr 3
    show δ * (halfLineCoord (shrinkCoord δ z) / δ * Real.smoothTransition 1) = _
    rw [Real.smoothTransition.one, mul_one, mul_div_cancel₀ _ hδ.ne']

end Bordism

end Canon

end
