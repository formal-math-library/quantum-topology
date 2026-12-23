import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonChart
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldBoundary
import Canon.Other.Proofs.Lemmas.Topology.StarShapedBody

/-!
# Curves across a lens

A regular curve system in the upper half disc which meets the axis and the semicircle transversally,
avoids the corners, bounds no disc and makes no bigon with either side consists there of finitely
many disjoint chords from the axis to the semicircle.

## Main results

* `Canon.PlaneCurves.exists_disc_of_convex`: a Jordan curve in a convex body bounds a disc in it.
* `Canon.PlaneCurves.exists_lensChords`
-/

noncomputable section

open Complex Set Filter Function Metric Bornology
open scoped Topology ContDiff Real

namespace Canon.PlaneCurves

/-- The closed upper half disc is compact. -/
theorem isCompact_upperHalfBall : IsCompact upperHalfBall :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)

/-- The closed upper half disc is convex. -/
theorem convex_upperHalfBall : Convex ℝ upperHalfBall :=
  (convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)

/-- A Jordan curve in a compact convex set of the plane bounds a disc in it. -/
theorem exists_disc_of_convex {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K) {γ : Circle → ℂ}
    (hγ : Continuous γ) (hinj : Injective γ) (hγK : range γ ⊆ K) :
    ∃ F : ℂ → ℂ, IsDiscMap F ∧ F '' sphere 0 1 = range γ ∧ F '' closedBall 0 1 ⊆ K := by
  obtain ⟨F, hFc, hFi, hFs, hFo, hFb, hFp, hFf⟩ := exists_jordan_disc hγ hinj
  refine ⟨F, ⟨hFc, hFi⟩, hFs, ?_⟩
  rw [← ball_union_sphere, image_union, hFs, union_subset_iff]
  exact ⟨subset_closure.trans (subset_of_frontier_subset hFb.isCompact_closure hK hKc.isClosed
    (frontier_closure_subset.trans (hFf.trans_subset hγK))), hγK⟩

/-- Every point of the circle `ℝ / ℤ` is that of a number in `[0, 1)`. -/
private lemma exists_Ico_coe (p : AddCircle (1 : ℝ)) :
    ∃ s ∈ Ico (0 : ℝ) 1, (s : AddCircle (1 : ℝ)) = p :=
  ⟨_, by simpa using (AddCircle.equivIco (1 : ℝ) 0 p).2,
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply p⟩

/-- The Jordan curve made of two arcs with the same ends. -/
private lemma exists_loop {a b : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (hai : InjOn a (Icc 0 1)) (hbi : InjOn b (Icc 0 1))
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (hab : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∉ b '' Icc 0 1) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ = a '' Icc 0 1 ∪ b '' Icc 0 1 := by
  classical
  set f : ℝ → ℂ := fun t => if t ≤ 1 / 2 then a (2 * t) else b (2 - 2 * t)
  have hm : MapsTo (fun t : ℝ => 2 * t) (Icc 0 (1 / 2)) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm' : MapsTo (fun t : ℝ => 2 - 2 * t) (Icc (1 / 2) 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hf : ContinuousOn f (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (ha.comp (by fun_prop) hm).congr fun t ht => if_pos ht.2
    · refine (hb.comp (by fun_prop) hm').congr fun t ht => ?_
      rcases ht.1.eq_or_lt with e | h
      · subst e
        norm_num [f, h1]
      · exact if_neg h.not_ge
  have hfi : InjOn f (Ico 0 1) := by
    have key : ∀ s t : ℝ, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → s ≤ 1 / 2 → ¬t ≤ 1 / 2 →
        f s ≠ f t := fun s t hs ht hsh hth e => by
      simp only [f, if_pos hsh, if_neg hth] at e
      have hsI : 2 * s ∈ Icc (0 : ℝ) 1 := hm ⟨hs.1, hsh⟩
      have htI : 2 - 2 * t ∈ Icc (0 : ℝ) 1 := hm' ⟨(not_le.1 hth).le, ht.2.le⟩
      rcases hsI.1.eq_or_lt with h | h
      · rw [← h, h0] at e
        linarith [hbi (left_mem_Icc.2 zero_le_one) htI e, ht.2]
      rcases hsI.2.eq_or_lt with h' | h'
      · rw [h', h1] at e
        linarith [hbi (right_mem_Icc.2 zero_le_one) htI e, not_le.1 hth]
      · exact hab _ ⟨h, h'⟩ (e ▸ mem_image_of_mem b htI)
    intro s hs t ht e
    by_cases hsh : s ≤ 1 / 2 <;> by_cases hth : t ≤ 1 / 2
    · simp only [f, if_pos hsh, if_pos hth] at e
      linarith [hai (hm ⟨hs.1, hsh⟩) (hm ⟨ht.1, hth⟩) e]
    · exact absurd e (key s t hs ht hsh hth)
    · exact absurd e.symm (key t s ht hs hth hsh)
    · simp only [f, if_neg hsh, if_neg hth] at e
      linarith [hbi (hm' ⟨(not_le.1 hsh).le, hs.2.le⟩) (hm' ⟨(not_le.1 hth).le, ht.2.le⟩) e]
  have hf01 : f 0 = f 1 := by norm_num [f, h0]
  set L := AddCircle.liftIco 1 0 f
  have hLc : Continuous L := AddCircle.liftIco_zero_continuous hf01 hf
  have hLapply : ∀ t ∈ Ico (0 : ℝ) 1, L (t : AddCircle (1 : ℝ)) = f t := fun t ht =>
    AddCircle.liftIco_zero_coe_apply ht
  have hLi : Injective L := fun p q hpq => by
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico (0 : ℝ) 1, (s : AddCircle (1 : ℝ)) = p :=
      exists_Ico_coe p
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = q :=
      exists_Ico_coe q
    rw [hLapply s hs, hLapply t ht] at hpq
    rw [hfi hs ht hpq]
  let κ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)
  refine ⟨L ∘ κ.symm, hLc.comp κ.symm.continuous, hLi.comp κ.symm.injective, ?_⟩
  rw [range_comp, κ.symm.surjective.range_eq, image_univ]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico (0 : ℝ) 1, (s : AddCircle (1 : ℝ)) = p :=
      exists_Ico_coe p
    rw [hLapply s hs]
    by_cases h : s ≤ 1 / 2
    · exact .inl (by simp only [f, if_pos h]; exact mem_image_of_mem a (hm ⟨hs.1, h⟩))
    · exact .inr (by simp only [f, if_neg h]
                     exact mem_image_of_mem b (hm' ⟨(not_le.1 h).le, hs.2.le⟩))
  · rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨((t / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      rw [hLapply _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      simp only [f, if_pos (show t / 2 ≤ 1 / 2 by linarith [ht.2]), mul_div_cancel₀ t two_ne_zero]
    · rcases ht.1.eq_or_lt with h | h
      · refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
        rw [hLapply _ ⟨le_rfl, one_pos⟩, ← h]
        norm_num [f, h0]
      · rcases ht.2.eq_or_lt with h' | h'
        · refine ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
          rw [hLapply _ ⟨by norm_num, by norm_num⟩, h']
          norm_num [f, h1]
        · refine ⟨((1 - t / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
          rw [hLapply _ ⟨by linarith, by linarith⟩]
          simp only [f, if_neg (show ¬1 - t / 2 ≤ 1 / 2 by linarith)]
          ring_nf

/-- The closed upper half disc with the ends of its sides described. -/
private lemma boundary_cases {x : ℂ} (hx : x ∈ upperHalfBall) :
    (min x.im (1 - normSq x) = 0 ↔ x ∈ unitSegment ∨ x ∈ upperSemicircle) ∧
      0 ≤ min x.im (1 - normSq x) := by
  obtain ⟨hn, hi : 0 ≤ x.im⟩ := hx
  rw [mem_closedBall_zero_iff] at hn
  have hsq : normSq x ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg x) hn
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, le_min hi (by linarith)⟩
  · rcases min_choice x.im (1 - normSq x) with e | e <;> rw [e] at h
    · exact .inl (mem_unitSegment.2 ⟨h, abs_le.1 ((abs_re_le_norm x).trans hn)⟩)
    · refine .inr ⟨?_, hi⟩
      rw [normSq_eq_norm_sq] at h
      nlinarith [norm_nonneg x]
  · rcases h with h | h
    · rw [(mem_unitSegment.1 h).1]
      exact min_eq_left (by linarith)
    · rw [normSq_eq_norm_sq, h.1]
      simpa using hi

variable {C : Set ℂ}

/-- An interior point of the half disc has a short arc of the curve round it. -/
private lemma exists_arc_interior {x : ℂ} (hC : IsRegularCurveAt C x)
    (hxC : x ∈ C ∩ upperHalfBall) (hpos : 0 < min x.im (1 - normSq x)) :
    ∃ G : ℝ → (C ∩ upperHalfBall : Set ℂ), ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧
      G 0 = ⟨x, hxC⟩ ∧ IsOpen (G '' Ioo (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < min (G t : ℂ).im (1 - normSq (G t : ℂ)) := by
  classical
  obtain ⟨ψ, hxψ, -, -, hψC⟩ := hC.exists_curveChart
  have hp : ψ x = (0, (ψ x).2) := Prod.ext ((hψC x hxψ).1 hxC.1) rfl
  set b₀ := (ψ x).2
  set P : ℝ × ℝ → Prop := fun q => q ∈ ψ.target ∧ 0 < min (ψ.symm q).im (1 - normSq (ψ.symm q))
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), b₀), P q := by
    rw [← hp]
    refine (ψ.open_target.eventually_mem (ψ.map_source hxψ)).and ?_
    have hlim : Tendsto ψ.symm (𝓝 (ψ x)) (𝓝 x) := by
      simpa [ψ.left_inv hxψ] using (ψ.continuousAt_symm (ψ.map_source hxψ)).tendsto
    exact hlim.eventually ((continuous_im.min (continuous_const.sub continuous_normSq))
      |>.continuousAt.eventually_const_lt hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), b₀ + δ / 2 * t) ∈ ball ((0 : ℝ), b₀) δ :=
    fun t ht => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_pos (half_pos hδ)]
    refine ⟨hδ, lt_of_le_of_lt (mul_le_of_le_one_right (half_pos hδ).le (abs_le.2 ht)) ?_⟩
    linarith
  have hin : ∀ t ∈ Icc (-1 : ℝ) 1, ψ.symm (0, b₀ + δ / 2 * t) ∈ C ∩ upperHalfBall := fun t ht => by
    obtain ⟨htgt, hpos⟩ := hball _ (hmem t ht)
    refine ⟨(hψC _ (ψ.map_target htgt)).2 (by rw [ψ.right_inv htgt]), ?_,
      (hpos.trans_le (min_le_left _ _)).le⟩
    have := hpos.trans_le (min_le_right _ _)
    rw [mem_closedBall_zero_iff]
    rw [normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (ψ.symm (0, b₀ + δ / 2 * t))]
  set G : ℝ → (C ∩ upperHalfBall : Set ℂ) := fun t =>
    if h : t ∈ Icc (-1 : ℝ) 1 then ⟨_, hin t h⟩ else ⟨x, hxC⟩
  have hG : ∀ t ∈ Icc (-1 : ℝ) 1, (G t : ℂ) = ψ.symm (0, b₀ + δ / 2 * t) := fun t ht =>
    congrArg Subtype.val (dif_pos ht)
  refine ⟨G, ?_, fun s hs t ht h => ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ hG
    exact ψ.continuousOn_symm.comp (by fun_prop) fun t ht => (hball _ (hmem t ht)).1
  · have h' := congrArg Subtype.val h
    rw [hG s hs, hG t ht] at h'
    have := congrArg Prod.snd (ψ.symm.injOn (hball _ (hmem s hs)).1 (hball _ (hmem t ht)).1 h')
    exact mul_left_cancel₀ (half_pos hδ).ne' (add_left_cancel this)
  · refine Subtype.ext ?_
    rw [hG 0 (by simp), mul_zero, add_zero, ← hp, ψ.left_inv hxψ]
  · have himg : G '' Ioo (-1) 1 = Subtype.val ⁻¹'
        (ψ.source ∩ ψ ⁻¹' {q | |q.1| < δ ∧ |q.2 - b₀| < δ / 2}) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        have htI := Ioo_subset_Icc_self ht
        rw [mem_preimage, hG t htI]
        refine ⟨ψ.map_target (hball _ (hmem t htI)).1, ?_⟩
        rw [mem_preimage, ψ.right_inv (hball _ (hmem t htI)).1]
        refine ⟨by simpa using hδ, ?_⟩
        show |b₀ + δ / 2 * t - b₀| < δ / 2
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hδ)]
        exact mul_lt_of_lt_one_right (half_pos hδ) (abs_lt.2 ht)
      · rintro ⟨hy, -, hy2⟩
        refine ⟨((ψ y).2 - b₀) / (δ / 2), ?_, ?_⟩
        · rw [mem_Ioo, lt_div_iff₀ (half_pos hδ), div_lt_iff₀ (half_pos hδ)]
          exact ⟨by linarith [(abs_lt.1 hy2).1], by linarith [(abs_lt.1 hy2).2]⟩
        · have htI : ((ψ y).2 - b₀) / (δ / 2) ∈ Icc (-1 : ℝ) 1 := by
            rw [mem_Icc, le_div_iff₀ (half_pos hδ), div_le_iff₀ (half_pos hδ)]
            exact ⟨by linarith [(abs_lt.1 hy2).1], by linarith [(abs_lt.1 hy2).2]⟩
          refine Subtype.ext ?_
          rw [hG _ htI, mul_div_cancel₀ _ (half_pos hδ).ne', add_sub_cancel,
            show ((0 : ℝ), (ψ y).2) = ψ y from Prod.ext ((hψC _ hy).1 y.2.1).symm rfl,
            ψ.left_inv hy]
    rw [himg]
    exact (ψ.continuousOn.isOpen_inter_preimage ψ.open_source
      ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const))
          continuous_const))).preimage continuous_subtype_val
  · rw [hG t (Ioo_subset_Icc_self ht)]
    exact (hball _ (hmem t (Ioo_subset_Icc_self ht))).2

/-- A point of a side where the curve crosses it has a short arc of the curve ending at it. -/
private lemma exists_halfArc {x : ℂ} {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hxC : x ∈ C ∩ upperHalfBall)
    (hx : ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ q U ∧
      C ∩ U = U ∩ q ⁻¹' {0} ∧ Surjective (fderiv ℝ (fun z => (q z, h z)) x))
    (hh0 : h x = 0)
    (hloc : ∀ᶠ z in 𝓝 x,
      (z ∈ upperHalfBall ↔ 0 ≤ h z) ∧ (0 < h z → 0 < min z.im (1 - normSq z))) :
    ∃ G : ℝ → (C ∩ upperHalfBall : Set ℂ), ContinuousOn G (Icc 0 1) ∧ InjOn G (Icc 0 1) ∧
      G 0 = ⟨x, hxC⟩ ∧ IsOpen (G '' Ico 0 1) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, 0 < min (G t : ℂ).im (1 - normSq (G t : ℂ)) := by
  classical
  obtain ⟨q, U, hU, hxU, hq, hqC, hd⟩ := hx
  have hbij : Bijective (fderiv ℝ (fun z => (q z, h z)) x) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun z => (q z, h z)) x : ℂ →ₗ[ℝ] ℝ × ℝ))
      (by simp [Complex.finrank_real_complex])).2 hd, hd⟩
  obtain ⟨ψ, hxψ, hψU, hψ, -, -⟩ := exists_smoothChart hU (hq.prodMk hh.contDiffOn) hxU hbij
  have hψC : ∀ z ∈ ψ.source, z ∈ C ↔ (ψ z).1 = 0 := fun z hz => by
    rw [hψ hz]
    exact ⟨fun h' => (hqC.subset ⟨h', hψU hz⟩).2, fun h' => (hqC.superset ⟨hψU hz, h'⟩).1⟩
  have hp : ψ x = (0, 0) := Prod.ext ((hψC x hxψ).1 hxC.1) (by rw [hψ hxψ]; exact hh0)
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), p ∈ ψ.target ∧
      (ψ.symm p ∈ upperHalfBall ↔ 0 ≤ p.2) ∧
      (0 < p.2 → 0 < min (ψ.symm p).im (1 - normSq (ψ.symm p))) := by
    rw [← hp]
    have hlim : Tendsto ψ.symm (𝓝 (ψ x)) (𝓝 x) := by
      simpa [ψ.left_inv hxψ] using (ψ.continuousAt_symm (ψ.map_source hxψ)).tendsto
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hxψ), hlim.eventually hloc] with p hp' hl
    have he : h (ψ.symm p) = p.2 :=
      (congrArg Prod.snd (hψ (ψ.map_target hp'))).symm.trans (by rw [ψ.right_inv hp'])
    rw [he] at hl
    exact ⟨hp', hl.1, hl.2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hδ2 := half_pos hδ
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((0 : ℝ), δ / 2 * t) ∈ ball ((0 : ℝ), (0 : ℝ)) δ :=
    fun t ht => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hδ2.le ht.1)]
    exact ⟨hδ, lt_of_le_of_lt (mul_le_of_le_one_right hδ2.le ht.2) (by linarith)⟩
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ψ.symm (0, δ / 2 * t) ∈ C ∩ upperHalfBall := fun t ht => by
    obtain ⟨htgt, hH, -⟩ := hball _ (hmem t ht)
    exact ⟨(hψC _ (ψ.map_target htgt)).2 (by rw [ψ.right_inv htgt]),
      hH.2 (mul_nonneg hδ2.le ht.1)⟩
  set G : ℝ → (C ∩ upperHalfBall : Set ℂ) := fun t =>
    if h : t ∈ Icc (0 : ℝ) 1 then ⟨_, hin t h⟩ else ⟨x, hxC⟩
  have hG : ∀ t ∈ Icc (0 : ℝ) 1, (G t : ℂ) = ψ.symm (0, δ / 2 * t) := fun t ht =>
    congrArg Subtype.val (dif_pos ht)
  refine ⟨G, ?_, fun s hs t ht hst => ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (ψ.continuousOn_symm.comp (by fun_prop) fun t ht => (hball _ (hmem t ht)).1).congr hG
  · have h' := congrArg Subtype.val hst
    rw [hG s hs, hG t ht] at h'
    exact mul_left_cancel₀ hδ2.ne'
      (congrArg Prod.snd (ψ.symm.injOn (hball _ (hmem s hs)).1 (hball _ (hmem t ht)).1 h'))
  · refine Subtype.ext ?_
    rw [hG 0 (left_mem_Icc.2 zero_le_one), mul_zero, ← hp, ψ.left_inv hxψ]
  · have himg : G '' Ico 0 1 = Subtype.val ⁻¹'
        (ψ.source ∩ ψ ⁻¹' {p | |p.1| < δ / 2 ∧ |p.2| < δ / 2}) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        have htI := Ico_subset_Icc_self ht
        rw [mem_preimage, hG t htI]
        refine ⟨ψ.map_target (hball _ (hmem t htI)).1, ?_⟩
        rw [mem_preimage, ψ.right_inv (hball _ (hmem t htI)).1]
        refine ⟨by simpa using hδ2, ?_⟩
        show |δ / 2 * t| < δ / 2
        rw [abs_of_nonneg (mul_nonneg hδ2.le ht.1)]
        exact mul_lt_of_lt_one_right hδ2 ht.2
      · rintro ⟨hy, hy1, hy2⟩
        have hyb : ψ y ∈ ball ((0 : ℝ), (0 : ℝ)) δ := by
          rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
          exact ⟨by linarith, by linarith⟩
        have hnn : 0 ≤ (ψ y).2 := by
          refine (hball _ hyb).2.1.1 ?_
          rw [ψ.left_inv hy]
          exact y.2.2
        rw [abs_of_nonneg hnn] at hy2
        have htI : (ψ y).2 / (δ / 2) ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hnn hδ2.le, by
          rw [div_lt_one hδ2]; exact hy2⟩
        refine ⟨(ψ y).2 / (δ / 2), htI, Subtype.ext ?_⟩
        rw [hG _ (Ico_subset_Icc_self htI), mul_div_cancel₀ _ hδ2.ne',
          show ((0 : ℝ), (ψ y).2) = ψ y from Prod.ext ((hψC _ hy).1 y.2.1).symm rfl,
          ψ.left_inv hy]
    rw [himg]
    exact (ψ.continuousOn.isOpen_inter_preimage ψ.open_source
      ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))).preimage
          continuous_subtype_val
  · rw [hG t (Ioc_subset_Icc_self ht)]
    exact (hball _ (hmem t (Ioc_subset_Icc_self ht))).2.2 (mul_pos hδ2 ht.1)

/-- **Chords of a lens**: a curve system in the upper half disc which is transversal to its sides,
avoids the corners, bounds no disc and makes no bigon with a side is a finite family of disjoint
chords from the axis to the semicircle. -/
theorem exists_lensChords (hCc : IsClosed (C ∩ upperHalfBall))
    (hreg : ∀ x ∈ C ∩ upperHalfBall, IsRegularCurveAt C x)
    (hax : ∀ x ∈ C ∩ unitSegment, ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ q U ∧ C ∩ U = U ∩ q ⁻¹' {0} ∧
      Surjective (fderiv ℝ (fun z => (q z, z.im)) x))
    (hsemi : ∀ x ∈ C ∩ upperSemicircle, ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ q U ∧ C ∩ U = U ∩ q ⁻¹' {0} ∧
      Surjective (fderiv ℝ (fun z => (q z, 1 - normSq z)) x))
    (h1 : (1 : ℂ) ∉ C) (h2 : (-1 : ℂ) ∉ C)
    (hC₀ : Sutured.NoTrivialCircle upperHalfBall C)
    (hCB : ¬ Sutured.HasBigon upperHalfBall C unitSegment)
    (hAC : ¬ Sutured.HasBigon upperHalfBall upperSemicircle C) :
    ∃ (n : ℕ) (c : Fin n → ℝ → ℂ), (∀ i, ContinuousOn (c i) (Icc 0 1)) ∧
      (∀ i, InjOn (c i) (Icc 0 1)) ∧
      (∀ i, c i 0 ∈ unitSegment) ∧ (∀ i, c i 1 ∈ upperSemicircle) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (c i t).im ∧ ‖c i t‖ < 1) ∧
      Pairwise (Disjoint on fun i => c i '' Icc 0 1) ∧
      C ∩ upperHalfBall = ⋃ i, c i '' Icc 0 1 := by
  classical
  set Z := (C ∩ upperHalfBall : Set ℂ)
  have : CompactSpace Z :=
    isCompact_iff_compactSpace.1 (isCompact_upperHalfBall.of_isClosed_subset hCc inter_subset_right)
  set φ : Z → ℝ := fun z => min (z : ℂ).im (1 - normSq (z : ℂ))
  have hside : ∀ z ∈ C ∩ unitSegment, z.re ∈ Ioo (-1 : ℝ) 1 := fun z hz => by
    obtain ⟨hzi, hzr⟩ := mem_unitSegment.1 hz.2
    refine ⟨hzr.1.lt_of_ne fun e => h2 ?_, hzr.2.lt_of_ne fun e => h1 ?_⟩
    · rw [show (-1 : ℂ) = z from Complex.ext (by simp [e]) (by simp [hzi])]
      exact hz.1
    · rw [show (1 : ℂ) = z from Complex.ext (by simp [e]) (by simp [hzi])]
      exact hz.1
  have hsemi' : ∀ z ∈ C ∩ upperSemicircle, 0 < z.im := fun z ⟨hzC, hz, hzi⟩ => by
    refine hzi.lt_of_ne fun e => ?_
    have := normSq_eq_norm_sq z
    rw [hz, normSq_apply, ← e] at this
    rcases sq_eq_one_iff.1 (show z.re ^ 2 = 1 by linarith) with hr | hr
    · exact h1 ((show (1 : ℂ) = z from Complex.ext (by simp [hr]) (by simp [← e])) ▸ hzC)
    · exact h2 ((show (-1 : ℂ) = z from Complex.ext (by simp [hr]) (by simp [← e])) ▸ hzC)
  have hZ : OneManifoldBoundary φ := by
    refine ⟨(continuous_im.comp continuous_subtype_val).min (continuous_const.sub
      (continuous_normSq.comp continuous_subtype_val)), fun z => (boundary_cases z.2.2).2,
      fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨G, hG⟩ := exists_arc_interior (hreg z z.2) z.2 hz
      exact ⟨G, hG⟩
    rcases (boundary_cases z.2.2).1.1 hz with hs | hs
    · have hre := hside _ ⟨z.2.1, hs⟩
      have hn : normSq (z : ℂ) < 1 := by
        rw [normSq_apply, (mem_unitSegment.1 hs).1]
        nlinarith [hre.1, hre.2]
      obtain ⟨G, hG⟩ := exists_halfArc (h := Complex.im) imCLM.contDiff z.2 (hax _ ⟨z.2.1, hs⟩)
        (mem_unitSegment.1 hs).1 (by
          filter_upwards [continuous_normSq.continuousAt.eventually_lt_const hn] with w hw
          refine ⟨⟨fun h => h.2, fun h => ⟨?_, h⟩⟩, fun h => lt_min h (by linarith)⟩
          rw [mem_closedBall_zero_iff]
          rw [normSq_eq_norm_sq] at hw
          nlinarith [norm_nonneg w])
      exact ⟨G, hG⟩
    · have hi := hsemi' _ ⟨z.2.1, hs⟩
      obtain ⟨G, hG⟩ := exists_halfArc (h := fun w => 1 - normSq w)
        (contDiff_const.sub ((reCLM.contDiff.mul reCLM.contDiff).add
          (imCLM.contDiff.mul imCLM.contDiff)))
        z.2 (hsemi _ ⟨z.2.1, hs⟩) (by rw [normSq_eq_norm_sq, hs.1]; norm_num) (by
          filter_upwards [continuous_im.continuousAt.eventually_const_lt hi] with w hw
          refine ⟨⟨fun h => ?_, fun h => ⟨?_, le_of_lt hw⟩⟩, fun h => lt_min hw h⟩
          · have := (boundary_cases h).2
            exact this.trans (min_le_right _ _)
          · rw [mem_closedBall_zero_iff]
            rw [normSq_eq_norm_sq] at h
            nlinarith [norm_nonneg w])
      exact ⟨G, hG⟩
  -- each component is an arc from side to side
  have hinh : ∀ z : Z, φ z ≠ 0 → 0 < (z : ℂ).im ∧ ‖(z : ℂ)‖ < 1 := fun z hz => by
    have h := lt_of_le_of_ne (boundary_cases z.2.2).2 (Ne.symm hz)
    refine ⟨h.trans_le (min_le_left _ _), ?_⟩
    have := h.trans_le (min_le_right _ _)
    rw [normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (z : ℂ)]
  have hcomp : ∀ S ∈ range (connectedComponent : Z → Set Z), ∃ c : ℝ → ℂ,
      ContinuousOn c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧ c 0 ∈ unitSegment ∧
      c 1 ∈ upperSemicircle ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < (c t).im ∧ ‖c t‖ < 1) ∧
      c '' Icc 0 1 = Subtype.val '' S := by
    rintro _ ⟨z, rfl⟩
    rcases hZ.arc_or_circle z with ⟨e, he⟩ | ⟨⟨κ⟩, -⟩
    swap
    · exfalso
      set γ : Circle → ℂ := fun u => ((κ.symm u : Z) : ℂ)
      obtain ⟨F, hF, hFs, hFK⟩ := exists_disc_of_convex convex_upperHalfBall isCompact_upperHalfBall
        (γ := γ) ((continuous_subtype_val.comp continuous_subtype_val).comp κ.symm.continuous)
        (Subtype.val_injective.comp (Subtype.val_injective.comp κ.symm.injective))
        (range_subset_iff.2 fun u => (κ.symm u).1.2.2)
      refine hC₀ F hF (mapsTo_iff_image_subset.2 hFK) (mapsTo_iff_image_subset.2 ?_)
      rw [hFs]
      exact range_subset_iff.2 fun u => (κ.symm u).1.2.1
    set a : ℝ → ℂ := fun t => ((e (projIcc 0 1 zero_le_one t) : Z) : ℂ)
    have hac : Continuous a := (continuous_subtype_val.comp continuous_subtype_val).comp
      (e.continuous.comp continuous_projIcc)
    have hae : ∀ t : Icc (0 : ℝ) 1, a t = ((e t : Z) : ℂ) := fun t => by simp [a]
    have hai : InjOn a (Icc 0 1) := fun s hs t ht h => by
      have := e.injective (Subtype.val_injective (Subtype.val_injective
        ((hae ⟨s, hs⟩).symm.trans (h.trans (hae ⟨t, ht⟩)))))
      exact congrArg Subtype.val this
    have haC : ∀ t, a t ∈ C ∧ a t ∈ upperHalfBall := fun t => (e _).1.2
    have hain : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (a t).im ∧ ‖a t‖ < 1 := fun t ht => by
      have hne : φ (e ⟨t, Ioo_subset_Icc_self ht⟩).1 ≠ 0 := fun h0 =>
        ((he _).1 h0).elim ht.1.ne' ht.2.ne
      rw [show a t = _ from hae ⟨t, Ioo_subset_Icc_self ht⟩]
      exact hinh _ hne
    have haimg : a '' Icc 0 1 = Subtype.val '' connectedComponent z := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨_, (e _).2, rfl⟩
      · rintro _ ⟨w, hw, rfl⟩
        refine ⟨e.symm ⟨w, hw⟩, (e.symm ⟨w, hw⟩).2, ?_⟩
        rw [hae, e.apply_symm_apply]
    have hend : ∀ t : ℝ, t = 0 ∨ t = 1 → a t ∈ unitSegment ∨ a t ∈ upperSemicircle := fun t ht => by
      have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
      rw [show a t = _ from hae ⟨t, htI⟩]
      exact (boundary_cases (e ⟨t, htI⟩).1.2.2).1.1 ((he ⟨t, htI⟩).2 ht)
    have hor : ∀ t : ℝ, a t ∈ unitSegment → a t ∈ upperSemicircle → False := fun t hs hm =>
      (hsemi' _ ⟨(haC t).1, hm⟩).ne' (mem_unitSegment.1 hs).1
    rcases hend 0 (.inl rfl) with h0 | h0 <;> rcases hend 1 (.inr rfl) with h1' | h1'
    · -- both ends on the axis
      exfalso
      set b : ℝ → ℂ := fun t => (((a 0).re + t * ((a 1).re - (a 0).re) : ℝ) : ℂ)
      have hne : (a 1).re - (a 0).re ≠ 0 := fun e' => zero_ne_one <| (hai (by simp) (by simp)
        (Complex.ext (by linarith) (by rw [(mem_unitSegment.1 h0).1, (mem_unitSegment.1 h1').1])))
      have hb : ∀ t ∈ Icc (0 : ℝ) 1, b t ∈ unitSegment := fun t ht => by
        refine ⟨_, ?_, rfl⟩
        have h0' := (mem_unitSegment.1 h0).2
        have h1'' := (mem_unitSegment.1 h1').2
        constructor <;> nlinarith [ht.1, ht.2, h0'.1, h0'.2, h1''.1, h1''.2]
      have hbi : InjOn b (Icc 0 1) := fun s _ t _ h => by
        have := ofReal_inj.1 h
        exact mul_right_cancel₀ hne (by linarith)
      have hb0 : a 0 = b 0 := Complex.ext (by simp [b]) (by simp [b, (mem_unitSegment.1 h0).1])
      have hb1 : a 1 = b 1 := Complex.ext (by simp [b]) (by simp [b, (mem_unitSegment.1 h1').1])
      have hbc : ContinuousOn b (Icc 0 1) := (by fun_prop : Continuous b).continuousOn
      have hab : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∉ b '' Icc 0 1 := fun t ht ⟨r, hr, hre⟩ =>
        (hain t ht).1.ne' (hre ▸ (mem_unitSegment.1 (hb r hr)).1)
      obtain ⟨γ, hγ, hγi, hγr⟩ := exists_loop hac.continuousOn hbc hai hbi hb0 hb1 hab
      have hbH : ∀ t ∈ Icc (0 : ℝ) 1, b t ∈ upperHalfBall := fun t ht => by
        obtain ⟨hi, hr⟩ := mem_unitSegment.1 (hb t ht)
        exact ⟨by rw [mem_closedBall_zero_iff, ← abs_re_eq_norm.2 hi]; exact abs_le.2 hr, hi.ge⟩
      obtain ⟨F, hF, hFs, hFK⟩ := exists_disc_of_convex convex_upperHalfBall
        isCompact_upperHalfBall hγ hγi (by
          rw [hγr]
          exact union_subset (image_subset_iff.2 fun t _ => (haC t).2) (image_subset_iff.2 hbH))
      obtain ⟨g', hg', hg'c, -, -, -⟩ := Sutured.exists_isBigon_of_arcs hF hac.continuousOn hbc hai
        hbi hb0 hb1 hab (by rw [hFs, hγr])
      exact hCB ⟨g', hg'.mono (image_subset_iff.2 fun t _ => (haC t).1) (image_subset_iff.2 hb),
        mapsTo_iff_image_subset.2 (hg'c ▸ hFK)⟩
    · exact ⟨a, hac.continuousOn, hai, h0, h1', hain, haimg⟩
    · refine ⟨fun t => a (1 - t), (hac.comp (by fun_prop)).continuousOn, fun s hs t ht h => ?_,
        by simpa using h1', by simpa using h0,
        fun t ht => hain _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      · have := hai (x₁ := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (x₂ := 1 - t)
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ h
        linarith
      · rw [show (fun t => a (1 - t)) = a ∘ fun t => 1 - t from rfl, image_comp,
          image_const_sub_Icc]
        simpa using haimg
    · -- both ends on the semicircle
      exfalso
      have hI : ∀ t : ℝ, t = 0 ∨ t = 1 → a t = Complex.exp (arg (a t) * I) := fun t ht => by
        have hn : ‖a t‖ = 1 := by rcases ht with rfl | rfl; exacts [h0.1, h1'.1]
        conv_lhs => rw [← norm_mul_exp_arg_mul_I (a t), hn, ofReal_one, one_mul]
      set α := arg (a 0)
      set β := arg (a 1)
      have hαI : α ∈ Icc 0 π := ⟨arg_nonneg_iff.2 h0.2, arg_le_pi _⟩
      have hβI : β ∈ Icc 0 π := ⟨arg_nonneg_iff.2 h1'.2, arg_le_pi _⟩
      have hne : β - α ≠ 0 := fun e' => zero_ne_one <| hai (by simp) (by simp) (by
        rw [hI 0 (.inl rfl), hI 1 (.inr rfl), show arg (a 1) = arg (a 0) from sub_eq_zero.1 e'])
      set b : ℝ → ℂ := fun t => Complex.exp (((α + t * (β - α) : ℝ) : ℂ) * I)
      have hθ : ∀ t ∈ Icc (0 : ℝ) 1, α + t * (β - α) ∈ Icc 0 π := fun t ht => by
        constructor <;> nlinarith [ht.1, ht.2, hαI.1, hαI.2, hβI.1, hβI.2]
      have hb : ∀ t ∈ Icc (0 : ℝ) 1, b t ∈ upperSemicircle := fun t ht => by
        refine ⟨norm_exp_ofReal_mul_I _, ?_⟩
        rw [exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (hθ t ht).1 (hθ t ht).2
      have hbi : InjOn b (Icc 0 1) := fun s hs t ht h => by
        have hre := congrArg Complex.re h
        rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_re] at hre
        exact mul_right_cancel₀ hne (by linarith [Real.injOn_cos (hθ s hs) (hθ t ht) hre])
      have hb0 : a 0 = b 0 := by simp only [b, zero_mul, add_zero]; exact hI 0 (.inl rfl)
      have hb1 : a 1 = b 1 := by simp only [b, one_mul, add_sub_cancel]; exact hI 1 (.inr rfl)
      have hbc : ContinuousOn b (Icc 0 1) := (by fun_prop : Continuous b).continuousOn
      have hab : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∉ b '' Icc 0 1 := fun t ht ⟨r, hr, hre⟩ =>
        (hain t ht).2.ne (hre ▸ (hb r hr).1)
      have hba : ∀ t ∈ Ioo (0 : ℝ) 1, b t ∉ a '' Icc 0 1 := fun t ht ⟨r, hr, hre⟩ => by
        rcases hr.1.eq_or_lt with e' | e'
        · rw [← e', hb0] at hre
          exact ht.1.ne (hbi (by simp) (Ioo_subset_Icc_self ht) hre)
        rcases hr.2.eq_or_lt with e'' | e''
        · rw [e'', hb1] at hre
          exact ht.2.ne' (hbi (by simp) (Ioo_subset_Icc_self ht) hre)
        · exact hab r ⟨e', e''⟩ (hre ▸ mem_image_of_mem b (Ioo_subset_Icc_self ht))
      obtain ⟨γ, hγ, hγi, hγr⟩ :=
        exists_loop hbc hac.continuousOn hbi hai hb0.symm hb1.symm hba
      obtain ⟨F, hF, hFs, hFK⟩ := exists_disc_of_convex convex_upperHalfBall
        isCompact_upperHalfBall hγ hγi (by
          rw [hγr]
          exact union_subset (image_subset_iff.2 fun t ht =>
            ⟨mem_closedBall_zero_iff.2 (hb t ht).1.le, (hb t ht).2⟩)
            (image_subset_iff.2 fun t _ => (haC t).2))
      obtain ⟨g', hg', hg'c, -, -, -⟩ := Sutured.exists_isBigon_of_arcs hF hbc hac.continuousOn hbi
        hai hb0.symm hb1.symm hba (by rw [hFs, hγr])
      exact hAC ⟨g', hg'.mono (image_subset_iff.2 hb) (image_subset_iff.2 fun t _ => (haC t).1),
        mapsTo_iff_image_subset.2 (hg'c ▸ hFK)⟩
  have hfin := hZ.finite_components
  have := hfin.to_subtype
  obtain ⟨n, ⟨κ⟩⟩ := Finite.exists_equiv_fin (range (connectedComponent : Z → Set Z))
  choose c hcc hci hc0 hc1 hcin hcimg using fun i => hcomp (κ.symm i) (κ.symm i).2
  refine ⟨n, c, hcc, hci, hc0, hc1, hcin, fun i j hij => ?_, ?_⟩
  · show Disjoint (c i '' _) (c j '' _)
    rw [hcimg, hcimg, disjoint_image_iff Subtype.val_injective, disjoint_left]
    intro w hwi hwj
    obtain ⟨zi, hzi⟩ := (κ.symm i).2
    obtain ⟨zj, hzj⟩ := (κ.symm j).2
    rw [← hzi] at hwi
    rw [← hzj] at hwj
    exact hij (κ.symm.injective (Subtype.ext (by
      rw [← hzi, ← hzj, connectedComponent_eq hwi, connectedComponent_eq hwj])))
  · ext w
    refine ⟨fun hw => mem_iUnion.2 ⟨κ ⟨_, mem_range_self ⟨w, hw⟩⟩, ?_⟩, fun hw => ?_⟩
    · rw [hcimg, Equiv.symm_apply_apply]
      exact ⟨⟨w, hw⟩, mem_connectedComponent, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      rw [hcimg] at hi
      obtain ⟨v, -, rfl⟩ := hi
      exact v.2

end Canon.PlaneCurves

end
