import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon

/-!
# Bigons inside a disc

Two arcs with common ends in a closed disc bound a bigon in it, whose inside is inside the disc and
which no connected set reaches from the rim of the disc without crossing the arcs.

## Main results

* `Canon.Sutured.exists_isBigon_of_mapsTo`
-/

noncomputable section

open Set Metric Function Topology Bornology

namespace Canon.Sutured

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Two arcs with common ends in a closed disc bound a bigon in the disc. Its inside is in the
inside of the disc, and a connected part of the disc off the arcs that comes to the rim of the disc
misses it. -/
theorem exists_isBigon_of_mapsTo {D : ℂ → X} (hD : IsDiscMap D) {a b : ℝ → X}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hai : InjOn a (Icc 0 1)) (hbi : InjOn b (Icc 0 1)) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hab : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∉ b '' Icc 0 1)
    (haD : MapsTo a (Icc 0 1) (D '' closedBall 0 1))
    (hbD : MapsTo b (Icc 0 1) (D '' closedBall 0 1)) :
    ∃ g : ℂ → X, IsBigon (a '' Icc 0 1) (b '' Icc 0 1) g ∧ g 1 = a 0 ∧ g (-1) = a 1 ∧
      g '' sphere 0 1 = a '' Icc 0 1 ∪ b '' Icc 0 1 ∧
      g '' closedBall 0 1 ⊆ D '' closedBall 0 1 ∧ g '' ball 0 1 ⊆ D '' ball 0 1 ∧
      ∀ T ⊆ D '' closedBall 0 1, IsPreconnected T → Disjoint T (a '' Icc 0 1 ∪ b '' Icc 0 1) →
        (T ∩ D '' sphere 0 1).Nonempty → Disjoint T (g '' closedBall 0 1) := by
  classical
  -- the loop
  have hp : ∀ z ∈ sphere (0 : ℂ) 1, (1 - z.re) / 2 ∈ Icc (0 : ℝ) 1 := fun z hz => by
    have := abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_sphere_zero_iff_norm.1 hz).le)
    constructor <;> linarith [this.1, this.2]
  set γ : ℂ → X := fun z => if 0 ≤ z.im then a ((1 - z.re) / 2) else b ((1 - z.re) / 2)
  have hend : ∀ z ∈ sphere (0 : ℂ) 1, z.im = 0 → z = 1 ∨ z = -1 := fun z hz him => by
    have hre : |z.re| = 1 := by
      rw [Complex.abs_re_eq_norm.2 him, mem_sphere_zero_iff_norm.1 hz]
    rcases abs_eq zero_le_one |>.1 hre with h | h
    exacts [.inl (Complex.ext (by simp [h]) (by simp [him])),
      .inr (Complex.ext (by simp [h]) (by simp [him]))]
  have hγup : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → γ z = a ((1 - z.re) / 2) := fun z _ h => if_pos h
  have hγdown : ∀ z ∈ sphere (0 : ℂ) 1, z.im ≤ 0 → γ z = b ((1 - z.re) / 2) := fun z hz h => by
    rcases h.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · rw [hγup z hz h.ge]
      rcases hend z hz h with rfl | rfl <;> norm_num [h0, h1]
  have hγc : ContinuousOn γ (sphere 0 1) := by
    have hu : ContinuousOn (fun z : ℂ => a ((1 - z.re) / 2)) (sphere 0 1 ∩ {z | 0 ≤ z.im}) :=
      ha.comp (by fun_prop) fun z hz => hp z hz.1
    have hd : ContinuousOn (fun z : ℂ => b ((1 - z.re) / 2)) (sphere 0 1 ∩ {z | z.im ≤ 0}) :=
      hb.comp (by fun_prop) fun z hz => hp z hz.1
    refine ((hu.congr fun z hz => hγup z hz.1 hz.2).union_of_isClosed
      (hd.congr fun z hz => hγdown z hz.1 hz.2)
      (isClosed_sphere.inter (isClosed_le continuous_const Complex.continuous_im))
      (isClosed_sphere.inter (isClosed_le Complex.continuous_im continuous_const))).mono
      fun z hz => (le_total 0 z.im).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  have hpi : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1, z.re = w.re →
      (0 ≤ z.im ↔ 0 ≤ w.im) → z = w := fun z hz w hw hre hs => by
    have hz' := mem_sphere_zero_iff_norm.1 hz
    have hw' := mem_sphere_zero_iff_norm.1 hw
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at hz' hw'
    refine Complex.ext hre ?_
    have h : z.im ^ 2 = w.im ^ 2 := by rw [hre] at hz'; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact h
    · by_cases hzi : 0 ≤ z.im
      · linarith [hs.1 hzi]
      · exact absurd (hs.2 (by linarith [not_le.1 hzi])) hzi
  have hγi : InjOn γ (sphere 0 1) := by
    have mixed : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → w.im < 0 →
        γ z ≠ γ w := fun z hz w hw hzi hwi e => by
      rw [hγup z hz hzi, hγdown w hw hwi.le] at e
      have hw01 : (1 - w.re) / 2 ∈ Ioo (0 : ℝ) 1 := by
        have : |w.re| < 1 := (mem_sphere_zero_iff_norm.1 hw) ▸ Complex.abs_re_lt_norm.2 hwi.ne
        constructor <;> linarith [(abs_lt.1 this).1, (abs_lt.1 this).2]
      rcases (hp z hz).1.eq_or_lt with h | h
      · rw [← h, h0] at e
        linarith [hbi (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hw01) e, hw01.1]
      rcases (hp z hz).2.eq_or_lt with h' | h'
      · rw [h', h1] at e
        linarith [hbi (right_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hw01) e, hw01.2]
      exact hab _ ⟨h, h'⟩ (e ▸ mem_image_of_mem b (Ioo_subset_Icc_self hw01))
    intro z hz w hw e
    by_cases hzi : 0 ≤ z.im <;> by_cases hwi : 0 ≤ w.im
    · rw [hγup z hz hzi, hγup w hw hwi] at e
      exact hpi z hz w hw (by linarith [hai (hp z hz) (hp w hw) e]) (iff_of_true hzi hwi)
    · exact absurd e (mixed z hz w hw hzi (not_le.1 hwi))
    · exact absurd e.symm (mixed w hw z hz hwi (not_le.1 hzi))
    · rw [hγdown z hz (not_le.1 hzi).le, hγdown w hw (not_le.1 hwi).le] at e
      exact hpi z hz w hw (by linarith [hbi (hp z hz) (hp w hw) e]) (iff_of_false hzi hwi)
  have hrange : γ '' sphere 0 1 = a '' Icc 0 1 ∪ b '' Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      by_cases h : 0 ≤ z.im
      · exact .inl (hγup z hz h ▸ mem_image_of_mem a (hp z hz))
      · exact .inr (hγdown z hz (not_le.1 h).le ▸ mem_image_of_mem b (hp z hz))
    · have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, u ^ 2 = 1 →
          (⟨1 - 2 * t, u * Real.sqrt (1 - (1 - 2 * t) ^ 2)⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
        intro t ht u hu
        rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
        simp only [mul_pow, hu, one_mul, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (1 - 2 * t) ^ 2 by
          nlinarith [ht.1, ht.2])]
        ring
      rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨_, key t ht 1 (one_pow 2), ?_⟩
        rw [hγup _ (key t ht 1 (one_pow 2)) (by simp [Real.sqrt_nonneg])]
        exact congrArg a (by simp)
      · refine ⟨_, key t ht (-1) (by norm_num), ?_⟩
        rw [hγdown _ (key t ht (-1) (by norm_num)) (by simp [Real.sqrt_nonneg])]
        exact congrArg b (by simp)
  -- the disc
  set K := closedBall (0 : ℂ) 1
  set R := invFunOn D K
  have hR : ContinuousOn R (D '' K) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hD.continuousOn hD.injOn
  have hRK : ∀ x ∈ D '' K, R x ∈ K ∧ D (R x) = x := fun x hx => ⟨invFunOn_mem hx, invFunOn_eq hx⟩
  have hγD : MapsTo γ (sphere 0 1) (D '' K) := fun z hz => by
    by_cases h : 0 ≤ z.im
    · rw [hγup z hz h]; exact haD (hp z hz)
    · rw [hγdown z hz (not_le.1 h).le]; exact hbD (hp z hz)
  have hsph : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  let δ : Circle → ℂ := fun z => R (γ z)
  have hδ : Continuous δ := (hR.comp hγc hγD).comp_continuous continuous_subtype_val hsph
  have hδi : Injective δ := fun z w e => Subtype.ext (hγi (hsph z) (hsph w) (by
    rw [← (hRK _ (hγD (hsph z))).2, ← (hRK _ (hγD (hsph w))).2]
    exact congrArg D e))
  obtain ⟨J, hJc, hJi, hJs, hJo, hJb, -, hJfr⟩ := exists_jordan_disc hδ hδi
  have hδr : range δ = R '' (γ '' sphere 0 1) := Subset.antisymm
    (range_subset_iff.2 fun z => mem_image_of_mem _ (mem_image_of_mem _ (hsph z)))
    (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩, rfl⟩)
  have hJcl : MapsTo J K (closure (J '' ball 0 1)) := fun z hz =>
    ContinuousWithinAt.mem_closure_image ((hJc z hz).mono ball_subset_closedBall)
      (by rwa [closure_ball _ one_ne_zero])
  have hJK : MapsTo J K K := fun z hz => by
    refine mem_closedBall_zero_iff.2 (le_of_forall_gt_imp_ge_of_dense fun r hr => ?_)
    refine le_of_lt (mem_ball_zero_iff.1 (closure_subset_of_frontier_subset (Ω := ball 0 r)
      isBounded_ball ?_ hJo hJb ?_ (hJcl hz)))
    · rw [show (ball (0 : ℂ) r)ᶜ = closure (closedBall 0 r)ᶜ by
        rw [closure_compl, interior_closedBall _ (zero_lt_one.trans hr).ne']]
      exact (isPreconnected_compl_closedBall 0 r).closure
    · rw [hJfr, hδr]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 (hRK _ (hγD hw)).1).trans_lt hr)
  have hJball : J '' ball 0 1 ⊆ ball 0 1 := by
    have hsub : J '' ball 0 1 ⊆ K := image_subset_iff.2 fun z hz => hJK (ball_subset_closedBall hz)
    exact (interior_maximal hsub hJo).trans (interior_closedBall _ one_ne_zero).le
  have hG : IsDiscMap (D ∘ J) := ⟨hD.continuousOn.comp hJc hJK,
    fun z hz w hw e => hJi hz hw (hD.injOn (hJK hz) (hJK hw) e)⟩
  have hGs : (D ∘ J) '' sphere 0 1 = a '' Icc 0 1 ∪ b '' Icc 0 1 := by
    rw [image_comp, hJs, hδr, ← hrange, image_image]
    exact (image_congr fun x hx => (hRK x (by
      obtain ⟨z, hz, rfl⟩ := hx
      exact hγD hz)).2).trans (image_id' _)
  obtain ⟨g, hg, hgK, hgball, hg1, hgm1⟩ :=
    exists_isBigon_of_arcs hG ha hb hai hbi h0 h1 hab hGs.symm
  have hgs : g '' sphere 0 1 = a '' Icc 0 1 ∪ b '' Icc 0 1 := by
    rw [← closedBall_sdiff_ball, hg.isDiscMap.injOn.image_sdiff_subset ball_subset_closedBall,
      hgK, hgball, ← hG.injOn.image_sdiff_subset ball_subset_closedBall, closedBall_sdiff_ball, hGs]
  refine ⟨g, hg, hg1, hgm1, hgs, ?_, ?_, fun T hT hTc hTd hTe => ?_⟩
  · rw [hgK, image_comp]
    exact image_mono hJK.image_subset
  · rw [hgball, image_comp]
    exact image_mono hJball
  -- read in the parameter, the connected set misses the open inside and so the disc
  rw [hgK, image_comp]
  have hout : R '' T ⊆ (J '' K)ᶜ := by
    have hdis : ∀ x ∈ T, R x ∉ range δ := fun x hx hxr => by
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hδr.le hxr
      have hxz : γ z = x := by rw [← (hRK _ (hγD hz)).2, e, (hRK _ (hT hx)).2]
      exact disjoint_left.1 hTd hx (hrange ▸ hxz ▸ mem_image_of_mem γ hz)
    refine (hTc.image R (hR.mono hT)).subset_left_of_subset_union
      ((isCompact_closedBall _ _).image_of_continuousOn hJc).isClosed.isOpen_compl hJo
      (disjoint_compl_left.mono_right (image_mono ball_subset_closedBall)) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases h : R x ∈ J '' K
      · obtain ⟨z, hz, hzx⟩ := h
        rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h' | h'
        · exact .inr ⟨z, mem_ball_zero_iff.2 h', hzx⟩
        · exact absurd (hJs ▸ ⟨z, mem_sphere_zero_iff_norm.2 h', hzx⟩) (hdis x hx)
      · exact .inl h
    · obtain ⟨x, hxT, z, hz, rfl⟩ := hTe
      refine ⟨R (D z), mem_image_of_mem R hxT, fun ⟨w, hw, hwz⟩ => ?_⟩
      have hRz : R (D z) = z := hD.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hz)
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h' | h'
      · have := mem_ball_zero_iff.1 (hJball ⟨w, mem_ball_zero_iff.2 h', hwz.trans hRz⟩)
        rw [mem_sphere_zero_iff_norm.1 hz] at this
        exact lt_irrefl _ this
      · exact hdis _ hxT (hJs ▸ ⟨w, mem_sphere_zero_iff_norm.2 h', hwz⟩)
  refine disjoint_left.2 fun x hx hxJ => ?_
  obtain ⟨y, ⟨w, hw, rfl⟩, hyx⟩ := hxJ
  refine hout (mem_image_of_mem R hx) ⟨w, hw, ?_⟩
  rw [← hyx]
  exact (hD.injOn.leftInvOn_invFunOn (hJK hw)).symm

end Canon.Sutured

end
