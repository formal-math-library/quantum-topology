import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Count
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.FreeCap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.TubeArcs
import Canon.Other.Proofs.Lemmas.Topology.Plane.Caratheodory

/-!
# The index of a straight level in the first piece

A spherical level that is straight in the tube about the knot meets the edge of the thin cut
exterior near the knot in an arc with one suture over each of its `m` points of the knot, and
elsewhere near the sheet. A component of the level outside the cut either holds such an arc or
lies in the collar of the sheet, where it caps off. So the index in the first piece is at most
`2 m - 4`; the level need not be transversal to the sheet.

## Main results

* `Canon.Sutured.IsSurfaceExterior.eventually_levelIndex_firstPiece_le`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- High on a thin cut of the exterior one is near the sheet and off the sutures. -/
private theorem IsSurfaceExterior.re_nonneg_and_cutSign_ne_zero
    (hX : IsSurfaceExterior F τ E φ) {c ε : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε)
    (hsmall : 128 * ε < c ^ 3) {x : SphereThree} (hx : E.cutHeight φ ε x ≤ 0)
    (hh : c / 2 ≤ E.height x) :
    0 ≤ (φ x).re ∧ (E.cutHeight φ ε x = 0 → E.cutSign φ x ≠ 0) := by
  have hn := hX.isSheet.norm_eq_one x (by linarith)
  have hle : Piece.cutGauge φ x * E.height x ≤ ε := sub_nonpos.1 hx
  have hG2 : Piece.cutGauge φ x * (c / 2) ≤ ε :=
    (mul_le_mul_of_nonneg_left hh (Complex.normSq_nonneg _)).trans hle
  have hGc : Piece.cutGauge φ x * 64 < c ^ 2 := by nlinarith
  have hre : 0 ≤ (φ x).re := by
    have := normSq_sub_one_eq hn
    rw [← Piece.cutGauge] at this
    nlinarith
  refine ⟨hre, fun he h0 => ?_⟩
  replace he : Piece.cutGauge φ x * E.height x = ε := sub_eq_zero.1 he
  have hG : 0 < Piece.cutGauge φ x := pos_of_mul_pos_left (he ▸ hε) (by linarith)
  have h1 : Piece.cutGauge φ x ≤ 2 * (φ x).im ^ 2 := normSq_sub_one_le_two_mul hn hre
  have h2 : (φ x).im ^ 2 ≤ Piece.cutGauge φ x := sq_im_le_normSq_sub_one _
  rw [Piece.cutSign, hX.sign_eq, sub_eq_zero] at h0
  have hu : 0 < (φ x).im := by nlinarith
  have h3 : c / 8 ≤ (φ x).im := by nlinarith
  nlinarith

/-- A straight level meets the knot in finitely many points when it crosses it. -/
private theorem IsSurfaceExterior.finite_level_of_crossing (hX : IsSurfaceExterior F τ E φ)
    {z : SphereThree → ℝ} (hz : Continuous z) {r : ℝ} {g : Circle → ℝ} {R : ℝ} (hR : 0 < R)
    (hstraight : ∀ θ, ∀ w : ℂ, ‖w‖ < R →
      (z (toSphereThree (τ (θ, w))) = r ∨ g θ = r) → z (toSphereThree (τ (θ, w))) = g θ)
    (hcross : ∀ t, g (Circle.exp t) = r → deriv (fun s => g (Circle.exp s)) t ≠ 0) :
    {θ | g θ = r}.Finite := by
  have hcore : {θ | g θ = r} = {θ | z (toSphereThree (τ (θ, 0))) = r} := by
    have hR' : ‖(0 : ℂ)‖ < R := by rwa [norm_zero]
    exact Set.ext fun θ => ⟨fun h => (hstraight θ 0 hR' (Or.inr h)).trans h,
      fun h => (hstraight θ 0 hR' (Or.inl h)).symm.trans h⟩
  have hcl : IsCompact {θ | g θ = r} := hcore ▸ (isClosed_eq (hz.comp
    (contMDiff_toSphereThree.continuous.comp (hX.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const)))) continuous_const).isCompact
  have hloc : ∀ θ ∈ {θ | g θ = r}, ∃ U ∈ 𝓝 θ, U ∩ {θ | g θ = r} ⊆ {θ} := by
    intro θ hθ
    obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
    have hd := (differentiableAt_of_deriv_ne_zero (hcross t hθ)).hasDerivAt.eventually_ne
      (hcross t hθ) (c := r)
    rw [eventually_nhdsWithin_iff] at hd
    refine ⟨_, isLocalHomeomorph_circleExp.isOpenMap.image_mem_nhds hd, ?_⟩
    rintro _ ⟨⟨u, hu, rfl⟩, hu'⟩
    by_contra hne
    exact hu (fun h => hne (congrArg Circle.exp h)) hu'
  choose! U hU hUsub using hloc
  obtain ⟨t, ht, htc⟩ := hcl.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun θ hθ => ?_
  obtain ⟨a, hat, hθa⟩ := mem_iUnion₂.1 (htc hθ)
  exact (hUsub a (ht a hat) ⟨hθa, hθ⟩ : θ = a) ▸ Finset.mem_coe.2 hat

/-- For small widths the index of a straight level in the first piece is at most twice the points
of the knot on it less four. -/
theorem IsSurfaceExterior.eventually_levelIndex_firstPiece_le (hX : IsSurfaceExterior F τ E φ)
    {z : SphereThree → ℝ} (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {r : ℝ}
    (hsphere : Nonempty ((z ⁻¹' {r} : Set SphereThree) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {g : Circle → ℝ} (hne : ∃ θ, g θ = r) {R : ℝ} (hR : 1 < R)
    (hstraight : ∀ θ, ∀ w : ℂ, ‖w‖ < R →
      (z (toSphereThree (τ (θ, w))) = r ∨ g θ = r) → z (toSphereThree (τ (θ, w))) = g θ)
    (hcross : ∀ t, g (Circle.exp t) = r → deriv (fun s => g (Circle.exp s)) t ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = P₀.sutures → P₀.IsRegularLevel z r →
        P₀.levelIndex z r ≤ 2 * ({θ | g θ = r}.ncard : ℤ) - 4 := by
  set f : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  have hf : Injective f := (LeftInverse.injective ofSphereThree_toSphereThree).comp
    hX.isOpenEmbedding.injective
  obtain ⟨c, hc, hc1, hcR⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 + c < R ^ 2 :=
    ⟨min 1 ((R ^ 2 - 1) / 2), lt_min one_pos (by nlinarith), min_le_left _ _, by
      nlinarith [min_le_right (1 : ℝ) ((R ^ 2 - 1) / 2)]⟩
  obtain ⟨S⟩ := hX.isSheet.nonempty_widthFlow hc hc1
  have hg := hX.finite_level_of_crossing hz.continuous (zero_lt_one.trans hR) hstraight hcross
  have hb := S.bound_pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (c ^ 3 / 128)
    (min (S.bound ^ 2) (4 * c / (16 / c ^ 2 + 1))) by positivity)]
    with ε hε P₀ hheight hsign hfilled hl
  obtain ⟨hε, hεlt⟩ := hε
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ (by norm_num : (0 : ℝ) < 128),
    lt_div_iff₀ (by positivity : (0 : ℝ) < 16 / c ^ 2 + 1)] at hεlt
  obtain ⟨hsmall, hεb, hεT⟩ := hεlt
  rw [mul_comm] at hsmall
  -- the ends of the arcs and the suture on them
  set T := √(4 * c / ε - 1)
  have hTpos : 16 / c ^ 2 < 4 * c / ε - 1 := by
    have : 16 / c ^ 2 + 1 < 4 * c / ε := by rw [lt_div_iff₀ hε]; linarith
    linarith
  have hT2 : T ^ 2 = 4 * c / ε - 1 :=
    Real.sq_sqrt ((show 0 ≤ 16 / c ^ 2 by positivity).trans hTpos.le)
  have hεT2 : ε * (1 + T ^ 2) = 4 * c := by
    rw [hT2, add_sub_cancel, mul_div_cancel₀ _ hε.ne']
  have hcT : 4 < c * T := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, hT2]
    have := mul_lt_mul_of_pos_left hTpos (pow_pos hc 2)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hlow : ∀ t, |t| ≤ T → ε * (1 + t ^ 2) ≤ 4 * c := fun t ht =>
    le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (sq_le_sq.2 (ht.trans (le_abs_self T)))) hε.le) hεT2
  have hlow4 : ∀ t, |t| ≤ T → ε * (1 + t ^ 2) ≤ 4 := fun t ht => by linarith [hlow t ht]
  obtain ⟨t₀, ht₀, h₀⟩ := intermediate_value_Icc (f := fun t => ε * t * (1 + t ^ 2))
    (Real.sqrt_nonneg (4 * c / ε - 1)) (by fun_prop) (show (16 : ℝ) ∈ Icc _ _ from
      ⟨by simp, by
        rw [show ε * T * (1 + T ^ 2) = ε * (1 + T ^ 2) * T by ring, hεT2]
        linarith⟩)
  have ht₀T : |t₀| ≤ T := by rw [abs_of_nonneg ht₀.1]; exact ht₀.2
  set q := edgeArc τ ε
  have hqc : ∀ θ, Continuous (q θ) := fun θ =>
    (hX.continuous_edgeArc ε).comp (continuous_const.prodMk continuous_id)
  have hqedge : ∀ θ t, |t| ≤ T → q θ t ∈ P₀.edge := fun θ t ht => by
    show P₀.height _ = 0
    rw [hheight]
    exact hX.cutHeight_edgeArc hε (hlow4 t ht)
  have hqsut : ∀ θ t, |t| ≤ T → (q θ t ∈ P₀.sutures ↔ t = t₀) := fun θ t ht =>
    ⟨fun h => (hX.cutSign_edgeArc_eq_zero_iff hε (hlow4 t ht) h₀).1 ((hsign _ h.1).2.1 h.2),
      fun h => ⟨hqedge θ t ht, (hsign _ (hqedge θ t ht)).2.2
        ((hX.cutSign_edgeArc_eq_zero_iff hε (hlow4 t ht) h₀).2 h)⟩⟩
  have hfar : ∀ x ∈ P₀.edge, c / 2 ≤ E.height x → 0 ≤ (φ x).re ∧ x ∉ P₀.sutures :=
    fun x hx hh =>
      have he : E.cutHeight φ ε x = 0 := (congrFun hheight x).symm.trans hx
      have h := hX.re_nonneg_and_cutSign_ne_zero hc hc1 hε hsmall he.le hh
      ⟨h.1, fun hs => h.2 he ((hsign x hx).2.1 hs.2)⟩
  have hnear : ∀ x ∈ P₀.edge, E.height x < c → ∃ θ t, |t| ≤ T ∧ q θ t = x ∧
      ε * (1 + t ^ 2) < 4 * c := fun x hx hh => by
    obtain ⟨θ, t, ht, he⟩ := hX.exists_edgeArc_eq hε hc1 ((congrFun hheight x).symm.trans hx) hh
    refine ⟨θ, t, abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _), he, ht⟩
    have := mul_lt_mul_iff_right₀ hε |>.1 (hεT2 ▸ ht)
    linarith
  have hradius : ∀ t, |t| ≤ T → √(1 + ε * (1 + t ^ 2) / 4) < R := fun t ht => by
    rw [Real.sqrt_lt' (by linarith)]
    linarith [hlow t ht]
  have hqlevel : ∀ θ t, |t| ≤ T → (z (q θ t) = r ↔ g θ = r) := fun θ t ht => by
    have h := hstraight θ _ ((norm_edgeArc_radius ε t).trans_lt (hradius t ht))
    exact ⟨fun h' => (h (Or.inl h')).symm.trans h', fun h' => (h (Or.inr h')).trans h'⟩
  -- the sutures on the level
  have hqinj : Injective fun θ => q θ t₀ := fun a b h => congrArg Prod.fst (hf h)
  have hsut : P₀.sutures ∩ z ⁻¹' {r} = (fun θ => q θ t₀) '' {θ | g θ = r} := by
    refine Subset.antisymm (fun x ⟨hxs, hxz⟩ => ?_) ?_
    · obtain ⟨θ, t, ht, rfl, -⟩ := hnear x hxs.1
        (not_le.1 fun h => (hfar x hxs.1 (by linarith)).2 hxs)
      obtain rfl := (hqsut θ t ht).1 hxs
      exact ⟨θ, (hqlevel θ t ht).1 hxz, rfl⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨(hqsut θ t₀ ht₀T).2 rfl, (hqlevel θ t₀ ht₀T).2 hθ⟩
  -- the arc over a point of the level is in one curve
  have harc : ∀ d ∈ P₀.levelCurves z r, ∀ θ, g θ = r →
      ∀ t, |t| ≤ T → q θ t ∈ d → ∀ s, |s| ≤ T → q θ s ∈ d := by
    rintro _ ⟨a, -, rfl⟩ θ hθ t ht htd s hs
    rw [connectedComponentIn_eq htd]
    refine ((isPreconnected_Icc (a := -T) (b := T)).image _
      (hqc θ).continuousOn).subset_connectedComponentIn ⟨t, abs_le.1 ht, rfl⟩ ?_
      ⟨s, abs_le.1 hs, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hqedge θ u (abs_le.2 hu), (hqlevel θ u (abs_le.2 hu)).2 hθ⟩
  have hdisc : ∀ f, IsDiscMap f → MapsTo f (closedBall 0 1) (P₀.edge \ P₀.filled) →
      (∀ x ∈ f '' sphere 0 1, c ≤ E.height x) → ∀ x ∈ f '' closedBall 0 1, c ≤ E.height x := by
    intro f hf hmaps hrim x hx
    by_contra! hh
    obtain ⟨θ, t, ht, rfl, htc⟩ := hnear x (hmaps.image_subset hx).1 hh
    have htt : t ≠ t₀ := fun h =>
      (hmaps.image_subset hx).2 (hfilled.ge ((hqsut θ t ht).2 h))
    have htT : |t₀| < T := by
      refine lt_of_le_of_ne ht₀T fun h => ?_
      have h' : ε * (1 + t₀ ^ 2) = 4 * c := by rw [← sq_abs, h, hεT2]
      have h₀' : ε * (1 + t₀ ^ 2) * t₀ = 16 := by rw [← h₀]; ring
      rw [h', show t₀ = T by rw [← h, abs_of_nonneg ht₀.1]] at h₀'
      linarith
    set J : Set ℝ := uIcc t t₀ \ {t₀}
    have hJ : IsPreconnected J := by
      rcases lt_or_gt_of_ne htt with h | h
      · rw [show J = Ico t t₀ by ext u; simp [J, uIcc_of_le h.le, lt_iff_le_and_ne]]
        exact isPreconnected_Ico
      · rw [show J = Ioc t₀ t by
          ext u; simp [J, uIcc_of_ge h.le, lt_iff_le_and_ne, and_comm, and_assoc]]
        exact isPreconnected_Ioc
    have hJT : ∀ u ∈ J, |u| ≤ T ∧ E.height (q θ u) < c := fun u hu => by
      have h2 : |u| ≤ max |t| |t₀| := abs_le.2 (uIcc_subset_Icc
        (abs_le.1 (le_max_left |t| |t₀|)) (abs_le.1 (le_max_right |t| |t₀|)) hu.1)
      have h3 := h2.trans (max_le ht ht₀T)
      refine ⟨h3, ?_⟩
      rw [(hX.height_edgeArc hε (hlow4 u h3)).1]
      have : u ^ 2 ≤ max |t| |t₀| ^ 2 := sq_abs u ▸ pow_le_pow_left₀ (abs_nonneg u) h2 2
      rcases max_choice |t| |t₀| with h | h <;> rw [h, sq_abs] at this
      · nlinarith
      · have : t₀ ^ 2 < T ^ 2 := sq_abs t₀ ▸ pow_lt_pow_left₀ htT (abs_nonneg _) two_ne_zero
        nlinarith [hεT2]
    have hJsub : q θ '' J ⊆ P₀.edge := image_subset_iff.2 fun u hu => hqedge θ u (hJT u hu).1
    rcases hf.subset_or_disjoint_of_disjoint_rim P₀.hasPlaneCharts_edge
      (fun w hw => (hmaps hw).1) (hJ.image _ (hqc θ).continuousOn) hJsub
      (disjoint_left.2 fun y ⟨u, hu, hy⟩ hy' =>
        (hJT u hu).2.not_ge (hy ▸ hrim y hy')) with h | h
    swap
    · exact disjoint_left.1 h (mem_image_of_mem _ ⟨left_mem_uIcc, htt⟩) hx
    have hcl : q θ t₀ ∈ f '' closedBall 0 1 :=
      hf.isCompact_image.isClosed.closure_subset_iff.2
        (h.trans (image_mono ball_subset_closedBall)) <|
          mem_closure_image (hqc θ).continuousAt <| by
            rcases lt_or_gt_of_ne htt with h | h
            · exact closure_mono (show Ico t t₀ ⊆ J from fun u hu =>
                ⟨Ico_subset_Icc_self.trans Icc_subset_uIcc hu, hu.2.ne⟩)
                (by rw [closure_Ico h.ne]; exact right_mem_Icc.2 h.le)
            · exact closure_mono (show Ioc t₀ t ⊆ J from fun u hu =>
                ⟨Ioc_subset_Icc_self.trans Icc_subset_uIcc' hu, hu.1.ne'⟩)
                (by rw [closure_Ioc h.ne]; exact left_mem_Icc.2 h.le)
    exact (hmaps.image_subset hcl).2 (hfilled.ge ((hqsut θ t₀ ht₀T).2 rfl))
  -- a component outside the cut with a low point holds a suture
  have hcentre : ∀ θ, ∀ w : ℂ, ‖w‖ < R → ‖w‖ < 2 → g θ = r →
      E.cutHeight φ ε (f (θ, w)) ≤ 0 →
      f (θ, 0) ∈ connectedComponentIn ({y | P₀.height y ≤ 0} ∩ z ⁻¹' {r}) (f (θ, w)) := by
    intro θ w hwR hw2 hθ h0
    refine (isPreconnected_Icc.image (fun s : ℝ => f (θ, (s : ℂ) * w))
      ((contMDiff_toSphereThree.continuous.comp hX.contMDiff.continuous).comp
        (continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const))).continuousOn
      ).subset_connectedComponentIn ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩ ?_
      ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩
    rintro _ ⟨s, hs, rfl⟩
    have hn : ‖(s : ℂ) * w‖ = s * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hle : s * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
    refine ⟨show P₀.height _ ≤ 0 from ?_, (hstraight θ _ (hn.trans_lt (hle.trans_lt hwR))
      (Or.inr hθ)).trans hθ⟩
    have hh : E.height (f (θ, (s : ℂ) * w)) = (s * ‖w‖) ^ 2 - 1 :=
      (hX.height_tube θ _ (hn.trans_lt (hle.trans_lt hw2))).trans (by rw [hn])
    rw [hheight, Piece.cutHeight, hh]
    rcases le_or_gt (s * ‖w‖) 1 with h1 | h1
    · have : Piece.cutGauge φ (f (θ, (s : ℂ) * w)) * ((s * ‖w‖) ^ 2 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
          (by nlinarith [mul_nonneg hs.1 (norm_nonneg w)])
      linarith
    · have hs0 : s ≠ 0 := fun h => by rw [h, zero_mul] at h1; linarith
      have hw1 : 1 < ‖w‖ := h1.trans_le hle
      have hφs : φ (f (θ, (s : ℂ) * w)) = φ (f (θ, w)) := by
        rw [show φ (f (θ, (s : ℂ) * w)) = _ from hX.angle_tube θ _ (by rw [hn]; linarith)
            (hn.trans_lt (hle.trans_lt hw2)),
          show φ (f (θ, w)) = _ from hX.angle_tube θ w (by linarith) hw2, hn, Complex.ofReal_mul,
          mul_div_mul_left _ _ (by exact_mod_cast hs0)]
      have hhw : E.height (f (θ, w)) = ‖w‖ ^ 2 - 1 := hX.height_tube θ w hw2
      rw [Piece.cutHeight, Piece.cutGauge, hhw] at h0
      rw [Piece.cutGauge, hφs]
      nlinarith [mul_le_mul_of_nonneg_left (show (s * ‖w‖) ^ 2 ≤ ‖w‖ ^ 2 by gcongr)
        (Complex.normSq_nonneg (φ (f (θ, w)) - 1))]
  have hmain := hl.levelIndex_le_of_filled hz hsphere hfilled (hsut ▸ hg.image _)
    (hsut ▸ (show {θ | g θ = r}.Nonempty from hne).image _) ?_ ?_
  · rwa [hsut, ncard_image_of_injective _ hqinj] at hmain
  swap
  · intro d hd hdis x hx
    set Y := connectedComponentIn ({y | P₀.height y ≤ 0} ∩ z ⁻¹' {r}) x
    have hdsub := P₀.pattern.subset_of_mem_curves _ hd.1
    have hsub : d ⊆ {y | P₀.height y ≤ 0} ∩ z ⁻¹' {r} :=
      hdsub.trans (inter_subset_inter_left _ fun y (hy : P₀.height y = 0) => hy.le)
    have hdY : d ⊆ Y := by
      obtain ⟨a, -, rfl⟩ := hd.1
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hx hsub
    by_cases hYh : ∀ y ∈ Y, c ≤ E.height y
    · by_contra! hno
      exact hd.2 (S.isTrivialCurve_of_forall hc hz hl hsphere hheight hε hεb.le
        (fun y hy hy0 => (hX.re_nonneg_and_cutSign_ne_zero hc hc1 hε hsmall hy0 hy).1)
        (fun y hy hyh hyf => (hfar y hy hyh).2 (hfilled.le hyf)) hdisc
        (mem_image_of_mem _ (hsub hx)) hYh hd.1 hdY fun d' hd' hne' hd'Y =>
          by_contra fun h => hno d' ⟨hd', h⟩ hne' hd'Y)
    push Not at hYh
    obtain ⟨y, hyY, hyh⟩ := hYh
    obtain ⟨hy0, hyz⟩ := connectedComponentIn_subset _ _ hyY
    obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := not_not.1 fun h =>
      (hX.one_le_height y h).not_gt (hyh.trans_le hc1)
    rw [mem_ball_zero_iff] at hw
    have hwR : ‖w‖ < R := by
      have h := hX.height_tube θ w hw
      rw [show E.height (f (θ, w)) = _ from h] at hyh
      nlinarith [norm_nonneg w]
    have hθ : g θ = r := (hstraight θ w hwR (Or.inl hyz)).symm.trans hyz
    have h1 := hcentre θ w hwR hw hθ ((congrFun hheight _).symm.trans_le hy0)
    rw [show f (θ, w) = (toSphereThree ∘ τ) (θ, w) from rfl] at h1
    set w₀ : ℂ := (√(1 + ε * (1 + t₀ ^ 2) / 4) : ℝ) * cotDirection t₀
    have hn := norm_edgeArc_radius ε t₀
    have hw₀ : ‖w₀‖ < R := hn.trans_lt (hradius t₀ ht₀T)
    have hs₀ := (hqsut θ t₀ ht₀T).2 rfl
    have h2 := hcentre θ w₀ hw₀ (hn.trans_lt ((Real.sqrt_lt' two_pos).2
      (by linarith [hlow4 t₀ ht₀T]))) hθ (hX.cutHeight_edgeArc hε (hlow4 t₀ ht₀T)).le
    have hsY : q θ t₀ ∈ Y := by
      show q θ t₀ ∈ connectedComponentIn _ x
      rw [connectedComponentIn_eq hyY, connectedComponentIn_eq h1, ← connectedComponentIn_eq h2]
      exact mem_connectedComponentIn
        ⟨show P₀.height _ ≤ 0 from le_of_eq hs₀.1, (hqlevel θ t₀ ht₀T).2 hθ⟩
    have hse : q θ t₀ ∈ P₀.edge ∩ z ⁻¹' {r} := ⟨hs₀.1, (hqlevel θ t₀ ht₀T).2 hθ⟩
    refine ⟨_, ⟨mem_image_of_mem _ hse, fun ⟨f', _, hmaps, hrim⟩ => ?_⟩, fun h =>
      disjoint_left.1 hdis (h ▸ mem_connectedComponentIn hse) hs₀, ?_⟩
    · obtain ⟨u, hu, hue⟩ := hrim.ge (mem_connectedComponentIn hse)
      exact (hmaps (sphere_subset_closedBall hu)).2 (hue ▸ hfilled.ge hs₀)
    · show _ ⊆ Y
      rw [show Y = connectedComponentIn ({y | P₀.height y ≤ 0} ∩ z ⁻¹' {r}) (q θ t₀) from
        connectedComponentIn_eq hsY]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hse) ((connectedComponentIn_subset _ _).trans
          (inter_subset_inter_left _ fun v (hv : P₀.height v = 0) => hv.le))
  intro d hd ⟨x, hxd, hxs⟩
  have hdsub := P₀.pattern.subset_of_mem_curves _ hd
  obtain ⟨θ, hθ, rfl⟩ : x ∈ (fun θ => q θ t₀) '' {θ | g θ = r} := hsut ▸ ⟨hxs, (hdsub hxd).2⟩
  have hfin : (d ∩ P₀.sutures).Finite := (hsut ▸ hg.image _ :
    (P₀.sutures ∩ z ⁻¹' {r}).Finite).subset fun y hy => ⟨hy.2, (hdsub hy.1).2⟩
  by_contra! h2
  have hone : d ∩ P₀.sutures = {q θ t₀} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨hxd, hxs⟩, fun y hy => ?_⟩
    by_contra hne'
    have := (one_lt_ncard_iff hfin).2 ⟨y, q θ t₀, hy, ⟨hxd, hxs⟩, hne'⟩
    omega
  obtain ⟨γ, hγ, hrange⟩ := hl.exists_circle hz hd
  obtain ⟨u, hu⟩ := hrange.ge hxd
  set S' : Set SphereThree := γ '' {u}ᶜ
  have hS' : IsPreconnected S' :=
    (isConnected_compl_singleton_circle u).isPreconnected.image _ γ.continuous.continuousOn
  have hmem : ∀ s, |s| ≤ T → s ≠ t₀ → q θ s ∈ S' := fun s hs hs₀ => by
    obtain ⟨v, hv⟩ := hrange.ge (harc d hd θ hθ t₀ ht₀T hxd s hs)
    refine ⟨v, fun h => hs₀ ((hqsut θ s hs).1 ?_), hv⟩
    rw [← hv, show v = u from h, hu]
    exact hxs
  have hnz : ∀ y ∈ S', E.cutSign φ y ≠ 0 := by
    rintro _ ⟨v, hv, rfl⟩ h0
    have hye : γ v ∈ P₀.edge := (hdsub (hrange ▸ mem_range_self v)).1
    exact hv (hγ ((hone.subset ⟨hrange ▸ mem_range_self v, hye, (hsign _ hye).2.2 h0⟩).trans
      hu.symm))
  have h0 : |(0 : ℝ)| ≤ T := by rw [abs_zero]; exact Real.sqrt_nonneg _
  have hTT : |T| ≤ T := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have ht0 : t₀ ≠ 0 := fun h => by simp [h] at h₀
  have hTne : T ≠ t₀ := fun h => by
    have h' : ε * (1 + t₀ ^ 2) * t₀ = 16 := by rw [← h₀]; ring
    rw [← h, hεT2] at h'
    linarith
  have hneg : E.cutSign φ (q θ T) ≤ 0 := by
    rw [hX.cutSign_edgeArc hε (hlow4 T hTT)]
    refine (div_neg_of_neg_of_pos ?_ (by positivity)).le
    rw [show ε * T * (1 + T ^ 2) = ε * (1 + T ^ 2) * T by ring, hεT2]
    linarith
  have hpos : 0 ≤ E.cutSign φ (q θ 0) := by
    rw [hX.cutSign_edgeArc hε (hlow4 0 h0)]
    norm_num
  obtain ⟨y, hy, hy0⟩ := hS'.intermediate_value (hmem T hTT hTne) (hmem 0 h0 ht0.symm)
    (E.contMDiff_cutSign hX.isSheet.contMDiff).continuous.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg, hpos⟩)
  exact hnz y hy hy0

end Canon.Sutured

end
