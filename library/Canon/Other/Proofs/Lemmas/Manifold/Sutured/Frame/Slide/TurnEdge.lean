import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.OuterParts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.TurnSides

/-!
# The edge of a bridging square above the first turn

If an arc of the screen ends in the boxes and no suture outside them is on its far side, its ends,
those of the arcs of the levels below it and the sutures beyond it lie in the inner strips. So the
edge there runs from any point outside these strips to a foot at `t = 5/2` with one sign and on one
side of each of these arcs: above the gap of the first turn this happens in the bottom gap only,
and with the sign of the feet.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.sign_pos_of_bridge`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m n x₀ hi : ℝ}
  {s : ℝ → ℝ} {z u : N}

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A point of the edge on the sheet or the sutures in a box and in the disc of a strip is in an
inner strip before `t = 2`. -/
private theorem exists_lt_two_of_mem_boxes (hn : n ∈ S.slopes b)
    (hzD : z ∈ connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b n (5 / 2, S.top b)))
    (hz0 : P.height z = 0) (hzb : z ∈ S.boxes) (hz : φ' z = 1 ∨ P.sign z = 0) :
    ∃ k ∈ S.slopes b, ∃ t < 2, (t, 0) ∈ slidStrip (S.shape b) k ∧ S.point b k (t, 0) = z := by
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hzb
  have he := S.isSlideChart c
  have hp0 : p.2 = 0 := (he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 hz0
  have hzd := connectedComponentIn_subset _ _ hzD
  obtain ⟨k, hk, hst, hkp⟩ := h.exists_eq_point hp hp0.ge hzd
  have heq : S.point c k (p.1.im, p.2) = S.chart c p := congrArg (S.chart c) hkp
  obtain rfl : c = b := h.eq_of_mem_disc hn hk hst (by rw [heq]; exact hzD)
  rw [hp0] at hst heq hkp
  refine ⟨k, hk, p.1.im, not_le.1 fun ht => ?_, hst, heq⟩
  have hre : p.1.re < 0 :=
    (congrArg (fun r : ℂ × ℝ => r.1.re) hkp).symm.trans_lt (S.re_slidRay_of_two_le hk ht 0).1
  rcases hz with h1 | hs
  · exact (S.level_mem_Ioc ((S.mem_levels_of_two_le hk hst ht).1
      (heq.symm ▸ h.eq_one_of_eq_one hzd h1))).1.false
  · linarith [(he.sutures_between _ ((he.suture_iff p hp hp0).1 hs)).1]

/-- From a point of the edge outside the inner strips in the disc of a strip the edge runs to the
foot at `t = 5/2` of a ray, outside the inner strips until then. -/
private theorem exists_edge_path (hn : n ∈ S.slopes b)
    (huD : u ∈ connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b n (5 / 2, S.top b)))
    (hu0 : P.height u = 0) (hout : ∀ k ∈ S.slopes b, u ∉ S.innerStrip b k) :
    ∃ k ∈ S.slopes b, ∃ E : Set N, IsPreconnected E ∧ u ∈ E ∧ S.point b k (5 / 2, 0) ∈ E ∧
      E ⊆ connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b n (5 / 2, S.top b)) ∧
      (∀ y ∈ E, P.height y = 0) ∧
      ∀ y ∈ E, y ≠ S.point b k (5 / 2, 0) → ∀ k' ∈ S.slopes b, y ∉ S.innerStrip b k' := by
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b n (5 / 2, S.top b))
  have hD : D ∈ F₂.discs := h.disc_mem_discs hn
  have hDs := F₂.subset_discSet hD
  obtain ⟨g, hg, hgD, hrim⟩ := exists_param_rim hD
  have hexp : ∀ y ∈ D, (P.height y = 0 ∨ ∃ i, F₂.core i y = 0) →
      ∃ a ∈ Ioc (-π) π, g (Complex.exp (a * Complex.I)) = y := fun y hy hy' => by
    obtain ⟨w, hw, rfl⟩ := hgD.symm.subset hy
    have hw1 : ‖w‖ = 1 := (hrim w (mem_closedBall_zero_iff.1 hw)).2 hy'
    refine ⟨w.arg, Complex.arg_mem_Ioc w, congrArg g ?_⟩
    simpa [hw1] using Complex.norm_mul_exp_arg_mul_I w
  set c : ℝ → N := fun a => g (Complex.exp (a * Complex.I))
  have hc : Continuous c :=
    hg.continuousOn.comp_continuous (by fun_prop) fun a => by simp [Complex.norm_exp_ofReal_mul_I]
  have hcD : ∀ a, c a ∈ D := fun a =>
    hgD ▸ mem_image_of_mem g (by simp [Complex.norm_exp_ofReal_mul_I])
  have hcrim : ∀ a, P.height (c a) = 0 ∨ ∃ i, F₂.core i (c a) = 0 := fun a =>
    (hrim _ (Complex.norm_exp_ofReal_mul_I a).le).1 (Complex.norm_exp_ofReal_mul_I a)
  obtain ⟨a₀, ha₀, rfl⟩ := hexp u huD (.inl hu0)
  have h52 : ∀ k, ((5 / 2 : ℝ), (0 : ℝ)) ∈ slidStrip (S.shape b) k := fun k =>
    S.mem_slidStrip ⟨le_rfl, zero_le_one⟩
  obtain ⟨a₁, ha₁, hfoot⟩ := hexp _ (h.point_mem_disc hn (h52 n))
    (.inl ((S.height_point_nonneg hn (h52 n)).2.2 rfl))
  set a₂ := a₁ + 2 * π
  have hc₂ : c a₂ = S.point b n (5 / 2, 0) := by
    show g (Complex.exp ((↑(a₁ + 2 * π) : ℂ) * Complex.I)) = _
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one, hfoot]
  have ha₀₂ : a₀ ≤ a₂ := by linarith [ha₀.2, ha₁.1]
  -- the bottom reaches the edge in the strips only
  have hbottom : ∀ y ∈ D, P.height y = 0 → (∃ i, F₂.core i y = 0) →
      ∃ k ∈ S.slopes b, y ∈ S.innerStrip b k := by
    rintro y hy hy0 ⟨i, hi⟩
    obtain ⟨W, -, hWs, -, -, y', hy'W, j, hj, hy'⟩ := h.exists_preconnected_beyond hn
    obtain rfl : j = i := F₂.eq_of_core_eq_zero_of_mem_disc hD hy hi (hWs hy'W).1 hy'
    obtain ⟨p, hp, rfl⟩ := h.mouth_subset b j y hj hy0 hi.ge
    have he := S.isSlideChart b
    have hp0 : p.2 = 0 := (he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 hy0
    obtain ⟨k, hk, hst, hkp⟩ := h.exists_eq_point hp hp0.ge (hDs hy)
    obtain ⟨j', hj', -, hzero, -⟩ := h.box b p hp hp0.ge
    obtain rfl : j' = j := σ.injective (hj'.trans hj.symm)
    have hnorm := hzero.1 hi
    refine ⟨k, hk, _, ⟨hst, not_lt.1 fun ht => ?_⟩, congrArg (S.chart b) hkp⟩
    have := (he.core_small _ hnorm.le).2
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith [le_abs_self p.1.im]
  set W' := (⋃ k ∈ S.slopes b, S.innerStrip b k) ∪ {y | ∃ i, F₂.core i y = 0}
  have hW'c : IsClosed W' := by
    refine ((S.slopes b).finite_toSet.isClosed_biUnion fun k hk =>
      S.isClosed_innerStrip hk).union ?_
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (F₂.continuous_core i) continuous_const
  obtain ⟨T, ⟨hTI, hTW⟩, hTmin⟩ := (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (hW'c.preimage hc)) inter_subset_left).exists_isLeast
    ⟨a₂, right_mem_Icc.2 ha₀₂, show c a₂ ∈ W' from
      .inl (mem_iUnion₂.2 ⟨n, hn, hc₂ ▸ ⟨_, ⟨h52 n, le_rfl⟩, rfl⟩⟩)⟩
  have hbefore : ∀ a ∈ Ico a₀ T, c a ∉ W' := fun a ha hW =>
    (hTmin ⟨⟨ha.1, ha.2.le.trans hTI.2⟩, hW⟩).not_gt ha.2
  have hheight : ∀ a ∈ Ico a₀ T, P.height (c a) = 0 := fun a ha =>
    (hcrim a).resolve_right fun hi => hbefore a ha (.inr hi)
  have ha₀T : a₀ < T := hTI.1.lt_of_ne fun he => by
    rcases (show c a₀ ∈ W' from he ▸ hTW) with hW | hW
    · obtain ⟨k, hk, hmem⟩ := mem_iUnion₂.1 hW
      exact hout k hk hmem
    · obtain ⟨k, hk, hmem⟩ := hbottom _ huD hu0 hW
      exact hout k hk hmem
  have hclos : T ∈ closure (Ico a₀ T) := by
    rw [closure_Ico ha₀T.ne]
    exact right_mem_Icc.2 ha₀T.le
  have hT0 : P.height (c T) = 0 :=
    (isClosed_eq (P.continuous_height.comp hc) continuous_const).closure_subset_iff.2 hheight hclos
  obtain ⟨k, hk, hTk⟩ : ∃ k ∈ S.slopes b, c T ∈ S.innerStrip b k := by
    rcases hTW with hW | hW
    · exact (mem_iUnion₂.1 hW).elim fun k ⟨hk, hmem⟩ => ⟨k, hk, hmem⟩
    · exact hbottom _ (hcD T) hT0 hW
  obtain ⟨⟨t, x⟩, ⟨hst, ht⟩, hpt⟩ := hTk
  obtain rfl : x = 0 := (S.height_point_nonneg hk hst).2.1 (hpt.symm ▸ hT0)
  have ht52 : t = 5 / 2 := ht.eq_or_lt.resolve_right fun hlt => by
    have hev := h.eventually_eq_point hk hst (show t < 3 by linarith) (show (0 : ℝ) < 1 by norm_num)
      ((isOpen_lt continuous_fst continuous_const).mem_nhds
        (show (t, (0 : ℝ)) ∈ {v : ℝ × ℝ | v.1 < 5 / 2} from hlt))
    rw [hpt] at hev
    obtain ⟨a, ha, ha'⟩ := ((mem_closure_iff_frequently.1 hclos).and_eventually
      (hc.continuousAt.eventually hev)).exists
    obtain ⟨v, hv, hveq⟩ := ha' (hDs (hcD a))
    exact hbefore a ha (.inl (mem_iUnion₂.2
      ⟨k, hk, v, ⟨hv.1, (show v.1 < 5 / 2 from hv.2).le⟩, hveq.symm⟩))
  subst ht52
  refine ⟨k, hk, c '' Icc a₀ T, isPreconnected_Icc.image _ hc.continuousOn,
    mem_image_of_mem _ (left_mem_Icc.2 ha₀T.le), ⟨T, right_mem_Icc.2 ha₀T.le, hpt.symm⟩,
    image_subset_iff.2 fun a _ => hcD a, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    rcases ha.2.eq_or_lt with rfl | hlt
    exacts [hT0, hheight a ⟨ha.1, hlt⟩]
  · rintro _ ⟨a, ha, rfl⟩ hne k' hk' hmem
    exact hbefore a ⟨ha.1, ha.2.lt_of_ne fun he => hne (he ▸ hpt.symm)⟩
      (.inl (mem_iUnion₂.2 ⟨k', hk', hmem⟩))

variable (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
    (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
  (hret : S.NoReturn)
  (hs : ∀ p ∈ slideBox (S.len b), p.1.re ≤ 1 → p.2 ∈ S.levels b →
    0 < s p.2 * deriv (fun x => (φ (S.chart b (p.1, x))).im) p.2)
include hplanar hret hs

/-- In a bridging square without sutures the edge outside the inner strips that is above the gap
of the first turn has the sign of `s hi`. -/
theorem sign_pos_of_bridge (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b)
    (hn : n ∈ S.slopes b) (hscreen : S.screenArc F₂ φ' b n ∩ P.edge ⊆ S.boxes)
    (hbelow : ∀ m ∈ S.slopes b, ∀ l ∈ S.levels b,
      ((S.levelArc F₂ φ' b m l ∩ P.edge) \ S.boxes).Nonempty →
      ((connectedComponentIn (discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l)
        (S.point b m (5 / 2, 0)) ∩ P.sutures) \ S.boxes).Nonempty)
    (hbridge : ∀ m ∈ S.slopes b, S.screenArc F₂ φ' b m ∩ P.edge ⊆ S.boxes →
      S.farSide F₂ φ' b m ∩ P.sutures ⊆ S.boxes)
    (hfoot : (∀ l ∈ S.levels b, hi ≤ l) →
      ∀ k ∈ S.slopes b, 0 < s hi * P.sign (S.point b k (5 / 2, 0)))
    (hu0 : P.height u = 0) (hufar : u ∈ S.farSide F₂ φ' b n)
    (hout : ∀ k ∈ S.slopes b, u ∉ S.innerStrip b k)
    (hupper : ∀ k ∈ S.slopes b, ∀ l ∈ S.levels b, l < hi →
      u ∈ connectedComponentIn (discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b k l)
        (S.point b m (5 / 2, x₀))) :
    0 < s hi * P.sign u := by
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b n (5 / 2, S.top b))
  set K := S.screenArc F₂ φ' b n
  have hD : D ∈ F₂.discs := h.disc_mem_discs hn
  have huD : u ∈ D := h.farSide_subset hn hufar
  obtain ⟨k, hk, E, hE, huE, hkE, hED, hE0, hEout⟩ := h.exists_edge_path hn huD hu0 hout
  have hdisc : connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b k (5 / 2, S.top b)) =
      D := (F₂.eq_of_mem_discs (h.disc_mem_discs hk)
        (h.point_mem_disc hk (S.mem_slidStrip ⟨le_rfl, zero_le_one⟩))).symm.trans
    (F₂.eq_of_mem_discs hD (hED hkE))
  -- ends in the boxes are in the inner strips before the feet, so the path misses them
  have hin : ∀ y ∈ E, y ∈ S.boxes → φ' y = 1 ∨ P.sign y = 0 → False := fun y hy hyb hys => by
    obtain ⟨k', hk', t, ht2, hst, rfl⟩ :=
      h.exists_lt_two_of_mem_boxes hn (hED hy) (hE0 y hy) hyb hys
    by_cases he : S.point b k' (t, 0) = S.point b k (5 / 2, 0)
    · have he' := congrArg Prod.fst
        (eq_of_point_eq hk' hst hk (S.mem_slidStrip ⟨le_rfl, zero_le_one⟩) he).2.2
      norm_num at he'
      linarith
    · exact hEout _ hy he k' hk' ⟨_, ⟨hst, show t ≤ 5 / 2 by linarith⟩, rfl⟩
  have hEK : E ⊆ discSet P F₂.core F₂.disc \ K := fun y hy =>
    ⟨F₂.subset_discSet hD (hED hy), fun hK => hin y hy (hscreen ⟨hK, hE0 y hy⟩)
      (.inl (connectedComponentIn_subset _ _ hK).2)⟩
  have hEfar : E ⊆ S.farSide F₂ φ' b n := by
    rw [show S.farSide F₂ φ' b n = _ from connectedComponentIn_eq hufar]
    exact hE.subset_connectedComponentIn huE hEK
  have hne : ∀ y ∈ E, P.sign y ≠ 0 := fun y hy hy0 =>
    hin y hy (hbridge n hn hscreen ⟨hEfar hy, hE0 y hy, hy0⟩) (.inr hy0)
  by_cases hbot : ∀ l ∈ S.levels b, hi ≤ l
  · by_contra hle
    obtain ⟨y, hy, hy0⟩ := hE.intermediate_value huE hkE
      (f := fun y => s hi * P.sign y) (P.continuous_sign.continuousOn.const_smul (s hi))
      ⟨not_lt.1 hle, (hfoot hbot k hk).le⟩
    exact hne y hy ((mul_eq_zero.1 hy0).resolve_left fun h0 => by
      have := hfoot hbot k hk
      simp [h0] at this)
  exfalso
  obtain ⟨l, hl, hlhi⟩ := not_forall₂.1 hbot
  rw [not_le] at hlhi
  have hlx : l < x₀ := not_le.1 fun hle => ht.gap l hl ⟨hle, hlhi⟩
  have hltop : l < S.top b := hlhi.trans_le (S.level_mem_Ioc ht.mem).2
  set A := S.levelArc F₂ φ' b k l
  obtain ⟨H, hH, hzero, -, hsign⟩ := h.exists_levelFun hplanar hret hs hk hl
  rw [hdisc] at hH hzero hsign
  have hkA := h.point_mem_levelArc (hplanar b) hk hl
  have hA : ∀ y ∈ D, H y = 0 → y ∈ A := fun y hy => (hzero y hy).1
  have hls : s l ≠ 0 := fun h0 => by
    have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have := (hsign k hk 0 hI (hED hkE)).1 hkA (S.level_mem_Ioc hl).1.ne
    simp [h0] at this
  -- no connected part of the disc off the arc joins a foot and a point above the level
  have hsep : ∀ C : Set N, IsPreconnected C → C ⊆ D \ A → ∀ y ∈ C, 0 < s l * H y →
      S.point b k (5 / 2, 0) ∉ C := fun C hC hCD y hy hpos hkC => by
    have := (hsign k hk 0 ⟨le_rfl, zero_le_one⟩ (hED hkE)).1 hkA (S.level_mem_Ioc hl).1.ne
    obtain ⟨z, hz, hz0⟩ := hC.intermediate_value hkC hy (f := fun y => s l * H y)
      ((continuousOn_const.mul hH).mono fun z hz => (hCD hz).1)
      ⟨show s l * H _ ≤ 0 by nlinarith [(S.level_mem_Ioc hl).1], hpos.le⟩
    exact (hCD hz).2 (hA z (hCD hz).1 ((mul_eq_zero.1 hz0).resolve_left hls))
  have habove : ∀ k' ∈ S.slopes b, ∀ x ∈ Icc (0 : ℝ) 1, l < x → S.point b k' (5 / 2, x) ∈ D →
      0 < s l * H (S.point b k' (5 / 2, x)) := fun k' hk' x hx hlx hmem => by
    obtain ⟨h₁, h₂⟩ := hsign k' hk' x hx hmem
    by_cases hA' : S.point b k' (5 / 2, l) ∈ A
    · nlinarith [h₁ hA' hlx.ne', sub_pos.2 hlx]
    · exact h₂ hA'
  -- the ends of the arc are in the inner strips
  have hends : A ∩ P.edge ⊆ S.boxes := by
    intro e he
    by_contra heb
    obtain ⟨v, ⟨hvY, hvs⟩, hvb⟩ := hbelow k hk l hl ⟨e, he, heb⟩
    set Y := connectedComponentIn (discSet P F₂.core F₂.disc \ A) (S.point b k (5 / 2, 0))
    have hYD : Y ⊆ D := (connectedComponentIn_mono _ sdiff_subset).trans
      (F₂.eq_of_mem_discs hD (hED hkE)).le
    have hYA : Y ⊆ D \ A := fun y hy => ⟨hYD hy, (connectedComponentIn_subset _ _ hy).2⟩
    have hkY : S.point b k (5 / 2, 0) ∈ Y :=
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨v, hvY⟩)
    refine hvb (hbridge n hn hscreen ⟨?_, hvs⟩)
    rw [show S.farSide F₂ φ' b n = _ from connectedComponentIn_eq (hEfar hkE)]
    refine (show Y ⊆ _ from
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hkY fun y hy => ?_) hvY
    refine ⟨(connectedComponentIn_subset _ _ hy).1, fun hyK => ?_⟩
    -- the arc of the screen is above
    have htI : S.top b ∈ Icc (0 : ℝ) 1 := ⟨(S.top_mem_Ioo b).1.le, by
      linarith [(S.top_mem_Ioo b).2]⟩
    obtain ⟨hstn, htopn⟩ := S.top_mem_slidStrip hn
    have hnK : S.point b n (5 / 2, S.top b) ∈ K := h.topArc_mem_screenArc hn hstn htopn
    have hKA : Disjoint K A := disjoint_left.2 fun z hzK hzA => hltop.ne'
      (h.eq_of_point_mem_levelArc hplanar hret hk hl hn htI (by
        rw [show S.levelArc F₂ φ' b k l = _ from connectedComponentIn_eq hzA,
          ← connectedComponentIn_eq hzK]
        exact hnK)).2
    have hKD : K ⊆ D := h.screenArc_subset hn
    refine hsep (K ∪ Y) (IsPreconnected.union y hyK hy isPreconnected_connectedComponentIn
      isPreconnected_connectedComponentIn) (union_subset (fun z hz => ⟨hKD hz,
        hKA.notMem_of_mem_left hz⟩) hYA) _ (.inl hnK) ?_ (.inr hkY)
    exact habove n hn _ htI hltop (hKD hnK)
  have hEA : E ⊆ D \ A := fun y hy => ⟨hED hy, fun hyA => hin y hy (hends ⟨hyA, hE0 y hy⟩)
    (.inl (connectedComponentIn_subset _ _ hyA).2)⟩
  -- the point is above the arc, the foot below
  set Z := connectedComponentIn (discSet P F₂.core F₂.disc \ A) (S.point b m (5 / 2, x₀))
  have huZ : u ∈ Z := hupper k hk l hl hlhi
  have hxZ : S.point b m (5 / 2, x₀) ∈ Z :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨u, huZ⟩)
  have hxD : connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, x₀)) = D :=
    F₂.eq_of_mem_discs hD huD ▸ connectedComponentIn_eq (connectedComponentIn_mono _ sdiff_subset
      huZ)
  have hZD : Z ⊆ D := (connectedComponentIn_mono _ sdiff_subset).trans hxD.le
  refine hsep (Z ∪ E) (IsPreconnected.union u huZ huE isPreconnected_connectedComponentIn hE)
    (union_subset (fun y hy => ⟨hZD hy, (connectedComponentIn_subset _ _ hy).2⟩) hEA) _
    (.inl hxZ) ?_ (.inr hkE)
  exact habove m hm x₀ ht.mem_Icc hlx (hZD hxZ)

end IsSlid

end Canon.Sutured.Frame.Slides

end
