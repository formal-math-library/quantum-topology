/-
The difference of two links that exchange two consecutive ends at a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.Exchange.Model
import Canon.Lemmas.Skein.RogerYang.Poisson.Join.Relation
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Param
import Canon.Lemmas.Skein.RogerYang.Span.Straighten

/-!
# Exchanging two consecutive ends

Two bands over arcs that leave a puncture `v` in opposite directions, with the higher end first
on one side and then on the other, satisfy `v L = s L_l + s⁻¹ L_r` and `v L' = s L_r + s⁻¹ L_l`,
with the same two resolutions: the half turn about the puncture exchanges left and right.  So
`v (L - L') = (s - s⁻¹) (L_l - L_r)`.

## Main statement

* `Skein.RogerYang.Poisson.exists_exchange`.
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang.Merge Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] {V : Set Sbar} {v : Sbar}
  {χ : OpenPartialHomeomorph Sbar ℂ} {ζ : ℂ} {k : Fin 2 → ℝ → Sbar} {δ η c e : ℝ}
  {G : Fin 2 → ℝ × ℝ → ℝ} {h : ℝ → ℝ} {lo hi : ℝ}

/-- Seen from the other germ, the joined curve is the one on the other side, run backwards. -/
theorem joinCurve_swap (hc : 0 < c) (t : ℝ) :
    joinCurve χ (-ζ) c e ![k 1, k 0] (1 - t) = joinCurve χ ζ c (-e) k t := by
  set u := 2 * t - 1 with hu
  have hu' : 2 * (1 - t) - 1 = -u := by rw [hu]; ring
  unfold joinCurve
  rw [hu', ← hu, neg_neg]
  rcases le_or_gt u (-(2 * c)) with h1 | h1
  · rw [if_neg (by linarith), if_neg (by linarith), if_pos h1]
    rfl
  rcases lt_or_ge u (2 * c) with h2 | h2
  · rw [if_neg (by linarith), if_pos (by linarith), if_neg (by linarith), if_pos h2]
    congr 1
    rw [joinZ_re_im, joinZ_re_im, neg_div, hill_neg]
    push_cast
    ring
  · rw [if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]
    rfl

/-- The germs seen from the other one. -/
theorem IsGermPair.swap (hg : IsGermPair χ ζ k δ) : IsGermPair χ (-ζ) ![k 1, k 0] δ := by
  refine ⟨neg_ne_zero.2 hg.ne_zero, hg.pos, hg.le_half,
    fun z hz => hg.ball z (by simpa using hz), fun j t ht => ?_⟩
  fin_cases j
  · simpa [germDir] using hg.apply_eq 1 t ht
  · simpa [germDir] using hg.apply_eq 0 t ht

/-- The avoided disc seen from the other germ. -/
theorem IsFar.swap (hf : IsFar χ ζ k δ η G lo hi) :
    IsFar χ (-ζ) ![k 1, k 0] δ η ![G 1, G 0] lo hi := by
  refine ⟨hf.pos, hf.le, fun j t ht z hz e => ?_⟩
  rw [norm_neg] at hz
  fin_cases j
  · exact hf.avoid 1 t ht z hz e
  · exact hf.avoid 0 t ht z hz e

omit [TopologicalSpace Sbar] in
/-- The heights seen from the other germ. -/
theorem IsHeights.swap (hG : IsHeights k G) : IsHeights ![k 1, k 0] ![G 1, G 0] := by
  have hval : ∀ j, (![k 1, k 0] : Fin 2 → ℝ → Sbar) j = k (1 - j) ∧
      (![G 1, G 0] : Fin 2 → ℝ × ℝ → ℝ) j = G (1 - j) := fun j => by
    fin_cases j <;> exact ⟨rfl, rfl⟩
  refine ⟨fun j => (hval j).2 ▸ hG.contDiffOn _,
    fun j => (hval j).2 ▸ hG.deriv_pos _, fun j j' t ht t' ht' e hne => ?_⟩
  rw [(hval j).2, (hval j').2]
  rw [(hval j).1, (hval j').1] at e
  exact hG.separated _ _ t ht t' ht' e fun hh =>
    hne (Prod.ext (sub_right_injective (Prod.ext_iff.1 hh).1) (Prod.ext_iff.1 hh).2)

omit [TopologicalSpace Sbar] in
/-- Curves read backwards keep their heights. -/
theorem IsHeights.comp_flip {m : ℕ} {K : Fin m → ℝ → Sbar} {H : Fin m → ℝ × ℝ → ℝ}
    (hH : IsHeights K H) :
    IsHeights (fun j t => K j (1 - t)) fun j => H j ∘ endFlip true := by
  have hsm : ∀ j, ContDiffOn ℝ ∞ (H j ∘ endFlip true) bandRect := fun j =>
    (hH.contDiffOn j).comp (contDiff_endFlip true).contDiffOn (mapsTo_endFlip true)
  refine ⟨hsm, fun j q hq => ?_, fun j j' t ht t' ht' e hne => ?_⟩
  · obtain ⟨t, s⟩ := q
    have hq' := mapsTo_endFlip true hq
    have hd : HasDerivWithinAt (fun s => H j (1 - t, s))
        (fderivWithin ℝ (H j) bandRect (1 - t, s) (0, 1)) (Icc (-1) 1) s :=
      hasDerivWithinAt_slice (hH.contDiffOn j) hq'.1 hq'.2
    rw [(uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) s hq.2).eq_deriv _
      (hasDerivWithinAt_slice (hsm j) hq.1 hq.2) hd]
    exact hH.deriv_pos j _ hq'
  · have hi : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 - x ∈ Icc (0 : ℝ) 1 := fun hx =>
      ⟨sub_nonneg.2 hx.2, sub_le_self _ hx.1⟩
    exact hH.separated j j' _ (hi ht) _ (hi ht') e fun hh => hne
      (Prod.ext (Prod.ext_iff.1 hh).1 (sub_right_injective (Prod.ext_iff.1 hh).2))

omit [TopologicalSpace Sbar] in
/-- The two bands seen from the other germ sweep out the same set. -/
theorem bandSystemSet_swap (k : Fin 2 → ℝ → Sbar) (G : Fin 2 → ℝ × ℝ → ℝ) :
    bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun j => heightBand ((![k 1, k 0] : Fin 2 → ℝ → Sbar) j)
          ((![G 1, G 0] : Fin 2 → ℝ × ℝ → ℝ) j)) =
      bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun j => heightBand (k j) (G j)) := by
  simp only [bandSystemSet, arcBandSet]
  congr 1
  ext x
  simp [Fin.exists_fin_two, or_comm]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **The resolutions of the model and of the exchanged model agree.**  They lie over one curve
and have one order at all its double points. -/
theorem mk_eq_of_swap (hχ : IsEndChart V χ v) (hk : IsArcSystem V k)
    {G G' : Fin 2 → ℝ × ℝ → ℝ} {M M' : Fin 2 → ℝ × ℝ → ℝ}
    (hM : IsExchangeModel χ ζ k G G' δ η h lo hi M M') (hc : 0 < c) (hcη : 3 * c ≤ η)
    (he : |e| = 1) {L L' : Link V}
    (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => heightBand (joinCurve χ ζ c e k) (joinHeight c h M)))
    (hL' : L'.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => heightBand (joinCurve χ (-ζ) c (-e) ![k 1, k 0])
        (joinHeight c h ![M' 1, M' 0]))) :
    LinkClass.mk L = LinkClass.mk L' := by
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  have hg := hM.germs
  have hK : (fun t => joinCurve χ (-ζ) c (-e) ![k 1, k 0] (1 - t)) = joinCurve χ ζ c e k :=
    funext fun t => by rw [joinCurve_swap hc, neg_neg]
  set H := joinHeight c h M with hH
  set H' := joinHeight c h ![M' 1, M' 0] ∘ endFlip true with hH'
  have h1 : IsHeights (fun _ : Fin 1 => joinCurve χ ζ c e k) fun _ => H :=
    isHeights_joinHeight hg hM.far hc hcη he hM.levelled hM.heights
  have h2 : IsHeights (fun _ : Fin 1 => joinCurve χ ζ c e k) fun _ => H' := by
    have := (isHeights_joinHeight hg.swap hM.far'.swap hc hcη he' hM.levelled'
      hM.heights'.swap).comp_flip
    rwa [hK] at this
  refine IsHeights.mk_eq_of_order (isArcSystem_joinCurve hχ hk hg hM.far hc hcη he) h1 h2
    (fun j j' t ht t' ht' heq hne hlt => ?_) hL ?_
  · have hne' : t ≠ t' := fun h => hne (Prod.ext (Subsingleton.elim _ _) h)
    have hflip : ∀ x s : ℝ, H' (x, s) = joinHeight c h ![M' 1, M' 0] (1 - x, s) := fun x s => rfl
    -- the value on the branches outside the small disc
    have hout : ∀ x : ℝ, η < |2 * x - 1| →
        joinCurve χ ζ c e k x = k (joinIndex x) |2 * x - 1| ∧ ∀ s,
          H (x, s) = M (joinIndex x) (|2 * x - 1|, s) ∧
          H' (x, s) = M' (joinIndex x) (|2 * x - 1|, s) := by
      intro x hx
      have hx' : 2 * c ≤ |2 * (1 - x) - 1| := by
        rw [show 2 * (1 - x) - 1 = -(2 * x - 1) by ring, abs_neg]
        linarith
      obtain ⟨e1, e2⟩ := join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := h) (G := M) hc
        (t := x) (by linarith)
      refine ⟨e1, fun s => ⟨e2 s, ?_⟩⟩
      rw [hflip, (join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := h)
        (G := ![M' 1, M' 0]) hc hx').2 s, show 2 * (1 - x) - 1 = -(2 * x - 1) by ring, abs_neg]
      rcases lt_or_gt_of_ne (show 2 * x - 1 ≠ 0 by
        intro h0; rw [h0, abs_zero] at hx; linarith [hM.far.pos]) with h0 | h0
      · simp [joinIndex, h0, show ¬(2 * (1 - x) - 1 < 0) by linarith]
      · simp [joinIndex, show 2 * (1 - x) - 1 < 0 by linarith,
          show ¬(2 * x - 1 < 0) by linarith]
    -- the values in the small disc are between the levels
    have hin : ∀ x : ℝ, |2 * x - 1| ≤ η → ∀ s ∈ Icc (-1 : ℝ) 1,
        H (x, s) ∈ Icc lo hi ∧ H' (x, s) ∈ Icc lo hi := by
      intro x hx s hs
      refine ⟨(joinHeight_inner hc hM.levelled (hx.trans hM.far.le) hs).2, ?_⟩
      rw [hflip]
      refine (joinHeight_inner hc hM.levelled' ?_ hs).2
      rw [show 2 * (1 - x) - 1 = -(2 * x - 1) by ring, abs_neg]
      exact hx.trans hM.far.le
    -- a branch outside the small disc over a point inside has the same height in both
    have hagree : ∀ x x' : ℝ, |2 * x - 1| ≤ η → η < |2 * x' - 1| → x' ∈ Icc (0 : ℝ) 1 →
        joinCurve χ ζ c e k x = joinCurve χ ζ c e k x' → ∀ s, H' (x', s) = H (x', s) := by
      intro x x' hx hx' hx1 hxe s
      obtain ⟨hz, e1⟩ := joinCurve_inner hg hM.far hc hcη he (hx.trans hM.far.le)
      obtain ⟨e2, e3⟩ := hout x' hx'
      rw [(e3 s).1, (e3 s).2]
      by_cases hd : |2 * x' - 1| ≤ δ
      · obtain ⟨hz', e4⟩ := joinCurve_inner hg hM.far hc hcη he hd
        rw [e1, e4] at hxe
        have := χ.symm.injOn hz hz' hxe
        simp only [joinZ, mul_eq_mul_left_iff, hg.ne_zero, or_false, Complex.mk.injEq] at this
        rw [← this.1] at hx'
        linarith
      refine hM.agree _ _ ⟨(not_le.1 hd).le, (abs_two_mul_sub_one_mem hx1).2⟩
        (joinZ ζ c e (2 * x - 1)) ((norm_joinZ_le he hc.le _).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) ?_ s
      rw [← e2, ← hxe, e1]
    change H' (t, 1) < H' (t', -1)
    change H (t, 1) < H (t', -1) at hlt
    rcases join_double_point hg hM.far hc hcη he ht ht' hne' heq with
      ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · obtain ⟨e1, e2⟩ := hout t g1
      obtain ⟨e3, e4⟩ := hout t' g2
      rw [(e2 1).2, (e4 (-1)).2]
      rw [(e2 1).1, (e4 (-1)).1] at hlt
      exact hM.same _ _ _ (abs_two_mul_sub_one_mem ht) _ (abs_two_mul_sub_one_mem ht')
        (e1.symm.trans (heq.trans e3)) g3 (fun h0 => by
          rw [h0.1] at g1; linarith [hM.far.pos]) hlt
    · obtain ⟨-, e4⟩ := hout t' g2
      have hp := (hin t g1 1 (by norm_num))
      rw [hagree t t' g1 g2 ht' heq (-1)]
      have hle := hM.heights.le_of_mem (joinIndex t') (abs_two_mul_sub_one_mem ht')
        (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      rw [(e4 (-1)).1] at hlt ⊢
      rcases g3 with g3 | g3
      · linarith [hp.1.1, hle.1]
      · linarith [hp.2.2]
    · obtain ⟨-, e2⟩ := hout t g2
      have hm := (hin t' g1 (-1) (by norm_num))
      rw [hagree t' t g1 g2 ht heq.symm 1]
      have hle := hM.heights.le_of_mem (joinIndex t) (abs_two_mul_sub_one_mem ht)
        (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      rw [(e2 1).1] at hlt ⊢
      rcases g3 with g3 | g3
      · linarith [hm.2.1]
      · linarith [hm.1.2, hle.1]
  · rw [hL', ← bandSystemSet_comp_endFlip _ _ fun _ : Fin 1 => true]
    congr 1
    funext _ q
    simp only [Function.comp_apply, heightBand]
    refine Prod.ext ?_ rfl
    exact congrFun hK q.1

/-- **The exchange identity.**  For two choices of heights over two arcs that leave the puncture
`v` in the directions `-ζ` and `ζ` and that differ in the exchange of these consecutive ends,
both puncture relations have the same two resolutions, bands over the curves joined on the sides
`1` and `-1` in as small a disc as wished. -/
theorem exists_exchange (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ)
    (u : V → Rˣ) (hχ : IsEndChart V χ v) (hv : v ∈ V) (hpos : IsPositiveChart o χ)
    (hk : IsArcSystem V k) (hg : IsGermPair χ ζ k δ) {G G' : Fin 2 → ℝ × ℝ → ℝ}
    (hG : IsHeights k G) (hG' : IsHeights k G') (hex : IsExchange v k G G') {rad : ℝ}
    (hrad : 0 < rad) {L L' : Link V}
    (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G j)))
    (hL' : L'.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G' j))) :
    ∃ (δ' c : ℝ) (Hl Hr : ℝ × ℝ → ℝ) (Ll Lr : Link V),
      δ' ≤ δ ∧ 4 * δ' * ‖ζ‖ < rad ∧ IsGermPair χ ζ k δ' ∧ 0 < c ∧ 3 * c ≤ δ' ∧
      IsArcSystem V (fun _ : Fin 1 => joinCurve χ ζ c 1 k) ∧
      IsArcSystem V (fun _ : Fin 1 => joinCurve χ ζ c (-1) k) ∧
      IsHeights (fun _ : Fin 1 => joinCurve χ ζ c 1 k) (fun _ => Hl) ∧
      IsHeights (fun _ : Fin 1 => joinCurve χ ζ c (-1) k) (fun _ => Hr) ∧
      Ll.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun _ : Fin 1 => heightBand (joinCurve χ ζ c 1 k) Hl) ∧
      Lr.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun _ : Fin 1 => heightBand (joinCurve χ ζ c (-1) k) Hr) ∧
      (u ⟨v, hv⟩ : R) • SkeinModule.mk o R s u L =
        (s : R) • SkeinModule.mk o R s u Ll + ((s⁻¹ : Rˣ) : R) • SkeinModule.mk o R s u Lr ∧
      (u ⟨v, hv⟩ : R) • SkeinModule.mk o R s u L' =
        (s : R) • SkeinModule.mk o R s u Lr + ((s⁻¹ : Rˣ) : R) • SkeinModule.mk o R s u Ll ∧
      (u ⟨v, hv⟩ : R) • (SkeinModule.mk o R s u L - SkeinModule.mk o R s u L') =
        ((s : R) - ((s⁻¹ : Rˣ) : R)) •
          (SkeinModule.mk o R s u Ll - SkeinModule.mk o R s u Lr) := by
  obtain ⟨δ', η, h, lo, hi, M, M', hδ, hsmall, hM⟩ :=
    exists_isExchangeModel hχ hv hk hg hG hG' hex hrad
  have hne : |(-1 : ℝ)| = 1 := by norm_num
  set c := η / 3 with hc
  have hc0 : 0 < c := div_pos hM.far.pos (by norm_num)
  have hcη : 3 * c ≤ η := by rw [hc]; linarith
  have hk' : IsArcSystem V ![k 1, k 0] := by
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> fin_cases j
    exacts [hk.contMDiffOn 1, hk.contMDiffOn 0, hk.injective_deriv 1, hk.injective_deriv 0,
      hk.mem_iff 1, hk.mem_iff 0]
  have hl := isHeights_joinHeight hM.germs hM.far hc0 hcη (e := (1 : ℝ)) abs_one hM.levelled
    hM.heights
  have hr := isHeights_joinHeight hM.germs hM.far hc0 hcη hne hM.levelled hM.heights
  have hl' := isHeights_joinHeight hM.germs.swap hM.far'.swap hc0 hcη (e := (1 : ℝ)) abs_one
    hM.levelled' hM.heights'.swap
  have hr' := isHeights_joinHeight hM.germs.swap hM.far'.swap hc0 hcη hne hM.levelled'
    hM.heights'.swap
  have hal := isArcSystem_joinCurve hχ hk hM.germs hM.far hc0 hcη (e := (1 : ℝ)) abs_one
  have har := isArcSystem_joinCurve hχ hk hM.germs hM.far hc0 hcη hne
  have hal' := isArcSystem_joinCurve hχ hk' hM.germs.swap hM.far'.swap hc0 hcη (e := (1 : ℝ))
    abs_one
  have har' := isArcSystem_joinCurve hχ hk' hM.germs.swap hM.far'.swap hc0 hcη hne
  have hLM : LinkClass.mk L = LinkClass.mk (linkOf (hM.heights.isLinkParam hk)) :=
    IsHeights.mk_eq_of_order hk hG hM.heights hM.order hL rfl
  have hLM' : LinkClass.mk L' = LinkClass.mk (linkOf (hM.heights'.isLinkParam hk)) :=
    IsHeights.mk_eq_of_order hk hG' hM.heights' hM.order' hL' rfl
  have h1 := smul_mk_eq_join o R s u hχ hv hpos hM.germs hM.far hc0 hcη hM.levelled hM.heights
    (L := linkOf (hM.heights.isLinkParam hk)) (Ll := linkOf (hl.isLinkParam hal))
    (Lr := linkOf (hr.isLinkParam har)) rfl rfl rfl
  have h2 := smul_mk_eq_join o R s u hχ hv hpos hM.germs.swap hM.far'.swap hc0 hcη hM.levelled'
    hM.heights'.swap (L := linkOf (hM.heights'.isLinkParam hk))
    (Ll := linkOf (hl'.isLinkParam hal')) (Lr := linkOf (hr'.isLinkParam har'))
    (bandSystemSet_swap k M').symm rfl rfl
  have hswl : LinkClass.mk (linkOf (hr.isLinkParam har)) =
      LinkClass.mk (linkOf (hl'.isLinkParam hal')) :=
    mk_eq_of_swap hχ hk hM hc0 hcη hne rfl (by rw [neg_neg]; rfl)
  have hswr : LinkClass.mk (linkOf (hl.isLinkParam hal)) =
      LinkClass.mk (linkOf (hr'.isLinkParam har')) :=
    mk_eq_of_swap hχ hk hM hc0 hcη abs_one rfl rfl
  simp only [SkeinModule.mk] at h1 h2
  rw [← hLM] at h1
  rw [← hLM', ← hswl, ← hswr] at h2
  refine ⟨δ', c, _, _, linkOf (hl.isLinkParam hal), linkOf (hr.isLinkParam har), hδ, hsmall,
    hM.germs, hc0, hcη.trans hM.far.le, hal, har, hl, hr, rfl, rfl, h1, h2, ?_⟩
  have key : ∀ a b : SkeinModule o R s u,
      (s : R) • a + ((s⁻¹ : Rˣ) : R) • b - ((s : R) • b + ((s⁻¹ : Rˣ) : R) • a) =
        ((s : R) - ((s⁻¹ : Rˣ) : R)) • (a - b) := fun a b => by module
  rw [smul_sub]
  exact (congrArg₂ (· - ·) h1 h2).trans (key _ _)

end Skein.RogerYang.Poisson
