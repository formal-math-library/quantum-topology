import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.PocketColumn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Squares.BottomLoop
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Squares.RegionLoop

/-!
# One line in each piece of a negative column

The lines of a gap of a slide lie on one segment at `t = 5/2` off the sheet. A pocket of one of them
holds one of the two sides of it on the segment and so separates the lines on either side. So two
lines in one piece, if all have pockets, are next to each other. Then the loop through the piece and
along the segment runs beside one region and is null in the piece, so the bottom arc of the square
would be homotopic to an arc on the rim of the mouth.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.openPiece_ne_of_forall_isPocket`
-/

noncomputable section

open Set Metric Filter Function Topology Real
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P}
  {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {g : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {b : S.Index}
  {m m' e x : ℝ}

namespace IsSlid

/-- The segment at `t = 5/2` at a height in a gap is off the sheet and the cores, and meets the
discs in its lines only. -/
private theorem segment_spec (h : S.IsSlid F₂ G g ψ φ) (hm : m ∈ S.slopes b)
    (hm' : m' ∈ S.slopes b) (hx : x ∈ Ioo 0 (S.top b)) (hxl : x ∉ S.levels b)
    (he : e ∈ Icc m m') :
    slidRay (S.shift b) e (5 / 2, x) ∈ slideBox (S.len b) ∧
      S.point b e (5 / 2, x) ∈ P.openCut φ ∧ (∀ k, F₂.core k (S.point b e (5 / 2, x)) < 0) ∧
      (S.point b e (5 / 2, x) ∈ discSet P F₂.core F₂.disc ↔ e ∈ S.slopes b) ∧
      (e ∉ S.slopes b → F₂.disc (S.point b e (5 / 2, x)) ≠ 1) := by
  have hS := S.isSlideChart b
  have hu : -e * (5 / 2) ∈ uIcc (-m * (5 / 2)) (-m' * (5 / 2)) := by
    rw [uIcc_of_ge (by linarith [he.1, he.2])]
    exact ⟨by linarith [he.2], by linarith [he.1]⟩
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo b).2]⟩
  have hp : slidRay (S.shift b) e (5 / 2, x) = (⟨-e * (5 / 2), 5 / 2⟩, x) :=
    slidRay_of_two_le (by norm_num) x
  have hbox : slidRay (S.shift b) e (5 / 2, x) ∈ slideBox (S.len b) :=
    hp ▸ (across_mem_slideBox hm hm' hu hx1).1
  have hcut : S.point b e (5 / 2, x) ∈ P.openCut φ := by
    rw [point_eq_chart]
    exact across_mem_openCut hm hm' hu hx hxl
  obtain ⟨j, -, hle, -, hne, -⟩ := h.box b _ hbox hx.1.le
  have hneg : ∀ k, F₂.core k (S.point b e (5 / 2, x)) < 0 := fun k => by
    rcases eq_or_ne k j with rfl | hk
    · refine not_le.1 fun hk => ?_
      have := (hS.core_small _ (hle.1 hk)).2
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero,
        show (slidRay (S.shift b) e (5 / 2, x)).1.im = 5 / 2 from rfl] at this
      norm_num at this
    · exact hne k hk
  have hiff : S.point b e (5 / 2, x) ∈ discSet P F₂.core F₂.disc ↔ e ∈ S.slopes b := by
    refine ⟨fun hd => ?_, fun he' => h.point_mem he' (S.mem_slidStrip hx1)⟩
    obtain ⟨n, hn, hne'⟩ := h.exists_ray_of_across hm hm' hu hx1 (by rwa [← point_eq_chart])
    obtain rfl : e = n := by linarith
    exact hn
  exact ⟨hbox, hcut, hneg, hiff, fun he' hd => he' (hiff.1
    ⟨⟨(Piece.pos_of_mem_openCut hcut).le, fun k => (hneg k).le⟩, hd⟩)⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

omit [T2Space N] [SigmaCompactSpace N] in
/-- Along the segment the sign of `Im disc` changes at each line. -/
private theorem exists_sign_change (h : S.IsSlid F₂ G g ψ φ) (he : e ∈ S.slopes b)
    (hx : x ∈ Ioo 0 (S.top b)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ e' in 𝓝 e, e' ≠ e →
      0 < c * (e' - e) * (F₂.disc (S.point b e' (5 / 2, x))).im := by
  have hS := S.isSlideChart b
  have hx1 : x < 1 := by linarith [hx.2, (S.top_mem_Ioo b).2]
  have hq := S.mem_slidStrip (b := b) (m := e) (x := x) ⟨hx.1.le, hx1.le⟩
  set p₀ := slidRay (S.shift b) e (5 / 2, x)
  have hp₀ : p₀ = (⟨-e * (5 / 2), 5 / 2⟩, x) := slidRay_of_two_le (by norm_num) x
  have hsrc : p₀ ∈ (S.chart b).source := hS.box_subset (hS.slidRay_mem he hq).1
  have hd := h.point_mem he hq
  have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F₂.disc y).im :=
    Complex.imCLM.contMDiff.comp F₂.contMDiff
  -- near the line the discs are its plane
  have hother : ∀ᶠ p in 𝓝 p₀, ∀ e' ∈ S.slopes b, e' ≠ e → p.1.re ≠ -e' * p.1.im := by
    refine (eventually_all_finset _).2 fun e' _ => ?_
    by_cases hne : e' = e
    · exact .of_forall fun _ h => absurd hne h
    have hc : Continuous fun p : ℂ × ℝ => p.1.re - -e' * p.1.im := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (show p₀.1.re - -e' * p₀.1.im ≠ (0 : ℝ) by
      rw [hp₀]
      show -e * (5 / 2) - -e' * (5 / 2) ≠ 0
      intro h0
      exact hne (by linarith))] with p hp _ heq
    exact hp (sub_eq_zero.2 heq)
  have hneg : ∀ k, F₂.core k (S.chart b p₀) < 0 := fun k => by
    obtain ⟨hbox, hn, -, -⟩ := hS.slidRay_mem he hq
    obtain ⟨j, -, hle, -, hne, -⟩ := h.box b _ hbox hx.1.le
    rcases eq_or_ne k j with rfl | hk
    · refine not_le.1 fun hk => ?_
      have := (hS.core_small _ (hle.1 hk)).2
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, show p₀.1.im = 5 / 2 from rfl] at this
      norm_num at this
    · exact hne k hk
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 <| inter_mem
    (S.slideBox_mem_nhds he hq (by norm_num) hx1) <| inter_mem
    ((S.chart b).open_source.mem_nhds hsrc) <| inter_mem hother <| inter_mem
    ((Complex.continuous_im.comp continuous_fst).continuousAt.eventually_const_lt
      (show (2 : ℝ) < p₀.1.im by rw [hp₀]; norm_num)) <| inter_mem
    (continuous_snd.continuousAt.eventually_const_lt (show (0 : ℝ) < p₀.2 from hx.1))
    ((S.chart b).continuousAt hsrc (F₂.eventually_mem_discSet_iff hd))
  set f : ℂ × ℝ → ℝ := fun p => (F₂.disc (S.chart b p)).im
  set g : ℂ × ℝ → ℝ := fun p => p.1.re + e * p.1.im
  have hzero : ∀ p ∈ ball p₀ ε, f p = 0 ↔ g p = 0 := fun p hp => by
    obtain ⟨hbox, -, hoth, him, hp2, hiff⟩ := hB hp
    obtain ⟨j, -, hle, -, hne, hdisc⟩ := h.box b p hbox hp2.le
    have hsm : smoothTransition (2 - p.1.im) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith [show 2 < p.1.im from him])
    rw [hsm] at hdisc
    constructor
    · intro hf
      have hpd : S.chart b p ∈ discSet P F₂.core F₂.disc := hiff.2
        ⟨((hS.isLevelChart.pos_iff _ (hS.box_subset hbox)).2 hp2).le,
          fun k hk => absurd hk (hneg k).ne, hf⟩
      obtain ⟨-, -, e', he', hre⟩ := hdisc.1 hpd
      rw [mul_zero, add_zero] at hre
      obtain rfl : e' = e := by_contra fun hne => hoth e' he' hne hre
      simp [g, hre]
    · intro hg
      have hn : 1 ≤ ‖S.shape b (p.1 - S.shift b p.2)‖ := le_of_not_ge fun hn => by
        have := (hS.core_small _ hn).2
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        linarith [le_abs_self p.1.im, show 2 < p.1.im from him]
      have := (hdisc.2 ⟨hn, by linarith [show 2 < p.1.im from him], e, he,
        by simp only [g] at hg; linarith⟩).2
      simp [f, show F₂.disc (S.chart b p) = 1 from this]
  have hcont : ContinuousOn f (ball p₀ ε) :=
    hd'.continuous.comp_continuousOn ((S.chart b).continuousOn.mono fun p hp => (hB hp).2.1)
  have hgc : Continuous g := by fun_prop
  -- on each side of the plane one sign
  have hside : ∀ s : ℝ, s ≠ 0 → ∀ p ∈ ball p₀ ε, 0 < s * g p → ∀ r ∈ ball p₀ ε, 0 < s * g r →
      0 < f p → 0 < f r := by
    intro s hs p hp hgp r hr hgr hfp
    by_contra! hfr
    have hconv : Convex ℝ (ball p₀ ε ∩ {v | 0 < s * g v}) := (convex_ball p₀ ε).inter <|
      (convex_Ioi (0 : ℝ)).linear_preimage (s • ((Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ)) +
        e • (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ))))
    obtain ⟨v, hv, hv0⟩ := hconv.isPreconnected.intermediate_value ⟨hr, hgr⟩ ⟨hp, hgp⟩
      (hcont.mono inter_subset_left) ⟨hfr, hfp.le⟩
    have hv' := hv.2
    simp only [mem_ofPred_eq, (hzero v hv.1).1 hv0, mul_zero, lt_irrefl] at hv'
  have hnb : S.chart b '' ball p₀ ε ∈ 𝓝 (S.chart b p₀) := by
    rw [← (S.chart b).map_nhds_eq hsrc]
    exact image_mem_map (ball_mem_nhds _ hε)
  have hsurj := surjective_mfderiv_of_ne_zero (F₂.regular _ hd)
  have hocc : ∀ C : Set ℝ, Convex ℝ C → (0 : ℝ) ∈ closure C → ∃ p ∈ ball p₀ ε, f p ∈ C := by
    intro C hC hC0
    obtain ⟨_, ⟨p, hp, rfl⟩, hpC⟩ := mem_closure_iff_nhds.1
      (mem_closure_preimage_of_surjective hd' hsurj hC
        (by rwa [show (F₂.disc (S.point b e (5 / 2, x))).im = 0 by
          rw [show F₂.disc (S.point b e (5 / 2, x)) = 1 from hd.2, Complex.one_im]])) _ hnb
    exact ⟨p, hp, hpC⟩
  obtain ⟨p, hp, hfp : 0 < f p⟩ := hocc (Ioi 0) (convex_Ioi _) (by simp)
  obtain ⟨r, hr, hfr : f r < 0⟩ := hocc (Iio 0) (convex_Iio _) (by simp)
  have hgp : g p ≠ 0 := fun h0 => hfp.ne' ((hzero p hp).2 h0)
  have hgr : g r ≠ 0 := fun h0 => hfr.ne ((hzero r hr).2 h0)
  have hopp : g p * g r < 0 := by
    by_contra! hle
    have h1 : 0 < g p * g r := hle.lt_of_ne (mul_ne_zero hgp hgr).symm
    exact (hside (g p) hgp p hp (mul_self_pos.2 hgp) r hr h1 hfp).not_gt hfr
  refine ⟨-g p, neg_ne_zero.2 hgp, ?_⟩
  have hev : ∀ᶠ e' in 𝓝 e, slidRay (S.shift b) e' (5 / 2, x) ∈ ball p₀ ε := by
    refine (Continuous.tendsto' ?_ e p₀ rfl).eventually (ball_mem_nhds _ hε)
    simp only [slidRay, Complex.mk_eq_add_mul_I]
    fun_prop
  filter_upwards [hev] with e' he' hne
  set v := slidRay (S.shift b) e' (5 / 2, x)
  have hgv : g v = -(5 / 2) * (e' - e) := by
    simp only [g, v, slidRay_of_two_le (show (2 : ℝ) ≤ 5 / 2 by norm_num) x]
    ring
  show 0 < -g p * (e' - e) * f v
  have hgv0 : g v ≠ 0 := by rw [hgv]; exact mul_ne_zero (by norm_num) (sub_ne_zero.2 hne)
  have hfv : f v ≠ 0 := fun h0 => hgv0 ((hzero v he').1 h0)
  suffices 0 < g p * g v * f v by rw [hgv] at this; linarith
  rcases lt_or_gt_of_ne (mul_ne_zero hgp hgv0) with hs | hs
  · refine mul_pos_of_neg_of_neg hs (hfv.lt_or_gt.resolve_right fun hv => ?_)
    refine (hside (g v) hgv0 v he' (mul_self_pos.2 hgv0) r hr ?_ hv).not_gt hfr
    nlinarith [mul_pos_of_neg_of_neg hs hopp, mul_self_pos.2 hgp]
  · exact mul_pos hs (hside (g p) hgp p hp (mul_self_pos.2 hgp) v he' hs hfp)

/-- The bottom arc of a square is not homotopic to a way through its piece and back along the
segment. -/
private theorem not_homotopic_segment (h : S.IsSlid F₂ G g ψ φ) (hm : m ∈ S.slopes b)
    (hm' : m' ∈ S.slopes b) (hne : m' ≠ m) {p q : P.side}
    (hp : (p : N) = S.point b m (5 / 2, x)) (hq : (q : N) = S.point b m' (5 / 2, x))
    (hxI : x ∈ Icc (0 : ℝ) 1) (γ c : Path p q)
    (hγ : ∀ t, (γ t : N) ∈ discSet P F₂.core F₂.disc)
    (hc : ∀ t, (c t : N) ∈ S.chart b '' (slideBox (S.len b) ∩ {v | 0 ≤ v.2})) :
    ¬ γ.Homotopic c := by
  intro hγc
  have hS := S.isSlideChart b
  set t₁ : ℝ → ℝ := fun e => ‖S.shape b ⟨-e, 1⟩‖⁻¹ with ht₁
  have ht₁' : ∀ e, 0 < t₁ e ∧ t₁ e < 1 := fun e =>
    ⟨(hS.norm_ray_mem (m := e)).1, (hS.norm_ray_mem (m := e)).2.1⟩
  have hfoot : ∀ e, (t₁ e, (0 : ℝ)) ∈ slidStrip (S.shape b) e := fun e =>
    ⟨⟨le_rfl, by linarith [(ht₁' e).2]⟩, le_rfl, zero_le_one⟩
  set z : ℝ → ℂ := fun e => t₁ e • (⟨-e, 1⟩ : ℂ) with hz
  have hray : ∀ e, slidRay (S.shift b) e (t₁ e, 0) = (S.shift b 0 + z e, 0) := fun e => by
    refine Prod.ext (Complex.ext ?_ (by simp [slidRay, z])) rfl
    simp [slidRay, z, smoothTransition.one_of_one_le
      (show (1 : ℝ) ≤ 2 - t₁ e by linarith [(ht₁' e).2])]
    ring
  have hzn : ∀ e, ‖S.shape b (z e)‖ = 1 := fun e => by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (ht₁' e).1, ht₁]
    exact inv_mul_cancel₀ (inv_pos.1 (ht₁' e).1).ne'
  -- the box is convex
  set Kb : Set (ℂ × ℝ) := slideBox (S.len b) ∩ {v | 0 ≤ v.2}
  have hKbc : IsCompact Kb :=
    (isCompact_slideBox _).inter_right (isClosed_le continuous_const continuous_snd)
  have hKbv : Convex ℝ Kb := by
    rw [show Kb = (Icc (-S.len b) (S.len b) ×ℂ Icc (-3) 3) ×ˢ Icc (0 : ℝ) 1 by
      ext v
      simp only [Kb, slideBox, mem_inter_iff, mem_ofPred_eq, mem_prod, Complex.mem_reProdIm,
        mem_Icc, abs_le]
      exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2⟩, h4, h3.2⟩,
        fun ⟨⟨h1, h2⟩, h4, h3⟩ => ⟨⟨h1, h2, by linarith, h3⟩, h4⟩⟩]
    exact (((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)).prod (convex_Icc _ _)
  have hrim : ∀ u : ℂ, ‖u‖ = 1 → ((S.shift b 0 + (S.shape b).symm u, (0 : ℝ)) : ℂ × ℝ) ∈ Kb ∧
      P.height (S.chart b (S.shift b 0 + (S.shape b).symm u, 0)) = 0 ∧
      ∀ k, g k = S.core b →
        F₂.core k (S.chart b (S.shift b 0 + (S.shape b).symm u, 0)) = 0 := by
    intro u hu
    obtain ⟨hre, him⟩ := hS.core_small ((S.shape b).symm u) (by simpa using hu.le)
    obtain ⟨hre₁, hre₂⟩ := abs_lt.1 hre
    obtain ⟨him₁, him₂⟩ := abs_lt.1 him
    obtain ⟨hL0, hL1⟩ := (hS.profile_mem 0).1
    have hb : ((S.shift b 0 + (S.shape b).symm u, (0 : ℝ)) : ℂ × ℝ) ∈ slideBox (S.len b) :=
      ⟨abs_le.2 ⟨by simp; linarith [hS.one_le], by simp; linarith⟩,
        abs_le.2 ⟨by simp; linarith, by simp; linarith⟩, by simp⟩
    refine ⟨⟨hb, le_refl (0 : ℝ)⟩, (hS.isLevelChart.eq_zero_iff _ (hS.box_subset hb)).2 rfl,
      fun k hk => ?_⟩
    obtain ⟨j, hj, -, hzero, -⟩ := h.box b _ hb le_rfl
    obtain rfl : j = k := g.injective (hj.trans hk.symm)
    exact hzero.2 (by simpa using hu)
  obtain ⟨j, hj, -⟩ := h.box b _ (hS.slidRay_mem hm (hfoot m)).1 le_rfl
  have hfootK : ∀ e, slidRay (S.shift b) e (t₁ e, 0) =
      (S.shift b 0 + (S.shape b).symm (S.shape b (z e)), 0) := fun e => by
    rw [hray, ContinuousLinearEquiv.symm_apply_apply]
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (p : N)
  have hpd : (p : N) ∈ discSet P F₂.core F₂.disc := by simpa using hγ 0
  have hqD : (q : N) ∈ D := by
    have hr : IsPreconnected (range fun t => (γ t : N)) :=
      (isConnected_range (continuous_subtype_val.comp γ.continuous)).isPreconnected
    exact hr.subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 hγ) ⟨1, by simp⟩
  have hmemD : ∀ e ∈ S.slopes b, S.point b e (5 / 2, x) ∈ D →
      ∀ r ∈ slidStrip (S.shape b) e, S.point b e r ∈ D := fun e he heD r hr => by
    rw [show D = connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b e (5 / 2, x)) from
      connectedComponentIn_eq heD]
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).isPreconnected.image _
      (S.continuousOn_point he) |>.subset_connectedComponentIn
      (mem_image_of_mem _ (S.mem_slidStrip hxI))
      (image_subset_iff.2 fun v hv => h.point_mem he hv) (mem_image_of_mem _ hr)
  have hDd : D ⊆ discSet P F₂.core F₂.disc := connectedComponentIn_subset _ _
  have hDP : D ⊆ P.side := fun y hy => (hDd hy).1.1
  have hmD := hmemD m hm (hp ▸ mem_connectedComponentIn hpd)
  have hm'D := hmemD m' hm' (hq ▸ hqD)
  -- the feet
  have hfootD : ∀ e ∈ S.slopes b, P.height (S.point b e (t₁ e, 0)) = 0 ∧
      F₂.core j (S.point b e (t₁ e, 0)) = 0 := fun e _ => by
    obtain ⟨-, h0, hk⟩ := hrim (S.shape b (z e)) (hzn e)
    exact ⟨by rw [Slides.point, hfootK]; exact h0, by rw [Slides.point, hfootK]; exact hk j hj⟩
  let a : P.side := ⟨S.point b m (t₁ m, 0), hDP (hmD _ (hfoot m))⟩
  let a' : P.side := ⟨S.point b m' (t₁ m', 0), hDP (hm'D _ (hfoot m'))⟩
  have hzne : z m' ≠ z m := fun heq => hne <| by
    have h1 := congrArg Complex.im heq
    have h2 := congrArg Complex.re heq
    simp [z] at h1 h2
    rw [h1] at h2
    exact mul_left_cancel₀ (ht₁' m).1.ne' (by linarith)
  obtain ⟨β, hβ0, hβ1, hβh⟩ : ∃ β : Icc (0 : ℝ) 1 ≃ₜ ↥(D ∩ {y | F₂.core j y = 0}),
      (β 0 : N) = a ∧ (β 1 : N) = a' ∧
        ∀ t, P.height (β t) = 0 → (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
    have hD : D ∈ F₂.discs := mem_image_of_mem _ hpd
    obtain ⟨β, hβ⟩ := F₂.exists_bottom_arc hD (hmD _ (hfoot m)) (hfootD m hm).2
    obtain ⟨s, hs⟩ := β.surjective ⟨a, hmD _ (hfoot m), (hfootD m hm).2⟩
    obtain ⟨s', hs'⟩ := β.surjective ⟨a', hm'D _ (hfoot m'), (hfootD m' hm').2⟩
    have hss : s ≠ s' := fun heq => hzne <| by
      have hchart : S.point b m (t₁ m, 0) = S.point b m' (t₁ m', 0) :=
        congrArg Subtype.val (hs.symm.trans (heq ▸ hs'))
      have := (S.chart b).injOn (hS.box_subset (hS.slidRay_mem hm (hfoot m)).1)
        (hS.box_subset (hS.slidRay_mem hm' (hfoot m')).1) hchart
      rw [hray, hray] at this
      exact (add_left_cancel (congrArg Prod.fst this)).symm
    have hβh := fun t h0 => (hβ t).1 h0
    rcases hβh s (by rw [hs]; exact (hfootD m hm).1) with h0 | h0 <;>
      rcases hβh s' (by rw [hs']; exact (hfootD m' hm').1) with h1 | h1
    · exact absurd (Subtype.ext (h0.trans h1.symm)) hss
    · obtain rfl : s = 0 := Subtype.ext h0
      obtain rfl : s' = 1 := Subtype.ext h1
      exact ⟨β, congrArg Subtype.val hs, congrArg Subtype.val hs', hβh⟩
    · obtain rfl : s = 1 := Subtype.ext h0
      obtain rfl : s' = 0 := Subtype.ext h1
      refine ⟨unitInterval.symmHomeomorph.trans β, ?_, ?_, fun t ht => ?_⟩
      · show (β (unitInterval.symm 0) : N) = _
        rw [unitInterval.symm_zero, hs]
      · show (β (unitInterval.symm 1) : N) = _
        rw [unitInterval.symm_one, hs']
      · have := hβh (unitInterval.symm t) ht
        rw [unitInterval.coe_symm_eq] at this
        exact this.symm.imp (fun h => by linarith) fun h => by linarith
    · exact absurd (Subtype.ext (h0.trans h1.symm)) hss
  -- the arc on the rim
  set v := S.shape b (z m) with hv
  set w := S.shape b (z m') with hw
  set θ := (w / v).arg
  have hv1 : ‖v‖ = 1 := hzn m
  have hw1 : ‖w‖ = 1 := hzn m'
  have hvne : v ≠ 0 := norm_pos_iff.1 (by rw [hv1]; exact one_pos)
  have hθw : v * (Circle.exp (θ * 1) : ℂ) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I (w / v)
    rw [norm_div, hw1, hv1, div_one, Complex.ofReal_one, one_mul] at h
    rw [mul_one, Circle.coe_exp, h, mul_div_cancel₀ _ hvne]
  have hθ0 : θ ≠ 0 := fun h0 => hzne ((S.shape b).injective
    (show w = v by rw [← hθw, h0]; simp))
  set ζ : I → ℂ × ℝ := fun t =>
    (S.shift b 0 + (S.shape b).symm (v * (Circle.exp (θ * t) : ℂ)), 0) with hζ
  have harc : ∀ t : I, ‖v * (Circle.exp (θ * t) : ℂ)‖ = 1 := fun t => by
    rw [norm_mul, hv1, Circle.norm_coe, mul_one]
  have hζK : ∀ t, ζ t ∈ Kb := fun t => (hrim _ (harc t)).1
  have hKP : S.chart b '' Kb ⊆ P.side := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hS.toIsSlideBox.nonneg_iff hu.1).2 hu.2
  have hsrc : Kb ⊆ (S.chart b).source := fun u hu => hS.box_subset hu.1
  let pm : Path a a' :=
    { toFun := fun t => ⟨S.chart b (ζ t), hKP (mem_image_of_mem _ (hζK t))⟩
      continuous_toFun := ((S.chart b).continuousOn.comp_continuous (by fun_prop)
        fun t => hsrc (hζK t)).subtype_mk _
      source' := Subtype.ext (by simp [a, ζ, hv, Slides.point, hfootK])
      target' := Subtype.ext (by
        simp only [a', Slides.point, hfootK, ← hw, ζ, Icc.coe_one, hθw]) }
  let pβ : Path a a' :=
    { toFun := fun t => ⟨β t, hDP (β t).2.1⟩
      continuous_toFun := (continuous_subtype_val.comp β.continuous).subtype_mk _
      source' := Subtype.ext hβ0
      target' := Subtype.ext hβ1 }
  -- the ways up the strips
  have hstrip : ∀ e, ∀ t : I, (((1 - (t : ℝ)) * t₁ e + t * (5 / 2), t * x) : ℝ × ℝ) ∈
      slidStrip (S.shape b) e := fun e t => by
    have h1 := ht₁' e
    exact ⟨⟨by show t₁ e ≤ _; nlinarith [t.2.1], by nlinarith [t.2.1, t.2.2]⟩,
      mul_nonneg t.2.1 hxI.1, mul_le_one₀ t.2.2 hxI.1 hxI.2⟩
  have hpc : ∀ e ∈ S.slopes b, Continuous fun t : I =>
      S.point b e (((1 - (t : ℝ)) * t₁ e + t * (5 / 2), t * x) : ℝ × ℝ) := fun e he =>
    (S.continuousOn_point he).comp_continuous (by fun_prop) (hstrip e)
  let lv : Path a p :=
    { toFun := fun t => ⟨_, hDP (hmD _ (hstrip m t))⟩
      continuous_toFun := (hpc m hm).subtype_mk _
      source' := Subtype.ext (by simp [a])
      target' := Subtype.ext (by simp [hp]) }
  let lw : Path a' q :=
    { toFun := fun t => ⟨_, hDP (hm'D _ (hstrip m' t))⟩
      continuous_toFun := (hpc m' hm').subtype_mk _
      source' := Subtype.ext (by simp [a'])
      target' := Subtype.ext (by simp [hq]) }
  have hlK : ∀ e ∈ S.slopes b, ∀ r ∈ slidStrip (S.shape b) e,
      S.point b e r ∈ S.chart b '' Kb := fun e he r hr =>
    mem_image_of_mem _ ⟨(hS.slidRay_mem he hr).1, hr.2.1⟩
  have hγD : range γ ⊆ Subtype.val ⁻¹' D := by
    rintro _ ⟨t, rfl⟩
    exact (isConnected_range (continuous_subtype_val.comp γ.continuous)).isPreconnected
      |>.subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 hγ) ⟨t, rfl⟩
  have h1 := IsSimplyConnected.mk_eq_mk (F₂.isSimplyConnected_preimage_disc hpd) pβ
    (lv.trans (γ.trans lw.symm)) (range_subset_iff.2 fun t => (β t).2.1) (by
    rw [Path.trans_range, Path.trans_range, Path.symm_range, union_subset_iff, union_subset_iff]
    exact ⟨range_subset_iff.2 fun t => hmD _ (hstrip m t), hγD,
      range_subset_iff.2 fun t => hm'D _ (hstrip m' t)⟩)
  have h3 := IsSimplyConnected.mk_eq_mk (isSimplyConnected_preimage_image hKbc hKbv
    ⟨_, hζK 0⟩ ((S.chart b).continuousOn.mono hsrc) ((S.chart b).injOn.mono hsrc) hKP)
    (lv.trans (c.trans lw.symm)) pm (by
    rw [Path.trans_range, Path.trans_range, Path.symm_range, union_subset_iff, union_subset_iff]
    exact ⟨range_subset_iff.2 fun t => hlK m hm _ (hstrip m t), range_subset_iff.2 hc,
      range_subset_iff.2 fun t => hlK m' hm' _ (hstrip m' t)⟩)
    (range_subset_iff.2 fun t => mem_image_of_mem _ (hζK t))
  have hβm : pβ.Homotopic pm := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [h1, ← h3]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hγc]
  refine F₂.not_homotopic_bottom hDd β hβh pβ pm (fun _ => rfl) (fun t => (hrim _ (harc t)).2.1)
    (fun t => (hrim _ (harc t)).2.2 j hj) (fun s t hst => ?_) hβm
  have h' : ζ s = ζ t :=
    (S.chart b).injOn (hsrc (hζK s)) (hsrc (hζK t)) (congrArg Subtype.val hst)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective (mul_left_cancel₀ hvne
    ((S.shape b).symm.injective (add_left_cancel (congrArg Prod.fst h')))) :
      Circle.exp (θ * s) = Circle.exp (θ * t))
  have hlt : |θ * ((s : ℝ) - t)| ≤ π := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2
      ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩)).trans (Complex.abs_arg_le_pi _)
  obtain rfl : n = 0 := by
    by_contra hn0
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [show θ * ((s : ℝ) - t) = n * (2 * π) by rw [mul_sub, hn]; ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hlt
    nlinarith [Real.pi_pos]
  exact Subtype.ext (mul_left_cancel₀ hθ0 (by simpa using hn))

/-- **One line in each piece.** If all lines of a gap have pockets, no piece holds two of them. -/
theorem openPiece_ne_of_forall_isPocket (h : S.IsSlid F₂ G g ψ φ) (hx : x ∈ Ioo 0 (S.top b))
    (hxl : x ∉ S.levels b) (hall : ∀ e ∈ S.slopes b, ∃ (s τ : ℝ) (R : Set N),
      F₂.IsPocket φ (S.point b e (5 / 2, x)) s τ R)
    (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b) (hne : m' ≠ m) :
    S.point b m' (5 / 2, x) ∉ F₂.openPiece φ (S.point b m (5 / 2, x)) := by
  have hφc : Continuous φ := h.isSheet.contMDiff.continuous
  suffices key : ∀ n : ℕ, ∀ {m m' : ℝ}, m ∈ S.slopes b → m' ∈ S.slopes b → m < m' →
      ((S.slopes b).filter fun e => m < e ∧ e < m').card = n →
      S.point b m' (5 / 2, x) ∉ F₂.openPiece φ (S.point b m (5 / 2, x)) by
    rcases hne.lt_or_gt with hlt | hlt
    · intro hmem
      refine key _ hm' hm hlt rfl ?_
      rw [Frame.openPiece_eq hmem]
      obtain ⟨s, τ, R, hR⟩ := hall m hm
      exact Frame.mem_openPiece hR.mem
    · exact key _ hm hm' hlt rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m m' hm hm' hlt hn hmem
  set c : ℝ → N := fun e => S.point b e (5 / 2, x)
  set K := F₂.openPiece φ (c m)
  have hseg := fun e (he : e ∈ Icc m m') => h.segment_spec hm hm' hx hxl he
  have hcc : ContinuousOn c (Icc m m') := (S.chart b).continuousOn.comp
    (Continuous.continuousOn (by simp only [slidRay, Complex.mk_eq_add_mul_I]; fun_prop))
    fun e he => (S.isSlideChart b).box_subset (hseg e he).1
  have hmemc : ∀ e ∈ S.slopes b, c e ∈ F₂.openPiece φ (c e) := fun e he => by
    obtain ⟨s, τ, R, hR⟩ := hall e he
    exact Frame.mem_openPiece hR.mem
  -- a pair that is nearer does not share a piece
  have hsmall : ∀ {e e' : ℝ}, e ∈ S.slopes b → e' ∈ S.slopes b → e < e' → m ≤ e → e' ≤ m' →
      ∀ {r : ℝ}, r ∈ S.slopes b → m < r → r < m' → (r ≤ e ∨ e' ≤ r) →
      c e' ∉ F₂.openPiece φ (c e) := fun he he' hlt' h1 h2 r hr hr1 hr2 hout =>
    ih _ (hn ▸ Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun u hu => by
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, h1.trans_lt hu.2.1, hu.2.2.trans_le h2⟩) |>.2
      ⟨r, Finset.mem_filter.2 ⟨hr, hr1, hr2⟩, fun hu => by
        obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hu
        rcases hout with h5 | h5 <;> linarith⟩)) he he' hlt' rfl
  have hKc : IsPreconnected K := F₂.isPreconnected_openPiece φ _
  have hcm : c m ∈ K := hmemc m hm
  by_cases hbetween : ∃ e ∈ S.slopes b, m < e ∧ e < m'
  · -- a line between separates
    obtain ⟨e, he, he1, he2⟩ := hbetween
    obtain ⟨s, τ, R, hR⟩ := hall e he
    set L := F₂.openPiece φ (c e)
    have heK : c e ∉ K := hsmall hm he he1 le_rfl he2.le he he1 he2 (.inr le_rfl)
    have hKL : Disjoint K L := disjoint_left.2 fun y hyK hyL => heK <| by
      rw [show K = F₂.openPiece φ y from (Frame.openPiece_eq hyK).symm, Frame.openPiece_eq hyL]
      exact hmemc e he
    have hoff : ∀ u ∈ Icc m m', u ≠ e → c u ∉ L := fun u hu hue huL => by
      have hus : u ∈ S.slopes b := (hseg u hu).2.2.2.1.1 (F₂.openPiece_subset φ _ huL).1
      rcases hue.lt_or_gt with hl | hl
      · rcases hu.1.eq_or_lt with rfl | hu1
        · exact disjoint_left.1 hKL hcm huL
        · refine hsmall hus he hl hu.1 he2.le he he1 he2 (.inr le_rfl) ?_
          rw [Frame.openPiece_eq huL]
          exact hmemc e he
      · rcases hu.2.eq_or_lt with rfl | hu2
        · exact disjoint_left.1 hKL hmem huL
        · exact hsmall he hus hl he1.le hu.2 he he1 he2 (.inl le_rfl) huL
    have hA : Ico m e ⊆ Icc m m' := fun u hu => ⟨hu.1, hu.2.le.trans he2.le⟩
    have hB : Ioc e m' ⊆ Icc m m' := fun u hu => ⟨he1.le.trans hu.1.le, hu.2⟩
    have hU : IsPreconnected (c '' Ico m e ∪ K ∪ c '' Ioc e m') :=
      ((isPreconnected_Ico.image c (hcc.mono hA)).union (c m)
        (mem_image_of_mem c (left_mem_Ico.2 he1)) hcm hKc).union (c m') (.inr hmem)
          (mem_image_of_mem c (right_mem_Ioc.2 he2))
          (isPreconnected_Ioc.image c (hcc.mono hB))
    have hUsub : c '' Ico m e ∪ K ∪ c '' Ioc e m' ⊆ P.openCut φ := by
      rintro y ((⟨u, hu, rfl⟩ | hy) | ⟨u, hu, rfl⟩)
      exacts [(hseg u (hA hu)).2.1, (F₂.openPiece_subset φ _ hy).2, (hseg u (hB hu)).2.1]
    have hUdis : Disjoint (c '' Ico m e ∪ K ∪ c '' Ioc e m') L := by
      refine disjoint_left.2 ?_
      rintro y ((⟨u, hu, rfl⟩ | hy) | ⟨u, hu, rfl⟩)
      exacts [hoff u (hA hu) hu.2.ne, disjoint_left.1 hKL hy, hoff u (hB hu) hu.1.ne']
    have hall' := fun hne => hR.subset_of_isPreconnected hφc hU hUsub hUdis hne
    obtain ⟨k, hk, hsign⟩ := h.exists_sign_change he hx
    have heI : e ∈ Icc m m' := ⟨he1.le, he2.le⟩
    have hnear := ((hcc.continuousAt (Icc_mem_nhds he1 he2)).tendsto.eventually
      (hR.eventually_near hφc (hmemc e he))).and (hsign.and (Ioo_mem_nhds he1 he2))
    obtain ⟨u, ⟨hu, hu', huI⟩, hue⟩ :=
      ((hnear.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio e))).exists
    obtain ⟨v, ⟨hv, hv', hvI⟩, hve⟩ :=
      ((hnear.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi e))).exists
    replace hue : u < e := hue
    replace hve : e < v := hve
    have h1 := hu' hue.ne
    have h2 := hv' hve.ne'
    have hs : s ≠ 0 := fun h0 => by simpa [h0] using hR.mul_self_sign
    have huU : c u ∈ c '' Ico m e ∪ K ∪ c '' Ioc e m' :=
      .inl (.inl (mem_image_of_mem c ⟨huI.1.le, hue⟩))
    have hvU : c v ∈ c '' Ico m e ∪ K ∪ c '' Ioc e m' :=
      .inr (mem_image_of_mem c ⟨hve, hvI.2.le⟩)
    have hopp : (0 < s * (F₂.disc (c u)).im) ↔ ¬ 0 < s * (F₂.disc (c v)).im := by
      have h3 : (F₂.disc (c u)).im * (F₂.disc (c v)).im < 0 := by
        refine neg_of_mul_pos_right (a := k * k * ((u - e) * (v - e))) ?_
          (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg k)
            (mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 hue).le (sub_pos.2 hve).le))
        exact (mul_pos h1 h2).trans_eq (by ring)
      have h4 : (s * (F₂.disc (c u)).im) * (s * (F₂.disc (c v)).im) < 0 := by
        nlinarith [mul_self_pos.2 hs]
      constructor
      · intro hp hq
        exact h4.not_gt (mul_pos hp hq)
      · intro hq
        by_contra hp
        exact h4.not_ge (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hp) (not_lt.1 hq))
    by_cases hp : 0 < s * (F₂.disc (c u)).im
    · exact hopp.1 hp (hv.1 (hall' ⟨_, huU, hu.2 hp⟩ hvU))
    · have hq : 0 < s * (F₂.disc (c v)).im := by_contra fun hq => hp (hopp.2 hq)
      exact hp (hu.1 (hall' ⟨_, hvU, hv.2 hq⟩ huU))
  -- neighbours
  push Not at hbetween
  obtain ⟨s, τ, R, hR⟩ := hall m hm
  have hnot : ∀ u ∈ Ioo m m', u ∉ S.slopes b := fun u hu hus =>
    (hbetween u hus hu.1).not_gt hu.2
  have hJ : IsPreconnected (c '' Ioo m m') :=
    isPreconnected_Ioo.image c (hcc.mono Ioo_subset_Icc_self)
  have hJdis : Disjoint (c '' Ioo m m') K := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ hy
    exact hnot u hu ((hseg u (Ioo_subset_Icc_self hu)).2.2.2.1.1 (F₂.openPiece_subset φ _ hy).1)
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ℝ, ∀ w ∈ ({m, m'} : Set ℝ), ∀ᶠ u in 𝓝 w, u ∈ Ioo m m' →
      0 < τ' * (F₂.disc (c u)).im := by
    have hev : ∀ w ∈ ({m, m'} : Set ℝ), ∀ᶠ u in 𝓝 w, u ∈ Ioo m m' →
        (c u ∈ R ↔ 0 < s * (F₂.disc (c u)).im) ∧ (F₂.disc (c u)).im ≠ 0 := by
      intro w hw
      have hwS : w ∈ S.slopes b ∧ c w ∈ K ∧ w ∈ Icc m m' := by
        rcases hw with rfl | rfl
        exacts [⟨hm, hcm, le_rfl, hlt.le⟩, ⟨hm', hmem, hlt.le, le_rfl⟩]
      obtain ⟨k, -, hsign⟩ := h.exists_sign_change hwS.1 hx
      have hev := (hcc w hwS.2.2).tendsto.eventually (hR.eventually_near hφc hwS.2.1)
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev, hsign] with u hu hu' huI
      have hne : u ≠ w := fun h0 => hnot u huI (h0 ▸ hwS.1)
      exact ⟨hu (Ioo_subset_Icc_self huI), fun h0 => by
        simpa [show (F₂.disc (S.point b u (5 / 2, x))).im = 0 from h0] using hu' hne⟩
    by_cases hin : (c '' Ioo m m' ∩ R).Nonempty
    · refine ⟨s, fun w hw => (hev w hw).mono fun u hu huI => (hu huI).1.1 ?_⟩
      exact hR.subset_of_isPreconnected hφc hJ
        (image_subset_iff.2 fun v hv => (hseg v (Ioo_subset_Icc_self hv)).2.1) hJdis hin
        (mem_image_of_mem c huI)
    · refine ⟨-s, fun w hw => (hev w hw).mono fun u hu huI => ?_⟩
      have hle : s * (F₂.disc (c u)).im ≤ 0 :=
        not_lt.1 fun h0 => hin ⟨_, mem_image_of_mem c huI, (hu huI).1.2 h0⟩
      have hne : s * (F₂.disc (c u)).im ≠ 0 :=
        mul_ne_zero (fun h0 => by simpa [h0] using hR.mul_self_sign) (hu huI).2
      rw [neg_mul]
      exact neg_pos.2 (hle.lt_of_ne hne)
  -- the two ways
  have hcP : ∀ u ∈ Icc m m', c u ∈ P.side := fun u hu =>
    (Piece.pos_of_mem_openCut (hseg u hu).2.1).le
  let p : P.side := ⟨c m, hcP m ⟨le_rfl, hlt.le⟩⟩
  let q : P.side := ⟨c m', hcP m' ⟨hlt.le, le_rfl⟩⟩
  have hJ' := (F₂.isPathConnected_piece h.isSheet hR.mem).joinedIn (c m) hcm (c m') hmem
  let γ : Path p q :=
    { toFun := fun t => ⟨hJ'.somePath t,
        (F₂.openPiece_subset φ _ (hJ'.somePath_mem t)).1.1.1⟩
      continuous_toFun := hJ'.somePath.continuous.subtype_mk _
      source' := Subtype.ext hJ'.somePath.source
      target' := Subtype.ext hJ'.somePath.target }
  set u : I → ℝ := fun t => (1 - (t : ℝ)) * m + t * m'
  have hu : ∀ t, u t ∈ Icc m m' := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  let cp : Path p q :=
    { toFun := fun t => ⟨c (u t), hcP _ (hu t)⟩
      continuous_toFun := (hcc.comp_continuous (by fun_prop) hu).subtype_mk _
      source' := Subtype.ext (by simp [u, p])
      target' := Subtype.ext (by simp [u, q]) }
  have hγK : ∀ t, (γ t : N) ∈ K := fun t => hJ'.somePath_mem t
  refine h.not_homotopic_segment hm hm' hlt.ne' (p := p) (q := q) rfl rfl
    ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo b).2]⟩ γ cp
    (fun t => (F₂.openPiece_subset φ _ (hγK t)).1)
    (fun t => mem_image_of_mem _ ⟨(hseg _ (hu t)).1, hx.1.le⟩) ?_
  refine F₂.homotopic_of_beside γ cp (fun t => ⟨(F₂.openPiece_subset φ _ (hγK t)).1,
    Piece.pos_of_mem_openCut (F₂.openPiece_subset φ _ (hγK t)).2, fun i => ?_⟩)
    (fun t h0 h1 => ?_) (τ := τ') ?_ ?_
  · exact ((F₂.openPiece_subset φ _ (hγK t)).1.1.2 i).lt_of_ne fun h0 =>
      disjoint_left.1 (hR.core_free i) (hγK t) h0
  · have hut : u t ∈ Ioo m m' := ⟨by nlinarith, by nlinarith⟩
    exact ⟨Piece.pos_of_mem_openCut (hseg _ (hu t)).2.1, (hseg _ (hu t)).2.2.1,
      (hseg _ (hu t)).2.2.2.2 (hnot _ hut)⟩
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [((show Continuous u by fun_prop).tendsto' 0 m (by simp [u])).eventually
      (hτ' m (by simp)), Iio_mem_nhds (show (0 : I) < 1 from zero_lt_one)] with t ht ht1 ht0
    have ht0' : 0 < (t : ℝ) := t.2.1.lt_of_ne fun h0 => ht0 (Subtype.ext h0.symm)
    exact ht ⟨by simp only [u]; nlinarith, by
      simp only [u]; nlinarith [show (t : ℝ) < 1 from ht1]⟩
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [((show Continuous u by fun_prop).tendsto' 1 m' (by simp [u])).eventually
      (hτ' m' (by simp)), Ioi_mem_nhds (show (0 : I) < 1 from zero_lt_one)] with t ht ht0 ht1
    have ht1' : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h1 => ht1 (Subtype.ext h1)
    exact ht ⟨by simp only [u]; nlinarith [show (0 : ℝ) < t from ht0], by
      simp only [u]; nlinarith⟩

end IsSlid

end Canon.Sutured.Frame.Slides

end
