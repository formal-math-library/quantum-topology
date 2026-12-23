/-
Closed tangles that differ by depths in one band, moved into general position together.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.WindowCount
import Canon.Lemmas.Kontsevich.Combinatorial.InsertMarks
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.BesideCurve
import Canon.Lemmas.Tangle.ClosedLinkIsotopy
import Canon.Lemmas.Tangle.HybridIsotopy
import Canon.Lemmas.Tangle.MarkMove
import Canon.Lemmas.Tangle.MorseWordStable

/-!
# States of one diagram, perturbed together

Let finitely many tangles without arcs have one shadow and differ only in the depths of their
points at the heights of a band, in which each of them has a word. A general position of one of
them, with the differences of depth added, is a general position of all of them at once: near
enough to the given tangles it keeps their words in the band, and outside the band the moved
tangles have one and the same word below and one above.

## Main results

* `SkeinStructure.NullType.exists_states_isMorseWord`: tangles with one shadow that differ in a
  band are isotopic to tangles whose words differ only in the middle part.
-/

open Set Filter Topology Autonomous.WordCat
open scoped ContDiff

namespace SkeinStructure.NullType

open TangleB

variable {k : ℕ}

/-- A parameter of a closed curve has a translate by an integer in the unit interval. -/
private theorem exists_int_sub_mem_Icc (t : ℝ) : ∃ n : ℤ, t - n * 1 ∈ Icc (0 : ℝ) 1 :=
  ⟨⌊t⌋, by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩

/-- If adding the depths `d` turns the member at the time `0` of a smooth family of closed tangles
into a tangle, it turns the members at all nearby times into tangles. -/
theorem eventually_exists_add_depth {G : ℝ → TangleB 0 k} (hG : IsSmoothFamily G)
    {S : TangleB 0 k} (hw : S.width = (G 0).width) (hh : S.height = (G 0).height)
    {d : Fin k → ℝ → ℝ} (hd : ∀ c, ContDiff ℝ ∞ (d c))
    (hper : ∀ c, Function.Periodic (d c) 1)
    (hS : ∀ c t, S.circle c t = (G 0).circle c t + (0, d c t, 0)) :
    ∀ᶠ v in 𝓝 0, ∃ T : TangleB 0 k, T.width = (G 0).width ∧ T.height = (G 0).height ∧
      ∀ c t, T.circle c t = (G v).circle c t + (0, d c t, 0) := by
  set h : Fin k → ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun c p => (G p.1).circle c p.2 + (0, d c p.2, 0) with hh'
  have hsm : ∀ c, ContDiff ℝ ∞ (h c) := fun c => (hG.contDiff_circle c).add
    (contDiff_const.prodMk (((hd c).comp contDiff_snd).prodMk contDiff_const))
  have hperh : ∀ c v, Function.Periodic (fun t => h c (v, t)) 1 := fun c v t => by
    show (G v).circle c (t + 1) + (0, d c (t + 1), 0) = _
    rw [(G v).circle_periodic c t, hper c t]
  have h0 : ∀ c, (fun t => h c (0, t)) = S.circle c := fun c => funext fun t => (hS c t).symm
  have hinj := Reidemeister.eventually_injective_mixed (T := fun _ : Fin k => (1 : ℝ))
    (fun c => (hsm c).of_le (by simp)) hperh (R := fun _ => univ) (K := fun _ => Icc 0 1)
    (fun _ => isClosed_univ) (fun _ _ _ _ => mem_univ _) (fun _ => isCompact_Icc)
    (fun _ t _ => exists_int_sub_mem_Icc t) (a₀ := 0)
    (fun c t _ => by rw [h0]; exact S.circle_deriv_ne_zero c t)
    fun i j σ _ τ _ e => by
      obtain ⟨rfl, n, hn⟩ := S.circle_eq_imp (j := i) (j' := j) (x := σ) (y := τ)
        (by rw [← h0 i, ← h0 j]; exact e)
      exact ⟨rfl, n, by rw [hn, mul_one]⟩
  have hbox : ∀ᶠ v in 𝓝 0, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      h c (v, t) ∈ openBox (G 0).width (G 0).height := by
    refine eventually_all.2 fun c => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t _ => ?_
    refine ((hsm c).continuous.continuousAt.preimage_mem_nhds ?_)
    have ho : IsOpen (openBox (G 0).width (G 0).height) := by
      rw [show openBox (G 0).width (G 0).height =
          Ioo 0 (G 0).width ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 (G 0).height from
        Set.ext fun p => by simp [openBox, and_assoc]]
      exact isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    refine ho.mem_nhds ?_
    rw [← hw, ← hh, show h c (0, t) = S.circle c t from congrFun (h0 c) t]
    exact S.circle_mem_openBox c t
  filter_upwards [hinj, hbox] with v hv hb
  refine ⟨{
    width := (G 0).width
    height := (G 0).height
    width_pos := (G 0).width_pos
    height_pos := (G 0).height_pos
    arc := fun i => i.elim0
    circle := fun c t => h c (v, t)
    arc_contDiff := fun i => i.elim0
    circle_contDiff := fun c => (hsm c).comp (contDiff_const.prodMk contDiff_id)
    circle_periodic := fun c => hperh c v
    arc_deriv_ne_zero := fun i => i.elim0
    circle_deriv_ne_zero := fun c t => hv.1 c t (mem_univ t)
    arc_injective := fun i => i.elim0
    circle_injective := fun i j t ht t' ht' e => ?_
    arc_ne_circle := fun i => i.elim0
    arc_mem_openBox := fun i => i.elim0
    circle_mem_openBox := fun c t => ?_
    arc_zero_mem := fun i => i.elim0
    arc_one_mem := fun i => i.elim0 }, rfl, rfl, fun c t => rfl⟩
  · obtain ⟨hij, n, hn⟩ := hv.2 i j t (mem_univ t) t' (mem_univ t') e
    rw [mul_one] at hn
    have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [ht.1, ht'.2]
    have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, ht'.1]
    obtain rfl : n = 0 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
    exact ⟨hij, by simpa [sub_eq_zero] using hn⟩
  · obtain ⟨n, hn⟩ := exists_int_sub_mem_Icc t
    rw [show h c (v, t) = h c (v, t - n * 1) from ((hperh c v).sub_int_mul_eq n).symm]
    exact hb c _ hn

/-- **A family with the depths added.** A smooth family of closed tangles, with depths added that
turn its first member into the tangle `S`, is near the time `0` the start of a smooth family
beginning at `S`. -/
theorem exists_isSmoothFamily_add_depth {G : ℝ → TangleB 0 k} (hG : IsSmoothFamily G)
    {S : TangleB 0 k} (hw : S.width = (G 0).width) (hh : S.height = (G 0).height)
    {d : Fin k → ℝ → ℝ} (hd : ∀ c, ContDiff ℝ ∞ (d c))
    (hper : ∀ c, Function.Periodic (d c) 1)
    (hS : ∀ c t, S.circle c t = (G 0).circle c t + (0, d c t, 0)) :
    ∃ H : ℝ → TangleB 0 k, IsSmoothFamily H ∧ H 0 = S ∧
      ∀ᶠ v in 𝓝 0, ∀ c t, (H v).circle c t = (G v).circle c t + (0, d c t, 0) := by
  obtain ⟨e, he, hev⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_exists_add_depth hG hw hh hd hper hS)
  let f : ContDiffBump (0 : ℝ) := ⟨e / 4, e / 2, by positivity, by linarith⟩
  have hρ : ∀ v, dist (f v * v) 0 < e := fun v => by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg f.nonneg]
    rcases lt_or_ge (dist v 0) f.rOut with hlt | hge
    · rw [Real.dist_eq, sub_zero] at hlt
      have : f.rOut = e / 2 := rfl
      nlinarith [f.le_one (x := v), f.nonneg (x := v), abs_nonneg v]
    · rw [f.zero_of_le_dist hge, zero_mul]
      exact he
  choose H hHw hHh hHc using fun v => hev (hρ v)
  refine ⟨H, IsSmoothFamily.of_forall (fun v => (hHw v).trans (hHw 0).symm)
    (fun v => (hHh v).trans (hHh 0).symm) (fun i => i.elim0) (fun c => ?_), ?_, ?_⟩
  · simp only [hHc]
    exact ((hG.contDiff_circle c).comp
      (((f.contDiff.comp contDiff_fst).mul contDiff_fst).prodMk contDiff_snd)).add
      (contDiff_const.prodMk (((hd c).comp contDiff_snd).prodMk contDiff_const))
  · refine ext_of ((hHw 0).trans hw.symm) ((hHh 0).trans hh.symm) (fun i => i.elim0) fun c t => ?_
    rw [hHc, mul_zero, hS]
  · filter_upwards [f.eventuallyEq_one] with v hv c t
    rw [hHc, show f v = 1 from hv, one_mul]

/-- Tangles without arcs that agree near all their points of the heights of a window have the
same oriented image at these heights. -/
theorem mem_orientedCarrier_iff_of_eventuallyEq {S S' : TangleB 0 k} {z₀ z₁ : ℝ}
    (hz : ∀ c t, (S'.circle c t).2.2 = (S.circle c t).2.2)
    (h : ∀ c t, (S.circle c t).2.2 ∈ Icc z₀ z₁ → S.circle c =ᶠ[𝓝 t] S'.circle c)
    {p v : ℝ × ℝ × ℝ} (h0 : z₀ ≤ p.2.2) (h1 : p.2.2 ≤ z₁) :
    (p, v) ∈ S.orientedCarrier ↔ (p, v) ∈ S'.orientedCarrier := by
  constructor
  · rintro (⟨i, -⟩ | ⟨c, t, r, hr, e⟩)
    · exact i.elim0
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    have hst := h c t ⟨h0, h1⟩
    exact Or.inr ⟨c, t, r, hr, by rw [hst.eq_of_nhds, hst.deriv_eq]⟩
  · rintro (⟨i, -⟩ | ⟨c, t, r, hr, e⟩)
    · exact i.elim0
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    rw [hz] at h0 h1
    have hst := h c t ⟨h0, h1⟩
    exact Or.inr ⟨c, t, r, hr, by rw [hst.eq_of_nhds, hst.deriv_eq]⟩

/-- The number of points of a closed tangle left of an abscissa on a regular level is the number
of points of the level, with velocities, in the window up to this abscissa. -/
theorem ncard_carrier_lt_eq (T : TangleB 0 k) {z x : ℝ} {l : List Bool}
    (hl : T.IsLevelWord 0 T.width z l) (hx : x ≤ T.width) :
    {q ∈ T.carrier | q.2.2 = z ∧ q.1 < x}.ncard = (T.levelJets 0 x z).ncard := by
  have he : {q ∈ T.carrier | q.2.2 = z ∧ q.1 < x} = Prod.fst '' T.levelJets 0 x z := by
    ext q
    constructor
    · rintro ⟨hq, hqz, hqx⟩
      rw [carrier_eq_image_jets] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      exact ⟨j, ⟨hj, hqz, (T.fst_mem_Ioo_of_mem_jets hj).1, hqx⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hjz, -, hjx⟩, rfl⟩
      exact ⟨carrier_eq_image_jets T ▸ ⟨j, hj, rfl⟩, hjz, hjx⟩
  rw [he]
  refine InjOn.ncard_image fun j hj j' hj' e => ?_
  obtain ⟨js, hm, hp, -⟩ := hl.2
  by_contra hne
  exact fst_ne_of_pairwise_fst_lt hp ((hm j).2 ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans_le hx⟩)
    ((hm j').2 ⟨hj'.1, hj'.2.1, hj'.2.2.1, hj'.2.2.2.trans_le hx⟩) hne (congrArg Prod.fst e)

/-- The places of the components on a regular level are stable in a smooth family of closed
tangles. -/
theorem eventually_isPointAt {H : ℝ → TangleB 0 k} (hH : IsSmoothFamily H) {z : ℝ}
    {l : List Bool} (hl : (H 0).IsLevelWord 0 (H 0).width z l) {c : Fin k} {i : ℕ}
    (hp : Kontsevich.Plat.IsPointAt (H 0) z c i) :
    ∀ᶠ v in 𝓝 0, Kontsevich.Plat.IsPointAt (H v) z c i := by
  obtain ⟨p, ⟨t, rfl⟩, hpz, hcard⟩ := hp
  have hjet : ((H 0).circle c t, deriv ((H 0).circle c) t) ∈ (H 0).jets := Or.inr ⟨c, t, rfl⟩
  obtain ⟨hx0, hx1⟩ := (H 0).fst_mem_Ioo_of_mem_jets hjet
  have hz : z ∈ Icc 0 (H 0).height :=
    hpz ▸ ⟨((H 0).height_circle_mem_Ioo c t).1.le, ((H 0).height_circle_mem_Ioo c t).2.le⟩
  rw [ncard_carrier_lt_eq _ hl hx1.le] at hcard
  have hj : ((H 0).circle c t, deriv ((H 0).circle c) t) ∈ (H 0).levelJets 0 (H 0).width z :=
    ⟨hjet, hpz, hx0, hx1⟩
  have hfin := hl.2.finite_levelJets
  obtain ⟨x, hx, hxp, hfree⟩ := exists_free_left hfin hx0 hx1.le
  obtain ⟨y, hy, hy1, hfree'⟩ := exists_free_right hfin hx0.le hx1
  have hclx : ∀ j ∈ (H 0).jets, j.1.2.2 = z → j.1.1 ≠ x :=
    fun j hj hjz e => hfree j hj hjz e.ge (e.trans_lt hxp)
  have hcly : ∀ j ∈ (H 0).jets, j.1.2.2 = z → j.1.1 ≠ y :=
    fun j hj hjz e => hfree' j hj hjz (hy.trans_eq e.symm) e.le
  obtain ⟨l₁, hl₁⟩ := hl.exists_restrict (u := 0) (v := x) le_rfl (hxp.trans hx1).le
    fun j hj hjz => ⟨(hl.1 j hj hjz).1, hclx j hj hjz⟩
  obtain ⟨l₂, hl₂⟩ := hl.exists_restrict (u := x) (v := y) hx.le hy1.le
    fun j hj hjz => ⟨hclx j hj hjz, hcly j hj hjz⟩
  have hleft : (H 0).levelJets 0 ((H 0).circle c t).1 z = (H 0).levelJets 0 x z := by
    ext q
    refine ⟨fun hq => ⟨hq.1, hq.2.1, hq.2.2.1, ?_⟩,
      fun hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hxp⟩⟩
    by_contra hge
    exact hfree q hq.1 hq.2.1 (not_lt.1 hge) hq.2.2.2
  have hlen₁ : l₁.length = i := by rw [← hl₁.2.ncard_levelJets, ← hleft, hcard]
  have hlen₂ : l₂.length = 1 := by
    have hone : (H 0).levelJets x y z = {((H 0).circle c t, deriv ((H 0).circle c) t)} := by
      refine eq_singleton_iff_unique_mem.2 ⟨⟨hjet, hpz, hxp, hy⟩, fun q hq => ?_⟩
      obtain ⟨js, hm, hpw, -⟩ := hl.2
      by_contra hne
      rcases lt_or_gt_of_ne (fst_ne_of_pairwise_fst_lt hpw ((hm q).2 ⟨hq.1, hq.2.1,
        hx.trans hq.2.2.1, hq.2.2.2.trans hy1⟩) ((hm _).2 hj) hne) with hlt | hgt
      · exact hfree q hq.1 hq.2.1 hq.2.2.1.le hlt
      · exact hfree' q hq.1 hq.2.1 hgt hq.2.2.2.le
    rw [← hl₂.2.ncard_levelJets, hone, ncard_singleton]
  -- the component still meets the level between `x` and `y`
  set g : ℝ × ℝ → ℝ := fun q => ((H q.1).circle c q.2).2.2 with hg
  have hgc : Continuous g := (hH.contDiff_circle c).continuous.snd.snd
  have hreg : (deriv ((H 0).circle c) t).2.2 ≠ 0 := by
    obtain ⟨js, hm, -, hr, -⟩ := hl.2
    exact hr _ ((hm _).2 hj)
  have hderiv : HasDerivAt (fun τ => g (0, τ)) (deriv ((H 0).circle c) t).2.2 t := by
    have h : HasDerivAt (fun τ => g (0, τ)) _ t :=
      (((H 0).contDiff_comp_height (Sum.inr c)).differentiable (by simp) t).hasDerivAt
    rwa [(H 0).deriv_comp_height] at h
  have hslope : ∀ᶠ τ in 𝓝[≠] t,
      0 < (deriv ((H 0).circle c) t).2.2 * slope (fun τ => g (0, τ)) t τ :=
    (tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.1 hderiv)).eventually
      (lt_mem_nhds (mul_self_pos.2 hreg))
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t),
      x < ((H q.1).circle c q.2).1 ∧ ((H q.1).circle c q.2).1 < y :=
    (hH.contDiff_circle c).continuous.fst.continuousAt.eventually_mem (Ioo_mem_nhds hxp hy)
  rw [nhds_prod_eq, eventually_prod_iff] at hnear
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hnear
  obtain ⟨r, hr, hrQ⟩ := Metric.eventually_nhds_iff.1 hQ
  obtain ⟨r', hr', hrS⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hslope)
  set δ := min r r' / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min hr hr')
  have hδr : δ < r ∧ δ < r' := ⟨by linarith [min_le_left r r'], by linarith [min_le_right r r']⟩
  have hopp : (g (0, t - δ) - z) * (g (0, t + δ) - z) < 0 := by
    have hgt : g (0, t) = z := hpz
    have h1 := hrS (y := t + δ) (by simpa [Real.dist_eq, abs_of_pos hδ0] using hδr.2)
      (fun e => hδ0.ne' (by simpa using e))
    have h2 := hrS (y := t - δ) (by simpa [Real.dist_eq, abs_of_pos hδ0] using hδr.2)
      (fun e => hδ0.ne' (by simpa using e))
    simp only [slope_def_field, add_sub_cancel_left, sub_sub_cancel_left, hgt, mul_div_assoc']
      at h1 h2
    rw [lt_div_iff₀ hδ0, zero_mul] at h1
    rw [div_neg, neg_pos, div_lt_iff₀ hδ0, zero_mul] at h2
    nlinarith [mul_self_pos.2 hreg, mul_neg_of_pos_of_neg h1 h2]
  have hopp' : ∀ᶠ v in 𝓝 0, (g (v, t - δ) - z) * (g (v, t + δ) - z) < 0 :=
    (((hgc.comp (Continuous.prodMk_left _)).sub continuous_const).mul
      ((hgc.comp (Continuous.prodMk_left _)).sub continuous_const)).continuousAt.eventually_mem
      (Iio_mem_nhds hopp)
  have hcross : ∀ᶠ v in 𝓝 0, ∃ τ, g (v, τ) = z ∧
      x < ((H v).circle c τ).1 ∧ ((H v).circle c τ).1 < y := by
    filter_upwards [hP, hopp'] with v hv hopp
    have hmem : z ∈ uIcc (g (v, t - δ)) (g (v, t + δ)) := by
      rcases mul_neg_iff.1 hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_uIcc
      (f := fun τ => g (v, τ)) (hgc.comp (Continuous.prodMk_right v)).continuousOn hmem
    rw [uIcc_of_le (by linarith)] at hτ
    exact ⟨τ, hgτ, hPQ hv (hrQ (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2, hδr.1]))⟩
  have hev₀ : ∀ᶠ v in 𝓝 (0 : ℝ), (H v).IsLevelWord 0 (H 0).width z l ∧
      (H v).IsLevelWord 0 x z l₁ ∧ (H v).IsLevelWord x y z l₂ := by
    have hpair : Tendsto (fun v : ℝ => (v, z)) (𝓝 0) (𝓝 (0, z)) :=
      (Continuous.prodMk_left z).tendsto 0
    filter_upwards [hpair.eventually (hl.eventually hH), hpair.eventually (hl₁.eventually hH),
      hpair.eventually (hl₂.eventually hH)] with v h h₁ h₂
    exact ⟨h hz, h₁ hz, h₂ hz⟩
  filter_upwards [hcross, hev₀] with v ⟨τ, hτz, hτx, hτy⟩ ⟨hlv, hl₁v, hl₂v⟩
  refine ⟨(H v).circle c τ, ⟨τ, rfl⟩, hτz, ?_⟩
  have hwv : (H v).width = (H 0).width := hH.width_eq v 0
  rw [ncard_carrier_lt_eq _ (hwv ▸ hlv) (by linarith [hwv])]
  obtain ⟨q₀, hq₀⟩ := ncard_eq_one.1 (hl₂v.2.ncard_levelJets.trans hlen₂)
  have hjτ : ((H v).circle c τ, deriv ((H v).circle c) τ) ∈ (H v).levelJets x y z :=
    ⟨Or.inr ⟨c, τ, rfl⟩, hτz, hτx, hτy⟩
  have hempty : (H v).levelJets x ((H v).circle c τ).1 z = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    have h3 : q ∈ (H v).levelJets x y z := ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hτy⟩
    rw [hq₀, mem_singleton_iff] at h3 hjτ
    exact hq.2.2.2.ne (by rw [h3, ← hjτ])
  rw [levelJets_eq_union hx.le hτx.le fun q hq hqz => (hl₁v.1 q hq hqz).2, hempty, union_empty,
    hl₁v.2.ncard_levelJets, hlen₁]

open SkeinStructure.LoopExpansion Kontsevich
open Kontsevich.Plat (IsPointAt)

/-- **States of one diagram, perturbed together.** Let tangles without arcs lie in one box, have
one shadow, be equal at the heights outside the band from `e₀` to `e₁`, and have the words
`wB b` in the band. They are isotopic, component by component, to tangles with one shadow in
this box that have the words `U ++ wB b ++ V`. At given heights of the band the moved reference
tangle keeps the regular levels, the places of the components on them and the word from `e₀`. -/
theorem exists_states_isMorseWord {k : ℕ} {B : Type*} [Finite B] (T : B → TangleB 0 k) (b₀ : B)
    {e₀ e₁ : ℝ} (he₀ : 0 < e₀) (he : e₀ < e₁) (he₁ : e₁ < (T b₀).height)
    (wB : B → List (Slab RibbonCat.sig))
    (hbox : ∀ b, (T b).width = (T b₀).width ∧ (T b).height = (T b₀).height)
    (hproj : ∀ b c t, proj ((T b).circle c t) = proj ((T b₀).circle c t))
    (hout : ∀ b c t, ((T b₀).circle c t).2.2 ∉ Ioo e₀ e₁ →
      (T b).circle c t = (T b₀).circle c t)
    (hband : ∀ b, (T b).IsWordIn 0 (T b₀).width e₀ e₁ [] (wB b))
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, z ∈ Icc e₀ e₁) :
    ∃ (T' : B → TangleB 0 k) (U V : List (Slab RibbonCat.sig)),
      (∀ b, (T' b).IsMorseWord (U ++ wB b ++ V)) ∧
      (∀ b, (T' b).width = (T b₀).width ∧ (T' b).height = (T b₀).height) ∧
      (∀ b c t, proj ((T' b).circle c t) = proj ((T' b₀).circle c t)) ∧
      (∀ b, (circleLink3 (T b)).IsotopicB (circleLink3 (T' b))) ∧
      ∀ z ∈ Z,
        (∀ l, (T b₀).IsLevelWord 0 (T b₀).width z l →
          (T' b₀).IsLevelWord 0 (T b₀).width z l ∧
            ∀ c i, IsPointAt (T b₀) z c i → IsPointAt (T' b₀) z c i) ∧
        ∀ W, (T b₀).IsWordIn 0 (T b₀).width e₀ z [] W →
          (T' b₀).IsWordIn 0 (T b₀).width 0 z [] (U ++ W) := by
  obtain ⟨G, hG, hG0, hmorse⟩ := exists_isSmoothFamily_isMorseWord (T b₀)
  set C := T b₀ with hC
  set d : B → Fin k → ℝ → ℝ := fun b c t => ((T b).circle c t).2.1 - (C.circle c t).2.1 with hd
  have hdsm : ∀ b c, ContDiff ℝ ∞ (d b c) := fun b c =>
    ((T b).circle_contDiff c).snd.fst.sub (C.circle_contDiff c).snd.fst
  have hdper : ∀ b c, Function.Periodic (d b c) 1 := fun b c t => by
    simp only [hd, (T b).circle_periodic c t, C.circle_periodic c t]
  have hd0 : ∀ b c t, (C.circle c t).2.2 ∉ Ioo e₀ e₁ → d b c t = 0 := fun b c t h => by
    simp only [hd, hout b c t h, sub_self]
  have hTd : ∀ b c t, (T b).circle c t = (G 0).circle c t + (0, d b c t, 0) := fun b c t => by
    have h := Prod.ext_iff.1 (hproj b c t)
    rw [hG0]
    exact Prod.ext (h.1.trans (add_zero _).symm)
      (Prod.ext (add_sub_cancel _ _).symm (h.2.trans (add_zero _).symm))
  choose H hH hH0 hHc using fun b => exists_isSmoothFamily_add_depth hG
    ((hbox b).1.trans (by rw [hG0])) ((hbox b).2.trans (by rw [hG0])) (hdsm b) (hdper b) (hTd b)
  have hHw : ∀ b v, (H b v).width = C.width := fun b v => by
    rw [(hH b).width_eq v 0, hH0, (hbox b).1]
  have hHh : ∀ b v, (H b v).height = C.height := fun b v => by
    rw [(hH b).height_eq v 0, hH0, (hbox b).2]
  -- the levels near the ends of the band are regular for all tangles near the given ones
  have hlev : ∀ z ∈ ({e₀, e₁} : Set ℝ), ∃ r > 0, ∀ v z', |v| < r → |z' - z| < r →
      ∀ b, ∃ l, (H b v).IsLevelWord 0 C.width z' l := by
    intro z hz
    have hzm : z ∈ Icc e₀ e₁ ∧ ∀ z' : ℝ, e₀ < z' ∧ z' < e₁ → z' ≠ z := by
      rcases hz with rfl | rfl
      · exact ⟨⟨le_rfl, he.le⟩, fun z' h => h.1.ne'⟩
      · exact ⟨⟨he.le, le_rfl⟩, fun z' h => h.2.ne⟩
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, z), ∀ b, ∃ l, (H b p.1).IsLevelWord 0 C.width p.2 l := by
      refine eventually_all.2 fun b => ?_
      obtain ⟨zs, ws, -, hzs, -, -, hreg⟩ := hband b
      obtain ⟨⟨l, hl⟩, -⟩ := hreg z hzm.1 fun hmem => hzm.2 z (hzs z hmem) rfl
      rw [← hH0 b] at hl
      have hin : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, z), p.2 ∈ Icc 0 (H b 0).height :=
        continuous_snd.continuousAt.eventually_mem
          (Icc_mem_nhds (he₀.trans_le hzm.1.1) (by rw [hHh]; exact hzm.1.2.trans_lt he₁))
      filter_upwards [hl.eventually (hH b), hin] with p hp hp'
      exact ⟨l, hp hp'⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨r, hr, fun v z' hv hz' => hball (y := (v, z')) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt hv hz')⟩
  obtain ⟨r₀, hr₀, hlev₀⟩ := hlev e₀ (Or.inl rfl)
  obtain ⟨r₁, hr₁, hlev₁⟩ := hlev e₁ (Or.inr rfl)
  obtain ⟨ε, hε, hεr₀, hεr₁, hεe₀, hεe₁⟩ :
      ∃ ε, 0 < ε ∧ ε < r₀ ∧ ε < r₁ ∧ ε < e₀ ∧ ε < C.height - e₁ := by
    obtain ⟨ε, hε, hlt⟩ := exists_between
      (lt_min (lt_min hr₀ hr₁) (lt_min he₀ (sub_pos.2 he₁)))
    simp only [lt_min_iff] at hlt
    exact ⟨ε, hε, hlt.1.1, hlt.1.2, hlt.2.1, hlt.2.2⟩
  -- the heights of the moved curves stay near the given ones
  have hheight : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ c t,
      |((G v).circle c t).2.2 - (C.circle c t).2.2| < ε := by
    have h : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
        dist ((G v).circle c t).2.2 ((G 0).circle c t).2.2 < ε := eventually_all.2 fun c =>
      Reidemeister.eventually_forall_dist_lt_of_isCompact
        (hG.contDiff_circle c).continuous.snd.snd isCompact_Icc 0 hε
    filter_upwards [h] with v hv c t
    obtain ⟨n, hn⟩ := exists_int_sub_mem_Icc t
    rw [← ((G v).circle_periodic c).sub_int_mul_eq n (x := t),
      ← (C.circle_periodic c).sub_int_mul_eq n (x := t), ← hG0, ← Real.dist_eq]
    exact hv c _ hn
  -- levels, places and words at the given heights
  have hpts : ∀ z ∈ Z, ∀ᶠ v in 𝓝 (0 : ℝ),
      (∀ l, C.IsLevelWord 0 C.width z l → (H b₀ v).IsLevelWord 0 C.width z l ∧
        ∀ c i, IsPointAt C z c i → IsPointAt (H b₀ v) z c i) ∧
      ∀ W, C.IsWordIn 0 C.width e₀ z [] W → (H b₀ v).IsWordIn 0 C.width e₀ z [] W := by
    intro z hz
    refine Eventually.and ?_ ?_
    · by_cases hex : ∃ l, C.IsLevelWord 0 C.width z l
      swap
      · exact Eventually.of_forall fun v l hl => absurd ⟨l, hl⟩ hex
      obtain ⟨l, hl⟩ := hex
      have hl0 : (H b₀ 0).IsLevelWord 0 C.width z l := by rw [hH0]; exact hl
      have hev : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ c, ∀ i ∈ Finset.range (l.length + 1),
          IsPointAt C z c i → IsPointAt (H b₀ v) z c i := by
        refine eventually_all.2 fun c => (Finset.eventually_all _).2 fun i _ => ?_
        by_cases hp : IsPointAt C z c i
        · exact (eventually_isPointAt (hH b₀) (z := z) (l := l) (by rw [hHw]; exact hl0)
            (by rw [hH0]; exact hp)).mono fun v hv _ => hv
        · exact Eventually.of_forall fun v h => absurd h hp
      have hlv := (Continuous.prodMk_left z).tendsto (0 : ℝ) |>.eventually (hl0.eventually (hH b₀))
      filter_upwards [hev, hlv] with v hv hlv l' hl'
      rw [hl'.unique hl]
      refine ⟨hlv ⟨he₀.le.trans (hZ z hz).1, by rw [hHh]; exact (hZ z hz).2.trans he₁.le⟩,
        fun c i hi => hv c i (Finset.mem_range.2 (Nat.lt_succ_of_le ?_)) hi⟩
      obtain ⟨p, ⟨t, rfl⟩, -, hcard⟩ := hi
      have hx : (C.circle c t).1 ≤ C.width := (C.circle_mem_openBox c t).2.1.le
      rw [← hcard, ncard_carrier_lt_eq C hl hx, ← hl.2.ncard_levelJets]
      exact ncard_le_ncard (fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans_le hx⟩)
        hl.2.finite_levelJets
    · by_cases hex : ∃ W, C.IsWordIn 0 C.width e₀ z [] W
      swap
      · exact Eventually.of_forall fun v W hW => absurd ⟨W, hW⟩ hex
      obtain ⟨W, hW⟩ := hex
      rw [show C = H b₀ 0 from (hH0 b₀).symm] at hW
      filter_upwards [hW.eventually (hH b₀) (hZ z hz).1 he₀.le
        (by rw [hHh]; exact (hZ z hz).2.trans he₁.le)] with v hv W' hW'
      rw [hH0 b₀] at hW
      rw [hH0 b₀] at hv
      exact hW'.unique hW ▸ hv
  -- the time
  have hband' : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ b, (H b v).IsWordIn 0 C.width e₀ e₁ [] (wB b) :=
    eventually_all.2 fun b => ((hH0 b).symm ▸ hband b).eventually (hH b) he.le he₀.le
      (by rw [hHh]; exact he₁.le)
  obtain ⟨e, hepos, hsmall⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 hHc).and (hband'.and (hheight.and
      (((Finset.eventually_all Z).2 hpts)))))
  obtain ⟨u, hu, wG, hwG⟩ := hmorse (min e (min r₀ r₁)) (by positivity)
  simp only [lt_min_iff, mem_Ioo] at hu
  have hu' : |u| = u := abs_of_pos hu.1
  obtain ⟨hcirc, hword, hclose, hat⟩ := hsmall (y := u)
    (by rw [Real.dist_eq, sub_zero, hu']; exact hu.2.1)
  have hGH : G u = H b₀ u := ext_of (by rw [hHw, hG.width_eq u 0, hG0])
    (by rw [hHh, hG.height_eq u 0, hG0]) (fun i => i.elim0) fun c t => by
      rw [hcirc b₀ c t, show d b₀ c t = 0 from sub_self _]
      exact (add_zero _).symm
  rw [hGH, IsMorseWord, hHw, hHh] at hwG
  -- the margins of the band
  have hlow : ∀ b, (H b u).IsWordIn 0 C.width (e₀ - ε) e₀ [] [] := fun b =>
    isWordIn_nil fun z hz => ⟨hlev₀ u z (hu'.symm ▸ hu.2.2.1)
      (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]) b, by simp⟩
  have hhigh : ∀ b, (H b u).IsWordIn 0 C.width e₁ (e₁ + ε) [] [] := fun b =>
    isWordIn_nil fun z hz => ⟨hlev₁ u z (hu'.symm ▸ hu.2.2.2)
      (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]) b, by simp⟩
  obtain ⟨l₀, hl₀⟩ := hlev₀ u (e₀ - ε) (hu'.symm ▸ hu.2.2.1)
    (by rw [abs_lt]; constructor <;> linarith) b₀
  obtain ⟨l₁, hl₁⟩ := hlev₁ u (e₁ + ε) (hu'.symm ▸ hu.2.2.2)
    (by rw [abs_lt]; constructor <;> linarith) b₀
  obtain ⟨U, rest, -, hU, hrest⟩ :=
    hwG.exists_split (by linarith) (by linarith) hl₀ (by simp)
  obtain ⟨mid, V, -, -, hV⟩ := hrest.exists_split (by linarith) (by linarith) hl₁ (by simp)
  -- outside the band all the moved tangles are the same
  have htransfer : ∀ b {z₀ z₁ : ℝ} {w : List (Slab RibbonCat.sig)}, 0 ≤ z₀ → z₁ ≤ C.height →
      (z₁ ≤ e₀ - ε ∨ e₁ + ε ≤ z₀) → (H b₀ u).IsWordIn 0 C.width z₀ z₁ [] w →
      (H b u).IsWordIn 0 C.width z₀ z₁ [] w := by
    intro b z₀ z₁ w h0 h1 hside hw
    have hc : ∀ p v : ℝ × ℝ × ℝ, z₀ ≤ p.2.2 → p.2.2 ≤ z₁ →
        ((p, v) ∈ (H b₀ u).orientedCarrier ↔ (p + (0, 0, 0), v) ∈ (H b u).orientedCarrier) := by
      intro p v hp0 hp1
      rw [show p + (0, 0, 0) = p from add_zero p]
      refine mem_orientedCarrier_iff_of_eventuallyEq (fun c t => ?_) (fun c t ht => ?_) hp0 hp1
      · rw [← hGH, hcirc b c t]
        exact add_zero _
      · rw [← hGH] at ht ⊢
        have hnot : ∀ᶠ τ in 𝓝 t, (C.circle c τ).2.2 ∉ Icc e₀ e₁ := by
          refine (C.circle_contDiff c).continuous.snd.snd.continuousAt.eventually_mem
            (isClosed_Icc.isOpen_compl.mem_nhds fun hmem => ?_)
          have := abs_lt.1 (hclose c t)
          rcases hside with h | h <;> linarith [hmem.1, hmem.2, ht.1, ht.2]
        filter_upwards [hnot] with τ hτ
        rw [hcirc b c τ, hd0 b c τ fun h => hτ ⟨h.1.le, h.2.le⟩]
        exact (add_zero _).symm
    have h := hw.of_orientedCarrier (d := 0) h0 (by rw [hHh]; exact h1) hc
    rwa [add_zero, add_zero] at h
  refine ⟨fun b => H b u, U, V, fun b => ?_, fun b => ⟨hHw b u, hHh b u⟩, fun b c t => ?_,
    fun b => ?_, fun z hz => ⟨(hat z hz).1, fun W hW => ?_⟩⟩
  · rw [IsMorseWord, hHw, hHh]
    have hU' := (htransfer b le_rfl (by linarith) (Or.inl le_rfl) hU).append (by linarith)
      (by linarith) (hlow b)
    have hV' := (hhigh b).append (by linarith) (by linarith)
      (htransfer b (by linarith) le_rfl (Or.inr le_rfl) hV)
    have h := (hU'.append (by linarith) (by linarith) (hword b)).append (by linarith)
      (by linarith) hV'
    simpa using h
  · show proj ((H b u).circle c t) = proj ((H b₀ u).circle c t)
    rw [hcirc b c t, ← hGH]
    simp [proj]
  · have hF := (hH b).comp (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun s : ℝ => u * s)
    have h := hF.isotopic_circleLink.map ofBoxSpace ofBoxSpace.contDiff.contMDiff
      ofBoxSpace_injective fun x => by
        rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]
        exact ofBoxSpace_injective
    simp only [mul_zero, mul_one, hH0] at h
    exact h
  · have h := (hU.append (by linarith) (by linarith) (hlow b₀)).append he₀.le (hZ z hz).1
      ((hat z hz).2 W hW)
    simpa using h

end SkeinStructure.NullType
