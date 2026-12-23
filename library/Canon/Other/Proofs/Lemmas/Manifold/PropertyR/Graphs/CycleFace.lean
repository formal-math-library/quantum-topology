import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.CycleDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.CycleRegion
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Drawing

/-!
# The face of a Scharlemann cycle as a cycle disc

In the drawing on a good level the corner after a label is, in the meridian disc at a point of the
knot, the sector between two neighbouring marks. So the face of a Scharlemann cycle gives a disc
from which the plane of the cycle is made.

## Main results

* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.nonempty_cycleDisc`
-/

noncomputable section

open Set Metric Filter Function Complex
open scoped Topology Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere.GoodLevel.Drawing

variable {K : Knot} {S : SurgerySphere K} {L : S.GoodLevel} (D : L.Drawing)

theorem knotPoint_injective : Injective D.knotPoint := fun _ _ h =>
  D.points_gaps.bijOn.injOn (mem_univ _) (mem_univ _) h

theorem exists_knotPoint_eq {z : Circle} (hz : z ∈ L.points) : ∃ j, D.knotPoint j = z :=
  (D.points_gaps.bijOn.surjOn hz).imp fun _ h => h.2

/-- A neighbouring mark is another one. -/
theorem markStop_lt (hm : 1 < S.marks.card) (i : ZMod S.marks.card) :
    D.markStop i < D.markAngle i + 2 * π := by
  have : Fact (1 < S.marks.card) := ⟨hm⟩
  refine lt_of_le_of_ne (D.marks_gaps.start_lt i).2 fun h => ?_
  have h1 : Circle.exp (D.markAngle (i + 1)) = Circle.exp (D.markAngle i) := by
    rw [← D.marks_gaps.exp_stop, h, Circle.exp_add, Circle.exp_two_pi, mul_one]
  exact one_ne_zero (α := ZMod S.marks.card)
    (add_eq_left.1 (D.marks_gaps.bijOn.injOn (mem_univ _) (mem_univ _) h1))

/-- The angle of a corner in the drawing on the level. -/
theorem gap_pointDraw (hm : 1 < S.marks.card) (j : ZMod L.points.card) (i : ZMod S.marks.card) :
    D.pointDraw.gap (D.pointMap.after.symm (j, i)) = D.markStop i - D.markAngle i := by
  set c := D.pointMap.after.symm (j, i)
  have hlt := D.markStop_lt hm i
  have hgt := (D.marks_gaps.start_lt i).1
  obtain ⟨hg0, hg1⟩ := D.pointDraw.gap_mem c
  have key : Circle.exp (D.pointDraw.gap c) = Circle.exp (D.markStop i - D.markAngle i) := by
    have hrot := D.pointDraw.point_rotation c
    rw [D.rotation_pointDraw, D.point_pointDraw, D.point_pointDraw] at hrot
    apply Subtype.ext
    simp only [Circle.coe_exp] at hrot ⊢
    cases hs : D.pointSide j with
    | true =>
      have hc : c = (j, i) := by simp [c, LabelledGraph.after, hs]
      simp only [hc, hs, if_true, mirror_true] at hrot
      rw [← Circle.coe_exp, ← D.marks_gaps.exp_stop, Circle.coe_exp] at hrot
      rw [ofReal_sub, sub_mul, exp_sub, eq_div_iff (exp_ne_zero _)]
      rw [hc]; exact hrot.symm
    | false =>
      have hc : c = (j, i + 1) := by simp [c, LabelledGraph.after, hs]
      simp only [hc, hs, Bool.false_eq_true, if_false, add_sub_cancel_right, mirror_false,
        ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg] at hrot
      conv at hrot => rhs; rw [← Circle.coe_exp (D.markAngle (i + 1)),
        ← D.marks_gaps.exp_stop, Circle.coe_exp]
      rw [ofReal_sub, sub_mul, exp_sub, eq_div_iff (exp_ne_zero _), hc]
      field_simp at hrot
      linear_combination (norm := ring_nf) -hrot
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 key
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h2 : -1 < (n : ℝ) := by nlinarith [Real.pi_pos]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  simpa [hn0] using hn

/-- The ray at an angle after a dart, in the coordinate of the tube. -/
theorem mirror_ray (j : ZMod L.points.card) (i : ZMod S.marks.card)
    (r φ : ℝ) : ∃ θ, θ = (if D.pointSide j then D.markAngle i + φ else D.markStop i - φ) ∧
      mirror (D.pointSide j) ((r : ℂ) * (exp ((φ : ℝ) * I) *
        D.pointDraw.point (D.pointMap.after.symm (j, i)))) = (r : ℂ) * Circle.exp θ := by
  refine ⟨_, rfl, ?_⟩
  rw [D.point_pointDraw]
  cases hs : D.pointSide j with
  | true => simp [LabelledGraph.after, hs, mul_comm]
  | false =>
    simp only [LabelledGraph.after, Equiv.coe_fn_symm_mk, pointMap_sign, hs, Bool.false_eq_true,
      if_false, mirror_false, map_mul, conj_ofReal, Complex.conj_conj, ← D.marks_gaps.exp_stop]
    simp [← exp_conj, exp_neg, div_eq_mul_inv, mul_comm]

/-- The wedge of a corner is the sector between the two marks. -/
theorem mirror_wedge (hm : 1 < S.marks.card) (j : ZMod L.points.card) (i : ZMod S.marks.card)
    (u : ℂ) : mirror (D.pointSide j) u ∈ D.pointDraw.wedge (D.pointMap.after.symm (j, i)) ↔
      1 < ‖u‖ ∧ ‖u‖ < 2 ∧ u ∈ sector (D.markAngle i) (D.markStop i) := by
  have hg := D.gap_pointDraw hm j i
  constructor
  · rintro ⟨⟨r, φ⟩, ⟨⟨hr1, hr2⟩, hφ1, hφ2⟩, he⟩
    obtain ⟨θ, hθ, hu⟩ := D.mirror_ray j i r φ
    rw [show ((r : ℂ) * (exp ((φ : ℝ) * I) * _)) = _ from he, mirror_mirror] at hu
    have hn : ‖u‖ = r := by
      rw [hu, norm_ofReal_mul_exp (by linarith)]
    rw [hn]
    refine ⟨hr1, hr2, (r, θ), ⟨show (0 : ℝ) < r by linarith, ?_⟩, hu.symm⟩
    rw [hg] at hφ2
    show θ ∈ _
    subst hθ
    split_ifs <;> constructor <;> linarith
  · rintro ⟨h1, h2, ⟨r, θ⟩, ⟨hr, hθ1, hθ2⟩, rfl⟩
    replace hr : (0 : ℝ) < r := hr
    simp only [norm_ofReal_mul_exp hr.le] at h1 h2
    set φ := if D.pointSide j then θ - D.markAngle i else D.markStop i - θ with hφ
    obtain ⟨θ', hθ', hu⟩ := D.mirror_ray j i r φ
    have : θ' = θ := by rw [hθ', hφ]; split_ifs <;> ring
    rw [this] at hu
    refine ⟨(r, φ), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
    · rw [hg]; simp only [hφ]; split_ifs <;> constructor <;> linarith
    · show (r : ℂ) * _ = mirror _ ((r : ℂ) * Circle.exp θ)
      rw [← hu, mirror_mirror]

/-- The levels of the collar near a crossing of the knot follow the sign of the crossing. -/
theorem eventually_side (j : ZMod L.points.card) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, L.collar q = S.tube (D.knotPoint j * Circle.exp t, 0) →
      if 0 < deriv (fun t => L.side (S.tube (D.knotPoint j * Circle.exp t, 0))) 0
      then (0 ≤ q.2 ↔ 0 ≤ t) else (q.2 ≤ 0 ↔ 0 ≤ t) := by
  set F := fun t => L.side (S.tube (D.knotPoint j * Circle.exp t, 0))
  have hF0 : F 0 = 0 := by
    simp only [F, Circle.exp_zero, mul_one]
    exact (L.tube_mem_iff _ 0 (by simp)).2 (D.knotPoint_mem j)
  have hne : deriv F 0 ≠ 0 := L.crossing _ (D.knotPoint_mem j)
  have hslope := (differentiableAt_of_deriv_ne_zero hne).hasDerivAt.tendsto_slope
  have hsign : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < deriv F 0 * (F t / t) := by
    refine eventually_nhdsWithin_iff.1 (((tendsto_const_nhds (x := deriv F 0)).mul
      hslope).eventually (lt_mem_nhds (mul_self_pos.2 hne)) |>.mono fun t ht => ?_)
    simpa [slope_def_field, hF0] using ht
  filter_upwards [hsign] with t ht q hq
  have hq0 : F t = 0 ↔ q.2 = 0 := by
    simp only [F, ← hq, L.side_eq_zero_iff]
    exact ⟨fun ⟨y, hy⟩ => by rw [← L.collar_isOpenEmbedding.injective hy],
      fun h => ⟨q.1, congrArg L.collar (Prod.ext rfl h.symm)⟩⟩
  have hqp : 0 < F t ↔ 0 < q.2 := by
    simp only [F, ← hq]; exact L.side_collar_pos q.1 q.2
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [hq0.1 hF0]
  have hFt : F t ≠ 0 := fun h => by simpa [h] using ht ht0
  have hqne : q.2 ≠ 0 := mt hq0.2 hFt
  replace ht := ht ht0
  rw [show deriv F 0 * (F t / t) = deriv F 0 * F t / t by ring] at ht
  rcases (div_pos_iff.1 ht) with ⟨h, h'⟩ | ⟨h, h'⟩
  · split_ifs with hd
    · exact iff_of_true (hqp.1 (pos_of_mul_pos_right h hd.le)).le h'.le
    · refine iff_of_true (not_lt.1 fun hq' => ?_) h'.le
      nlinarith [hqp.2 hq', lt_of_le_of_ne (not_lt.1 hd) hne]
  · split_ifs with hd
    · refine iff_of_false (fun hq' => ?_) (not_le.2 h')
      nlinarith [hqp.2 (hq'.lt_of_ne' hqne)]
    · refine iff_of_false (fun hq' => ?_) (not_le.2 h')
      have : F t < 0 := lt_of_le_of_ne (not_lt.1 fun h0 => absurd (hqp.1 h0) (not_lt.2 hq')) hFt
      nlinarith [lt_of_le_of_ne (not_lt.1 hd) hne]

/-- **The disc of a Scharlemann cycle** in the drawing on the level. -/
theorem nonempty_cycleDisc (hm : 1 < S.marks.card) {p : ℕ} [NeZero p] (hp : 1 < p)
    {v : ZMod p → ZMod L.points.card} {i : ZMod S.marks.card} (hv : Injective v)
    (hsign : ∀ k, D.pointSide (v k) = D.pointSide (v 0))
    (hedge : ∀ k, D.pointMap.edge (v k, i + 1) = (v (k + 1), i))
    (hface : ∀ c, D.pointDraw.cornerRegion D.pointMap c =
      D.pointDraw.cornerRegion D.pointMap (v 0, i) ↔ ∃ k, c = (v k, i)) :
    Nonempty (S.CycleDisc L.collar) := by
  classical
  have : NeZero S.marks.card := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  have : NeZero L.points.card := ⟨(Finset.card_pos.2 L.points_nonempty).ne'⟩
  set G := D.pointDraw
  obtain ⟨g, hgc, hgi, hball, hsphere, hang⟩ := G.exists_disc_of_cycle D.base_pointDraw
    (fun _ => rfl) D.before_rotation_pointDraw hm hv hsign hedge hface
  have hR : g '' ball 0 1 ⊆ G.carrierᶜ :=
    hball ▸ connectedComponentIn_subset _ _
  have htube : ∀ j w, ‖w‖ < 1 →
      L.collar (G.chart j (mirror (D.pointSide j) (2 * w)), 0) = S.tube (D.knotPoint j, w) :=
    fun j w hw => by
      rw [D.collar_pointDraw j _ (by simp; linarith), mul_div_cancel_left₀ w two_ne_zero]
      rfl
  have htwo : ∀ {j u} (w : ℂ), ‖w‖ < 1 → L.collar (u, 0) = S.tube (D.knotPoint j, w) →
      u = G.chart j (mirror (D.pointSide j) (2 * w)) := fun w hw h =>
    congrArg Prod.fst (L.collar_isOpenEmbedding.injective (h.trans (htube _ w hw).symm))
  have hlevel : ∀ z w, ‖w‖ < 1 → S.tube (z, w) ∈ range (fun x => L.collar (x, 0)) →
      z ∈ L.points := fun z w hw h =>
    (L.tube_mem_iff z w hw.le).1 ((L.side_eq_zero_iff _).2 h)
  let next : Circle → Circle := fun z =>
    if h : ∃ k, D.knotPoint (v k) = z then D.knotPoint (v (h.choose + 1)) else z
  have hkv : Injective fun k => D.knotPoint (v k) := D.knotPoint_injective.comp hv
  have next_eq : ∀ k, next (D.knotPoint (v k)) = D.knotPoint (v (k + 1)) := fun k => by
    have h : ∃ l, D.knotPoint (v l) = D.knotPoint (v k) := ⟨k, rfl⟩
    simp only [next, dif_pos h]
    rw [hkv h.choose_spec]
  have harcs : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, L.collar (G.arc (v k, i + 1) t, 0) ∈ S.planar :=
    fun k t ht => D.arc_mem_planar _ t ht
  let corners : Finset Circle := Finset.univ.image fun k => D.knotPoint (v k)
  refine ⟨{
    lo := D.markAngle i
    hi := D.markStop i
    lo_lt_hi := (D.marks_gaps.start_lt i).1
    hi_lt := D.markStop_lt hm i
    lo_mem := D.marks_gaps.bijOn.mapsTo (mem_univ i)
    hi_mem := D.marks_gaps.exp_stop i ▸ D.marks_gaps.bijOn.mapsTo (mem_univ _)
    gap := D.marks_gaps.free i
    corners := corners
    one_lt_card := by
      rw [Finset.card_image_of_injective _ hkv, Finset.card_univ, ZMod.card]; exact hp
    level := L.points
    tube_mem_level := hlevel
    tube_mem := ?_
    disc := g
    continuousOn_disc := hgc
    injOn_disc := hgi
    disc_tube := ?_
    tube_disc := ?_
    disc_rim := ?_
    disc_circles := ?_
    side := ?_
    next := next
    next_mem := ?_
    next_ne := ?_
    edge := ?_ }⟩
  · intro z hz w hw
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    exact (L.side_eq_zero_iff _).1 ((L.tube_mem_iff _ w hw).2 (D.knotPoint_mem _))
  · intro x hx z w hw he
    obtain ⟨j, rfl⟩ := D.exists_knotPoint_eq (hlevel z w hw ⟨_, he⟩)
    have hgx := htwo w hw he
    set u := mirror (D.pointSide j) (2 * w)
    have hu2 : u ∈ ball (0 : ℂ) 2 := by simp [u]; linarith
    have hoff : G.chart j u ∉ G.carrier := hgx ▸ hR (mem_image_of_mem g hx)
    have hu1 : 1 < ‖u‖ := by
      by_contra! hle
      exact hoff (Or.inl (mem_iUnion.2 ⟨j, u, mem_closedBall_zero_iff.2 hle, rfl⟩))
    obtain ⟨e, hej, hue⟩ := G.exists_mem_wedge ⟨(j, 0), D.base_pointDraw _⟩ hu2 hu1
      fun e he' hue => hoff <| Or.inr ((G.chart_mem_arcs j u hu2).2
        ⟨e, ‖u‖, he', ⟨hu1.le, mem_ball_zero_iff.1 hu2⟩, hue⟩)
    subst hej
    have hsec : G.sector e = G.cornerRegion D.pointMap (v 0, i) := by
      have h1 := G.chart_wedge_subset_sector e (mem_image_of_mem _ hue)
      have h2 : G.chart (G.base e) u ∈ G.sector (D.pointMap.after.symm (v 0, i)) :=
        hgx ▸ hball.subset (mem_image_of_mem g hx)
      exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    obtain ⟨k, hk⟩ := (hface (D.pointMap.after e)).1
      (Subtype.ext ((G.cornerRegion_after e).trans hsec))
    obtain rfl : e = D.pointMap.after.symm (v k, i) := by rw [← hk, Equiv.symm_apply_apply]
    have hj : G.base (D.pointMap.after.symm (v k, i)) = v k := D.base_pointDraw _
    refine ⟨Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [hj]⟩, ?_⟩
    simp only [u, hj] at hue
    obtain ⟨h1, -, ⟨r, θ⟩, ⟨hr, hθ⟩, h⟩ := (D.mirror_wedge hm (v k) i (2 * w)).1 hue
    refine ⟨⟨(r / 2, θ), ⟨show (0 : ℝ) < r / 2 from half_pos hr, hθ⟩, ?_⟩, by simp at h1; linarith⟩
    simp only [Circle.coe_exp] at h ⊢
    push_cast
    linear_combination h / 2
  · intro z hz w hws hw1 hw2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    have hmem := (D.mirror_wedge hm (v k) i (2 * w)).2 ⟨by simp; linarith, by simp; linarith, by
      obtain ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩ := hws
      exact ⟨(2 * r, θ), ⟨show (0 : ℝ) < 2 * r from mul_pos two_pos hr, hθ⟩, by push_cast; ring⟩⟩
    have h := G.chart_wedge_subset_sector _ (mem_image_of_mem _ hmem)
    have hj : G.base (D.pointMap.after.symm (v k, i)) = v k := D.base_pointDraw _
    have hsec : G.sector (D.pointMap.after.symm (v k, i)) = g '' ball 0 1 :=
      (congrArg Subtype.val ((hface (v k, i)).2 ⟨k, rfl⟩)).trans hball.symm
    rw [hsec, hj] at h
    obtain ⟨x, hx, hxe⟩ := h
    exact ⟨x, hx, by show L.collar (g x, 0) = _; rw [hxe, htube _ w hw2]⟩
  · intro x hx
    have h := hsphere.subset (mem_image_of_mem g hx)
    obtain ⟨k, ⟨t, ht, h⟩ | ⟨φ, hφ, h⟩⟩ := mem_iUnion.1 h
    · exact Or.inl (h ▸ harcs k t ht)
    refine Or.inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k),
      mirror (D.pointSide (v k)) (exp ((φ : ℝ) * I) *
        G.point (D.pointMap.after.symm (v k, i))) / 2, ?_, ?_⟩
    · simp [G.norm_point, norm_exp_ofReal_mul_I]; norm_num
    · rw [← htube _ _ (by simp [G.norm_point, norm_exp_ofReal_mul_I]; norm_num), ← h,
        mul_div_cancel₀ _ two_ne_zero, mirror_mirror, SphereGraph.cornerPoint, D.base_pointDraw]
      rfl
  · intro x hx hcl
    have hC := D.isClosed_pointCircles
    obtain ⟨F, hF, hFeq⟩ := continuousOn_iff_isClosed.1 hgc _ hC
    have hsub : ball 0 1 ∩ (fun y => L.collar (g y, 0)) ⁻¹' S.planar ⊆ F ∩ closedBall 0 1 :=
      fun y hy => hFeq ▸ ⟨⟨hy.2, hR (mem_image_of_mem g hy.1)⟩, ball_subset_closedBall hy.1⟩
    have h := hFeq.symm ▸ closure_minimal hsub (hF.inter isClosed_closedBall) hcl
    refine h.1.2 ?_
    obtain ⟨k, hk | ⟨φ, -, hk⟩⟩ := mem_iUnion.1 (hsphere.subset (mem_image_of_mem g hx))
    · exact Or.inr (subset_iUnion (fun d => G.arc d '' Icc 0 1) _ hk)
    · exact hk ▸ Or.inl (mem_iUnion.2 ⟨_, G.cornerPoint_mem_disc _ φ⟩)
  · have hd : ∀ k, (0 < deriv (fun t => L.side (S.tube (D.knotPoint (v k) * Circle.exp t, 0))) 0 ↔
        0 < deriv (fun t => L.side (S.tube (D.knotPoint (v 0) * Circle.exp t, 0))) 0) :=
      fun k => (D.pointSide_eq_iff _ _).1 (hsign k)
    by_cases h0 : 0 < deriv (fun t => L.side (S.tube (D.knotPoint (v 0) * Circle.exp t, 0))) 0
    · refine Or.inl fun z hz => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      filter_upwards [D.eventually_side (v k)] with t ht q hq
      simpa [if_pos ((hd k).2 h0)] using ht q hq
    · refine Or.inr fun z hz => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      filter_upwards [D.eventually_side (v k)] with t ht q hq
      simpa [if_neg (mt (hd k).1 h0)] using ht q hq
  · intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    rw [next_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro z hz h
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    rw [next_eq] at h
    exact one_ne_zero (α := ZMod p) (add_eq_left.1 (hkv h))
  · intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨α, β, hα, hβ, hI⟩ := hang k
    have hend : ∀ j l, L.collar (G.chart j (G.point (j, l)), 0) =
        S.tube (D.knotPoint j, ((1 / 2 : ℝ) : ℂ) * Circle.exp (D.markAngle l)) := fun j l => by
      rw [D.point_pointDraw, D.collar_pointDraw j _ (by simp)]
      show S.tube _ = _
      rw [show ((1 / 2 : ℝ) : ℂ) * Circle.exp (D.markAngle l) =
        (Circle.exp (D.markAngle l) : ℂ) / 2 by push_cast; ring]
      rfl
    refine ⟨α, β, ?_, ?_, fun t ht => ?_⟩
    · rw [hα, G.arc_zero, D.base_pointDraw, hend, D.marks_gaps.exp_stop]
    · rw [hβ, G.arc_one, D.base_pointDraw, show G.flip (v k, i + 1) = (v (k + 1), i) from hedge k,
        hend, next_eq]
    · obtain ⟨s, hs, he⟩ := hI t ht
      exact he ▸ harcs k s hs

end Canon.PropertyR.SurgerySphere.GoodLevel.Drawing

end
