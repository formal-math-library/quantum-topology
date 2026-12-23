import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LiftBand
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LeafModelMove

/-!
# Surgery on the model at a band

In the heights of the tree the legs of a band are steep parallel segments in two windows beside
the middle of the disc. They may be pushed upright without meeting the cores, then surgery on the
model is a move of the arcs, and the legs are let back.

## Main results

* `Canon.Clasper.BandShape.sameType_insert`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point shadow chartArcs toSlab ofSlab slabConj SameType IsArcs)
open RouteData (leafPoint leafPoint_im_mem)
open Real (smoothTransition)

namespace LeafModel

variable {M : LeafModel}

theorem lo_lt_hi (M : LeafModel) : M.lo < M.hi := by
  linarith [M.lo_lt, M.lt_hi, M.delta_mem.1]

/-- The move of a point is injective. -/
theorem eq_of_moved_eq {c : ℂ → ℝ → V} {q q' : ℂ} {u u' : ℝ}
    (e : M.moved c q u = M.moved c q' u') : c q u = c q' u' := by
  have hC := M.supportedIn.mono (sdiff_subset (s := M.C))
  simp only [moved] at e
  split_ifs at e with h h' h'
  · obtain ⟨e1, e2⟩ := PlaneMotion.point_inj.1 e
    rw [e2] at e1
    rw [← PlaneMotion.point_shadow (c q u), ← PlaneMotion.point_shadow (c q' u'),
      M.F.injective _ e1, e2]
  · refine absurd ?_ h'
    rw [← e]
    exact ⟨by simpa using hC.mem _ h.1, by simpa using h.2⟩
  · refine absurd ?_ h
    rw [e]
    exact ⟨by simpa using hC.mem _ h'.1, by simpa using h'.2⟩
  · exact e

theorem moved_apply_two (c : ℂ → ℝ → V) (q : ℂ) (u : ℝ) : M.moved c q u 2 = c q u 2 := by
  simp only [moved]
  split_ifs <;> simp

theorem shadow_moved_mem {C' : Set ℂ} (hC' : M.C ⊆ C') {c : ℂ → ℝ → V} {q : ℂ} {u : ℝ}
    (h : shadow (c q u) ∈ C') : shadow (M.moved c q u) ∈ C' := by
  simp only [moved]
  split_ifs with h'
  · exact hC' (by simpa using (M.supportedIn.mono sdiff_subset).mem _ h'.1)
  · exact h

end LeafModel

namespace BandShape

variable {M : LeafModel} {D : RouteData M} (B : BandShape D)

/-- The height of the crossing of the line over `a` at the abscissa `x`. -/
def height (a x : ℝ) : ℝ := D.route.level a + D.route.psi x - B.dip x

/-- A margin round the heights of the tree within which the bundle stays in the two windows. -/
structure IsMargin (ε : ℝ) : Prop where
  pos : 0 < ε
  lt_one : ε < 1
  le_slope : ε ≤ B.slope / 40
  add_hi_lt : M.hi + ε < D.route.top
  window : ∀ a ∈ D.route.I, ∀ x ∈ Icc (-2 : ℝ) 2, B.height a x ∈ Ioo (M.lo - ε) (M.hi + ε) →
    |x + 3 / 10| < 3 / 20 ∨ |x - 6 / 5| < 3 / 20

theorem contDiff_height (a : ℝ) : ContDiff ℝ ∞ (B.height a) :=
  (contDiff_const.add D.route.contDiff_psi).sub B.contDiff_dip

theorem exists_isMargin : ∃ ε, B.IsMargin ε := by
  set K : Set ℝ :=
    Icc (-2 : ℝ) 2 \ ({x | |x + 3 / 10| < 3 / 20} ∪ {x | |x - 6 / 5| < 3 / 20})
  have hK : IsCompact K := isCompact_Icc.diff
    ((isOpen_lt (continuous_id.add continuous_const).abs continuous_const).union
      (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const))
  set Z : Set ℝ := ⋃ a ∈ D.route.I, B.height a '' K
  have hZ : IsClosed Z :=
    (D.finite_I.isCompact_biUnion fun a _ => hK.image (B.contDiff_height a).continuous).isClosed
  have hlh := M.lo_lt_hi
  have hnot : ∀ w ∈ Icc M.lo M.hi, w ∉ Z := fun w hw hm => by
    obtain ⟨a, ha, x, ⟨hx, hxn⟩, rfl⟩ := mem_iUnion₂.1 hm
    rcases B.legs a ha x hx hw with ⟨h, -⟩ | ⟨h, -⟩
    · exact hxn (.inl (show |x + 3 / 10| < 3 / 20 by linarith))
    · exact hxn (.inr (show |x - 6 / 5| < 3 / 20 by linarith))
  obtain ⟨r, hr, hlo⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl M.lo (hnot _ ⟨le_rfl, hlh.le⟩)
  obtain ⟨r', hr', hhi⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl M.hi (hnot _ ⟨hlh.le, le_rfl⟩)
  have hs := B.slope_pos
  have ht := sub_pos.2 D.hi_lt_top
  set ε := min (min r r') (min (B.slope / 40) (min (1 / 2) ((D.route.top - M.hi) / 2)))
  have h1 : ε ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε ≤ r' := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε ≤ B.slope / 40 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : ε ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h5 : ε ≤ (D.route.top - M.hi) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε : 0 < ε :=
    lt_min (lt_min hr hr') (lt_min (by linarith) (lt_min (by norm_num) (by linarith)))
  refine ⟨ε, hε, by linarith, h3, by linarith, fun a ha x hx hz => ?_⟩
  by_contra hn
  have hmem : B.height a x ∈ Z := mem_biUnion ha ⟨x, ⟨hx, hn⟩, rfl⟩
  by_cases hin : B.height a x ∈ Icc M.lo M.hi
  · exact hnot _ hin hmem
  · rcases not_and_or.1 hin with h | h <;> rw [not_le] at h
    · refine hlo ?_ hmem
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1]
    · refine hhi ?_ hmem
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.2]

/-- A leg reaches every height of the tree, on either side. -/
theorem exists_leg {a : ℝ} (ha : a ∈ D.route.I) {w : ℝ} (hw : w ∈ Icc M.lo M.hi) :
    (∃ x ∈ Icc (-2 : ℝ) 2, B.height a x = w ∧
      x + 3 / 10 = (D.route.level a - w) / B.slope ∧ |x + 3 / 10| < 1 / 10) ∧
    ∃ x ∈ Icc (-2 : ℝ) 2, B.height a x = w ∧
      x - 6 / 5 = (w - D.route.level a) / B.slope ∧ |x - 6 / 5| < 1 / 10 := by
  have hs := B.slope_pos
  have hfar : ∀ x ∈ Icc (-2 : ℝ) 2, |x| = 2 → w ≤ B.height a x := fun x hx h => by
    obtain ⟨η, hη, h0⟩ := B.dip_eq_zero
    rw [height, h0 x (by linarith), sub_zero]
    linarith [D.zt_lt_level_add_psi ha hx, D.hi_lt_top, D.top_lt_zt, hw.2]
  have hmid : B.height a 0 ≤ w := ((B.bottom a ha).1.le).trans hw.1
  have hc := (B.contDiff_height a).continuous
  constructor
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc' (show (-2 : ℝ) ≤ 0 by norm_num) hc.continuousOn
      ⟨hmid, hfar (-2) (by norm_num) (by norm_num)⟩
    have hx' : x ∈ Icc (-2 : ℝ) 2 := ⟨hx.1, hx.2.trans (by norm_num)⟩
    rcases B.legs a ha x hx' (show B.height a x ∈ _ from e.symm ▸ hw) with ⟨h, hl⟩ | ⟨h, -⟩
    · refine ⟨x, hx', e, ?_, h⟩
      rw [eq_div_iff hs.ne', ← e, height]
      linarith
    · linarith [(abs_lt.1 h).1, hx.2]
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num) hc.continuousOn
      ⟨hmid, hfar 2 (by norm_num) (by norm_num)⟩
    have hx' : x ∈ Icc (-2 : ℝ) 2 := ⟨le_trans (by norm_num) hx.1, hx.2⟩
    rcases B.legs a ha x hx' (show B.height a x ∈ _ from e.symm ▸ hw) with ⟨h, -⟩ | ⟨h, hl⟩
    · linarith [(abs_lt.1 h).2, hx.1]
    · refine ⟨x, hx', e, ?_, h⟩
      rw [eq_div_iff hs.ne', ← e, height]
      linarith

/-- The legs are steep against the heights of the tree. -/
theorem width_lt {a : ℝ} (ha : a ∈ D.route.I) : M.hi - M.lo < B.slope / 5 := by
  obtain ⟨⟨x, -, -, e, h⟩, -⟩ := B.exists_leg ha (left_mem_Icc.2 M.lo_lt_hi.le)
  obtain ⟨⟨x', -, -, e', h'⟩, -⟩ := B.exists_leg ha (right_mem_Icc.2 M.lo_lt_hi.le)
  rw [eq_div_iff B.slope_pos.ne'] at e e'
  nlinarith [abs_lt.1 h, abs_lt.1 h', B.slope_pos]

/-- The push of the legs at a height. -/
def push (ε z : ℝ) : ℝ :=
  smoothTransition ((z - (M.lo - ε)) / ε) * smoothTransition ((M.hi + ε - z) / ε) *
    ((z - (M.lo + M.hi) / 2) / B.slope)

theorem contDiff_push (ε : ℝ) : ContDiff ℝ ∞ (B.push ε) :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))).mul
    ((contDiff_id.sub contDiff_const).div_const _)

variable {B} {ε : ℝ} (hε : B.IsMargin ε)
include hε

theorem push_of_notMem {z : ℝ} (hz : z ∉ Ioo (M.lo - ε) (M.hi + ε)) : B.push ε z = 0 := by
  rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
  · rw [push, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.pos.le)]
    simp
  · rw [push, Real.smoothTransition.zero_of_nonpos (x := (M.hi + ε - z) / ε)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.pos.le)]
    simp

theorem push_of_mem {z : ℝ} (hz : z ∈ Icc M.lo M.hi) :
    B.push ε z = (z - (M.lo + M.hi) / 2) / B.slope := by
  rw [push, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε.pos]; linarith [hz.1]),
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε.pos]; linarith [hz.2]), one_mul,
    one_mul]

theorem abs_push_lt {a : ℝ} (ha : a ∈ D.route.I) {z : ℝ} :
    |B.push ε z| < 1 / 8 ∧ (z ∈ Icc M.lo M.hi → |B.push ε z| < 1 / 10) := by
  have hs := B.slope_pos
  have hw := B.width_lt ha
  refine ⟨?_, fun hz => ?_⟩
  · by_cases hz : z ∈ Ioo (M.lo - ε) (M.hi + ε)
    swap
    · rw [push_of_notMem hε hz]; norm_num
    have a1 := Real.smoothTransition.nonneg ((z - (M.lo - ε)) / ε)
    have a2 := Real.smoothTransition.le_one ((z - (M.lo - ε)) / ε)
    have a3 := Real.smoothTransition.nonneg ((M.hi + ε - z) / ε)
    have a4 := Real.smoothTransition.le_one ((M.hi + ε - z) / ε)
    have hq : |(z - (M.lo + M.hi) / 2) / B.slope| < 1 / 8 := by
      rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs, abs_lt]
      constructor <;> linarith [hz.1, hz.2, hε.le_slope]
    rw [push, abs_mul, abs_of_nonneg (mul_nonneg a1 a3)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ a2 a3 a4)) hq
  · rw [push_of_mem hε hz, abs_div, abs_of_pos hs, div_lt_iff₀ hs, abs_lt]
    constructor <;> linarith [hz.1, hz.2]

omit hε

variable (B)

/-- The push of a point along the first axis, away from the middle height on the left leg and
towards it on the right one. -/
def straighten (ε s : ℝ) (p : V) : V :=
  !₂[p 0 + s * (B.push ε (p 2) * (1 - 2 * smoothTransition (p 0))), p 1, p 2]

open Classical in
/-- The arcs of the band with the legs pushed upright in part. -/
def straightArcs (ε s : ℝ) (q : ℂ) (u : ℝ) : V :=
  if q ∈ D.bundle then B.straighten ε s (B.arcs q u) else B.arcs q u

theorem straightArcs_zero (ε : ℝ) : B.straightArcs ε 0 = B.arcs := by
  funext q u
  simp only [straightArcs, straighten, zero_mul, add_zero]
  split_ifs
  · ext i; fin_cases i <;> simp
  · rfl

theorem arcs_bundle {a : ℝ} (ha : a ∈ D.route.I) :
    B.arcs ⟨a, D.route.L⟩ = D.route.curve 0 (fun _ x => -B.dip x) a := by
  funext u
  rw [arcs, RouteData.arcs, if_pos (show (⟨a, D.route.L⟩ : ℂ) ∈ D.bundle from ⟨a, ha, rfl⟩)]

theorem arcs_other {q : ℂ} (hq : q ∉ D.bundle) :
    B.arcs q = if q = leafPoint (M := M) then fun u => !₂[0, B.y u, u] else point q := by
  classical
  funext u
  rw [arcs, RouteData.arcs, if_neg hq]
  split_ifs <;> rfl

theorem isArcs_band : IsArcs D.C' D.points (chartArcs D.Lo D.Hi B.arcs) := by
  refine D.isArcs_arcs ⟨le_rfl, zero_le_one⟩ B.isLift B.contDiff_y B.y_outside
    (fun u => abs_le.2 ⟨by linarith [(B.y_mem u).1], by
      linarith [(B.y_mem u).2, (leafPoint_im_mem (M := M)).2]⟩)
    (fun a ha u hu => ?_) fun a ha => ?_
  · have hl := D.route.level_eq a ha u hu
    have hh := B.Lo_lt_height a ha (a + D.route.phi u)
    refine ⟨by simp only [zero_mul, sub_zero]; linarith, ?_⟩
    linarith [B.dip_nonneg (a + D.route.phi u), (D.route.window_subset hu).2, D.ztop_lt,
      zero_mul (D.route.psi (a + D.route.phi u))]
  · rw [show D.route.level a + (1 - 0) * D.route.psi 0 + -B.dip 0 =
      D.route.level a + D.route.psi 0 - B.dip 0 by ring, (B.bottom a ha).2 _ le_rfl]
    linarith [(leafPoint_im_mem (M := M)).1]

theorem Lo_lt_Hi : D.Lo < D.Hi := by
  linarith [D.Lo_lt_zt, D.zt_le_ztop, D.ztop_lt]

/-- What is known of an arc of the band in its slab. -/
theorem arcs_props {q : ℂ} (hq : q ∈ D.points) {u : ℝ} (hu : u ∈ Icc D.Lo D.Hi) :
    shadow (B.arcs q u) ∈ D.C' ∧ B.arcs q u 2 ∈ Icc D.Lo D.Hi ∧
      ∀ q' ∈ D.points, ∀ u' ∈ Icc D.Lo D.Hi, B.arcs q u = B.arcs q' u' → q = q' ∧ u = u' := by
  have hw := sub_pos.2 (Lo_lt_Hi (D := D))
  have hz : ∀ {v : ℝ}, v ∈ Icc D.Lo D.Hi → (v - D.Lo) / (D.Hi - D.Lo) ∈ Icc (0 : ℝ) 1 ∧
      ∀ r, chartArcs D.Lo D.Hi B.arcs r ((v - D.Lo) / (D.Hi - D.Lo)) =
        ofSlab D.Lo D.Hi (B.arcs r v) := fun {v} hv => by
    refine ⟨⟨div_nonneg (by linarith [hv.1]) hw.le, (div_le_one hw).2 (by linarith [hv.2])⟩,
      fun r => ?_⟩
    rw [chartArcs, mul_div_cancel₀ _ hw.ne', add_sub_cancel]
  obtain ⟨h1, h2⟩ := hz hu
  obtain ⟨m1, m2⟩ := B.isArcs_band.mem q hq _ h1
  rw [h2, PlaneMotion.shadow_ofSlab] at m1
  rw [h2, PlaneMotion.ofSlab_apply_two, mem_Icc, le_div_iff₀ hw, div_le_iff₀ hw] at m2
  refine ⟨m1, ⟨by linarith [m2.1], by linarith [m2.2]⟩, fun q' hq' u' hu' e => ?_⟩
  obtain ⟨h1', h2'⟩ := hz hu'
  obtain ⟨e1, e2⟩ := B.isArcs_band.injective q hq q' hq' _ h1 _ h1' (by rw [h2, h2', e])
  rw [div_left_inj' hw.ne'] at e2
  exact ⟨e1, by linarith⟩

/-- Every point over the column on a crossing is passed. -/
theorem exists_time {a : ℝ} (ha : a ∈ D.route.I) {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    ∃ u ∈ Icc D.Lo D.Hi, B.arcs ⟨a, D.route.L⟩ u = !₂[x, 0, B.height a x] := by
  classical
  obtain ⟨h1, h2⟩ := D.route.covers a ha
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc D.Za_le_Zb
    ((continuous_const (y := a)).add D.route.contDiff_phi.continuous).continuousOn
    (show x ∈ Icc (a + D.route.phi D.route.Za) (a + D.route.phi D.route.Zb) from
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  simp only [Pi.add_apply] at e
  obtain ⟨z1, z2⟩ := D.route.window_subset hu
  refine ⟨u, ⟨(D.Lo_lt_zt.trans z1).le, (z2.trans D.ztop_lt).le⟩, ?_⟩
  have hl := D.route.level_eq a ha u hu
  rw [e] at hl
  have hk := D.route.kappa_eq_one u fun h0 => by
    linarith [(D.abscissa_mem a (.inr ha)).2, hx.1]
  rw [B.arcs_bundle ha]
  ext i
  fin_cases i <;> simp [LeafRoute.curve, LeafRoute.bump, hu, e, hk, height]
  linarith

variable {B}
include hε

theorem mem_margin {z : ℝ} (hz : z ∈ Ioo (M.lo - ε) (M.hi + ε)) :
    D.Lo < z ∧ z < D.route.top ∧ z < D.route.zt ∧ z < D.Hi :=
  ⟨by linarith [D.Lo_lt, hε.lt_one, hz.1], by linarith [hε.add_hi_lt, hz.2],
    by linarith [hε.add_hi_lt, hz.2, D.top_lt_zt],
    by linarith [hε.add_hi_lt, hz.2, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩

/-- Within the margin a line of the bundle is on its row or in one of the windows. -/
theorem bundle_cases {a : ℝ} (ha : a ∈ D.route.I) {u : ℝ}
    (h : B.arcs ⟨a, D.route.L⟩ u 2 ∈ Ioo (M.lo - ε) (M.hi + ε)) :
    B.arcs ⟨a, D.route.L⟩ u = !₂[a, D.route.L, u] ∨
      ∃ x ∈ Icc (-2 : ℝ) 2, (|x + 3 / 10| < 3 / 20 ∨ |x - 6 / 5| < 3 / 20) ∧
        B.arcs ⟨a, D.route.L⟩ u = !₂[x, 0, B.height a x] := by
  classical
  obtain ⟨-, -, hzt, -⟩ := mem_margin hε h
  rw [B.arcs_bundle ha] at h hzt ⊢
  rw [LeafRoute.curve_apply_two, zero_mul, sub_zero] at h hzt
  by_cases hw : u ∈ Icc D.route.Za D.route.Zb
  · simp only [LeafRoute.bump, if_pos hw] at h hzt
    have hl := D.route.level_eq a ha u hw
    set x := a + D.route.phi u with hx
    have hz : u + -B.dip x = B.height a x := by rw [height]; linarith
    have hx2 : |x| < 2 := by
      by_contra hn
      obtain ⟨η, hη, h0⟩ := B.dip_eq_zero
      rw [h0 x (by linarith [not_lt.1 hn])] at hzt
      linarith [(D.route.window_subset hw).1]
    obtain ⟨x1, x2⟩ := abs_lt.1 hx2
    right
    refine ⟨x, ⟨x1.le, x2.le⟩, hε.window a ha x ⟨x1.le, x2.le⟩ (hz ▸ h), ?_⟩
    have hk := D.route.kappa_eq_one u fun h0 => by
      linarith [(D.abscissa_mem a (.inr ha)).2]
    ext i
    fin_cases i <;> simp [LeafRoute.curve, LeafRoute.bump, hw, ← hx, hk, ← hz]
  · simp only [LeafRoute.bump, if_neg hw, add_zero] at h hzt
    exact .inl (D.route.curve_of_notMem ha 0 fun hm => by linarith [hm.1])

/-- Where a pushed point of the bundle is. -/
theorem straighten_cases {a : ℝ} (ha : a ∈ D.route.I) {u s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : B.arcs ⟨a, D.route.L⟩ u 2 ∈ Ioo (M.lo - ε) (M.hi + ε)) :
    ∃ x y d z, B.arcs ⟨a, D.route.L⟩ u = !₂[x, y, z] ∧
      B.straighten ε s (B.arcs ⟨a, D.route.L⟩ u) = !₂[x + d * (s * B.push ε z), y, z] ∧
      |d * (s * B.push ε z)| < 1 / 8 ∧
      (z ∈ Icc M.lo M.hi → |d * (s * B.push ε z)| < 1 / 10) ∧
      ((y = D.route.L ∧ d = 1 ∧ x ∈ Icc (-9 / 2 : ℝ) (-33 / 10)) ∨
        y = 0 ∧ x ∈ Icc (-2 : ℝ) 2 ∧ z = B.height a x ∧
          ((d = 1 ∧ |x + 3 / 10| < 3 / 20) ∨ d = -1 ∧ |x - 6 / 5| < 3 / 20)) := by
  have hb : ∀ (d z : ℝ), d = 1 ∨ d = -1 → |d * (s * B.push ε z)| < 1 / 8 ∧
      (z ∈ Icc M.lo M.hi → |d * (s * B.push ε z)| < 1 / 10) := fun d z hd => by
    have e : |d * (s * B.push ε z)| = s * |B.push ε z| := by
      rcases hd with rfl | rfl <;> simp [abs_mul, abs_of_nonneg hs.1]
    have hle := mul_le_of_le_one_left (abs_nonneg (B.push ε z)) hs.2
    rw [e]
    exact ⟨lt_of_le_of_lt hle (abs_push_lt hε ha).1,
      fun hz => lt_of_le_of_lt hle ((abs_push_lt hε ha).2 hz)⟩
  rcases bundle_cases hε ha h with e | ⟨x, hx, hwin, e⟩
  · have hab := D.abscissa_mem a (.inr ha)
    refine ⟨a, D.route.L, 1, u, e, ?_, (hb 1 u (.inl rfl)).1, (hb 1 u (.inl rfl)).2,
      .inl ⟨rfl, rfl, hab⟩⟩
    rw [e]
    ext i
    fin_cases i <;> simp [straighten,
      Real.smoothTransition.zero_of_nonpos (show a ≤ 0 by linarith [hab.2])]
  · rcases hwin with hl | hr
    · refine ⟨x, 0, 1, B.height a x, e, ?_, (hb 1 _ (.inl rfl)).1, (hb 1 _ (.inl rfl)).2,
        .inr ⟨rfl, hx, rfl, .inl ⟨rfl, hl⟩⟩⟩
      rw [e]
      ext i
      fin_cases i <;> simp [straighten,
        Real.smoothTransition.zero_of_nonpos (show x ≤ 0 by linarith [(abs_lt.1 hl).2])]
    · refine ⟨x, 0, -1, B.height a x, e, ?_, (hb (-1) _ (.inr rfl)).1, (hb (-1) _ (.inr rfl)).2,
        .inr ⟨rfl, hx, rfl, .inr ⟨rfl, hr⟩⟩⟩
      rw [e]
      ext i
      fin_cases i <;> simp [straighten,
        Real.smoothTransition.one_of_one_le (show 1 ≤ x by linarith [(abs_lt.1 hr).1])]
      ring

/-- Outside the margin nothing is pushed. -/
theorem straighten_of_notMem {p : V} (h : p 2 ∉ Ioo (M.lo - ε) (M.hi + ε)) (s : ℝ) :
    B.straighten ε s p = p := by
  ext i
  fin_cases i <;> simp [straighten, push_of_notMem hε h]

/-- Pushed lines of the bundle do not meet. -/
theorem straighten_injective {a a' u u' s : ℝ} (ha : a ∈ D.route.I) (ha' : a' ∈ D.route.I)
    (hs : s ∈ Icc (0 : ℝ) 1)
    (e : B.straighten ε s (B.arcs ⟨a, D.route.L⟩ u) =
      B.straighten ε s (B.arcs ⟨a', D.route.L⟩ u')) :
    B.arcs ⟨a, D.route.L⟩ u = B.arcs ⟨a', D.route.L⟩ u' := by
  have e2 : B.arcs ⟨a, D.route.L⟩ u 2 = B.arcs ⟨a', D.route.L⟩ u' 2 := by
    simpa [straighten] using congrArg (fun p : V => p 2) e
  by_cases h : B.arcs ⟨a, D.route.L⟩ u 2 ∈ Ioo (M.lo - ε) (M.hi + ε)
  swap
  · rwa [straighten_of_notMem hε h, straighten_of_notMem hε (e2 ▸ h)] at e
  obtain ⟨x, y, d, z, p1, p2, p3, -, p4⟩ := straighten_cases hε ha hs h
  obtain ⟨x', y', d', z', q1, q2, q3, -, q4⟩ := straighten_cases hε ha' hs (e2 ▸ h)
  rw [p2, q2] at e
  have ex : x + d * (s * B.push ε z) = x' + d' * (s * B.push ε z') := by
    simpa using congrArg (fun p : V => p 0) e
  have ey : y = y' := by simpa using congrArg (fun p : V => p 1) e
  obtain rfl : z = z' := by simpa using congrArg (fun p : V => p 2) e
  subst ey
  obtain rfl : x = x' := by
    obtain ⟨b1, b2⟩ := abs_lt.1 p3
    obtain ⟨b3, b4⟩ := abs_lt.1 q3
    rcases p4 with ⟨hy, rfl, -⟩ | ⟨hy, -, -, hd⟩ <;>
      rcases q4 with ⟨hy', rfl, -⟩ | ⟨hy', -, -, hd'⟩
    · linarith
    · linarith [D.L_lt]
    · linarith [D.L_lt]
    · rcases hd with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rcases hd' with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ <;>
        linarith [abs_lt.1 hx, abs_lt.1 hx']
  rw [p1, q1]

/-- A pushed line of the bundle keeps off the other lines. -/
theorem straighten_ne {a u s : ℝ} (ha : a ∈ D.route.I) (hu : u ∈ Icc D.Lo D.Hi)
    (hs : s ∈ Icc (0 : ℝ) 1) {q : ℂ} (hq : q ∈ D.points) (hqb : q ∉ D.bundle) {u' : ℝ}
    (hu' : u' ∈ Icc D.Lo D.Hi) : B.straighten ε s (B.arcs ⟨a, D.route.L⟩ u) ≠ B.arcs q u' := by
  intro e
  by_cases h : B.arcs ⟨a, D.route.L⟩ u 2 ∈ Ioo (M.lo - ε) (M.hi + ε)
  swap
  · rw [straighten_of_notMem hε h] at e
    exact hqb (((B.arcs_props (.inl (.inr ⟨a, ha, rfl⟩)) hu).2.2 q hq u' hu' e).1 ▸ ⟨a, ha, rfl⟩)
  obtain ⟨x, y, d, z, -, p2, p3, -, p4⟩ := straighten_cases hε ha hs h
  rw [p2, B.arcs_other hqb] at e
  obtain ⟨b1, b2⟩ := abs_lt.1 p3
  have hab := D.abscissa_mem D.side (mem_insert _ _)
  rcases D.points_cases hq with hb | ⟨-, rfl | ⟨hp, hS | ⟨hre, him⟩⟩⟩
  · exact hqb hb
  · have e0 : x + d * (s * B.push ε z) = 0 := by simpa using congrArg (fun p : V => p 0) e
    rcases p4 with ⟨-, -, hx⟩ | ⟨-, -, -, ⟨-, hx⟩ | ⟨-, hx⟩⟩
    · linarith [hx.2]
    · linarith [(abs_lt.1 hx).2]
    · linarith [(abs_lt.1 hx).1]
  · rw [if_neg hp] at e
    refine disjoint_left.1 M.others_outside hS ?_
    obtain rfl : q = ⟨x + d * (s * B.push ε z), y⟩ :=
      (PlaneMotion.shadow_point q u').symm.trans ((congrArg shadow e).symm.trans (by simp [shadow]))
    rcases p4 with ⟨rfl, -, hx⟩ | ⟨rfl, -, -, ⟨-, hx⟩ | ⟨-, hx⟩⟩
    · exact .inr ⟨⟨by dsimp; linarith [hx.1], by dsimp; linarith [hx.2]⟩,
        by dsimp; linarith [D.L_lt]⟩
    all_goals exact .inl ⟨⟨by dsimp; linarith [abs_lt.1 hx], by dsimp; linarith [abs_lt.1 hx]⟩,
      by simp⟩
  · rw [if_neg hp] at e
    have e0 : q = ⟨x + d * (s * B.push ε z), y⟩ :=
      (PlaneMotion.shadow_point q u').symm.trans ((congrArg shadow e).symm.trans (by simp [shadow]))
    rcases p4 with ⟨rfl, -, -⟩ | ⟨rfl, -, -, -⟩
    · rw [e0] at him; linarith [him.2]
    · rw [e0] at him; linarith [him.2, D.L_lt]

omit hε
variable (B)

theorem straightArcs_bundle {a : ℝ} (ha : a ∈ D.route.I) (ε s u : ℝ) :
    B.straightArcs ε s ⟨a, D.route.L⟩ u = B.straighten ε s (B.arcs ⟨a, D.route.L⟩ u) :=
  if_pos ⟨a, ha, rfl⟩

theorem straightArcs_other {q : ℂ} (hq : q ∉ D.bundle) (ε s : ℝ) :
    B.straightArcs ε s q = B.arcs q :=
  funext fun _ => if_neg hq

theorem contDiff_straightArcs (ε : ℝ) {q : ℂ} :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => B.straightArcs ε x.1 q x.2 := by
  classical
  by_cases hq : q ∈ D.bundle
  · obtain ⟨a, ha, rfl⟩ := hq
    simp only [B.straightArcs_bundle ha]
    have hc : ContDiff ℝ ∞ (B.arcs ⟨a, D.route.L⟩) := by
      rw [B.arcs_bundle ha]
      exact (LeafRoute.contDiff_curve B.isLift ha).comp (f := fun u : ℝ => ((0 : ℝ), u))
        (contDiff_const.prodMk contDiff_id)
    have h := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (hc.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [straighten]
    exacts [(h 0).add (contDiff_fst.mul (((B.contDiff_push ε).comp (h 2)).mul
      (contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp (h 0)))))),
      h 1, h 2]
  · simp only [B.straightArcs_other hq, B.arcs_other hq]
    split_ifs
    · refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp
      exacts [contDiff_const, B.contDiff_y.comp contDiff_snd, contDiff_snd]
    · exact (PlaneMotion.contDiff_point_left q).comp contDiff_snd

variable {B}
include hε

theorem straightArcs_props {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ q ∈ D.points, ∀ u ∉ Ioo D.Lo D.Hi, B.straightArcs ε s q u = point q u) ∧
    (∀ q ∈ D.points, ∀ u ∈ Icc D.Lo D.Hi,
      shadow (B.straightArcs ε s q u) ∈ D.C' ∧ B.straightArcs ε s q u 2 ∈ Icc D.Lo D.Hi) ∧
    (∀ q ∈ D.points, ∀ u ∈ Ioo D.Lo D.Hi, deriv (B.straightArcs ε s q) u ≠ 0) ∧
    ∀ q ∈ D.points, ∀ q' ∈ D.points, ∀ u ∈ Icc D.Lo D.Hi, ∀ u' ∈ Icc D.Lo D.Hi,
      B.straightArcs ε s q u = B.straightArcs ε s q' u' → q = q' ∧ u = u' := by
  classical
  refine ⟨fun q hq u hu => ?_, fun q hq u hu => ?_, fun q hq u hu => ?_,
    fun q hq q' hq' u hu u' hu' e => ?_⟩
  · by_cases hb : q ∈ D.bundle
    · obtain ⟨a, ha, rfl⟩ := hb
      have e : B.arcs ⟨a, D.route.L⟩ u = point ⟨a, D.route.L⟩ u := by
        rw [B.arcs_bundle ha, D.route.curve_of_notMem ha 0 fun h =>
          hu ⟨D.Lo_lt_zt.trans h.1, h.2.trans D.ztop_lt⟩]
        ext i; fin_cases i <;> simp [point]
      rw [B.straightArcs_bundle ha, straighten_of_notMem hε fun h => hu ?_, e]
      rw [e, PlaneMotion.point_two] at h
      exact ⟨(mem_margin hε h).1, (mem_margin hε h).2.2.2⟩
    · rw [B.straightArcs_other hb, B.arcs_other hb]
      split_ifs with hp
      · subst hp
        ext i
        fin_cases i <;> simp [point, leafPoint]
        exact B.y_outside u fun h => hu ⟨h.1, h.2.trans (D.top_lt_zt.trans (by
          linarith [D.ztop_lt, D.zt_le_ztop]))⟩
      · rfl
  · obtain ⟨m1, m2, -⟩ := B.arcs_props hq hu
    by_cases hb : q ∈ D.bundle
    swap
    · rw [B.straightArcs_other hb]; exact ⟨m1, m2⟩
    obtain ⟨a, ha, rfl⟩ := hb
    rw [B.straightArcs_bundle ha]
    refine ⟨?_, by simpa [straighten] using m2⟩
    by_cases h : B.arcs ⟨a, D.route.L⟩ u 2 ∈ Ioo (M.lo - ε) (M.hi + ε)
    swap
    · rwa [straighten_of_notMem hε h]
    obtain ⟨x, y, d, z, -, p2, p3, -, p4⟩ := straighten_cases hε ha hs h
    obtain ⟨b1, b2⟩ := abs_lt.1 p3
    rw [p2]
    refine interior_subset (D.rect_subset ?_)
    have hL := D.L_lt
    rcases p4 with ⟨rfl, -, hx⟩ | ⟨rfl, hx, -, -⟩
    · simp [shadow]
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith⟩
    · simp [shadow]
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith⟩
  · by_cases hb : q ∈ D.bundle
    swap
    · intro h0
      rw [B.straightArcs_other hb] at h0
      have hsm : ContDiff ℝ ∞ (B.arcs q) := by
        have := (B.contDiff_straightArcs ε (q := q)).comp (f := fun u : ℝ => (s, u))
          (contDiff_const.prodMk contDiff_id)
        simpa [B.straightArcs_other hb, Function.comp_def] using this
      have h := PlaneMotion.hasDerivAt_two (hsm.differentiable (by simp) u).hasDerivAt
      rw [h0] at h
      have e : (fun w => B.arcs q w 2) = fun w => w := by
        funext w
        rw [B.arcs_other hb]
        split_ifs <;> simp
      rw [e] at h
      exact one_ne_zero ((hasDerivAt_id' u).unique (by simpa using h))
    obtain ⟨a, ha, rfl⟩ := hb
    intro h0
    set c := B.arcs ⟨a, D.route.L⟩
    have hc : ContDiff ℝ ∞ c := by
      simp only [c, B.arcs_bundle ha]
      exact (LeafRoute.contDiff_curve B.isLift ha).comp (f := fun u : ℝ => ((0 : ℝ), u))
        (contDiff_const.prodMk contDiff_id)
    set v := deriv c u with hv
    have hd : ∀ i : Fin 3, HasDerivAt (fun w => c w i) (v i) u := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u
        (hc.differentiable (by simp) u).hasDerivAt
    have hT : ContDiff ℝ ∞ (B.straightArcs ε s ⟨a, D.route.L⟩) :=
      (B.contDiff_straightArcs ε).comp (f := fun u : ℝ => (s, u))
        (contDiff_const.prodMk contDiff_id)
    have hT' : ∀ i : Fin 3, HasDerivAt (fun w => B.straighten ε s (c w) i) 0 u := fun i => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u
        (hT.differentiable (by simp) u).hasDerivAt
      simpa [h0, Function.comp_def, B.straightArcs_bundle ha] using this
    have v1 : v 1 = 0 := (hd 1).unique (by simpa [straighten] using hT' 1)
    have v2 : v 2 = 0 := (hd 2).unique (by simpa [straighten] using hT' 2)
    have hη : B.push ε (c u 2) * deriv smoothTransition (c u 0) = 0 := by
      by_cases h : c u 2 ∈ Ioo (M.lo - ε) (M.hi + ε)
      swap
      · rw [push_of_notMem hε h, zero_mul]
      obtain ⟨x, y, d, z, p1, -, -, -, p4⟩ := straighten_cases hε ha hs h
      have hx : c u 0 = x := by simp [c, p1]
      suffices deriv smoothTransition x = 0 by rw [hx, this, mul_zero]
      have hflat : x < 0 ∨ 1 < x := by
        rcases p4 with ⟨-, -, hx⟩ | ⟨-, -, -, ⟨-, hx⟩ | ⟨-, hx⟩⟩
        exacts [.inl (by linarith [hx.2]), .inl (by linarith [(abs_lt.1 hx).2]),
          .inr (by linarith [(abs_lt.1 hx).1])]
      rcases hflat with hx | hx
      · exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ((eventually_lt_nhds hx).mono
          fun w hw => Real.smoothTransition.zero_of_nonpos hw.le)).deriv
      · exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ((eventually_gt_nhds hx).mono
          fun w hw => Real.smoothTransition.one_of_one_le hw.le)).deriv
    have hsum : HasDerivAt (fun w => c w 0 + s * (B.push ε (c w 2) *
        (1 - 2 * smoothTransition (c w 0)))) _ u :=
      (hd 0).add ((((B.contDiff_push ε).differentiable (by simp) _).hasDerivAt.comp u (hd 2)).mul
        (((((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable
          (by simp)) _).hasDerivAt.comp u (hd 0)).const_mul 2 |>.const_sub 1) |>.const_mul s)
    have v0 : v 0 = 0 := by
      have := hsum.unique (by simpa [straighten] using hT' 0)
      rw [v2] at this
      simp only [comp_apply] at this
      linear_combination this + 2 * s * v 0 * hη
    refine LeafRoute.deriv_curve_ne_zero B.isLift ha 0 u ?_
    rw [← B.arcs_bundle ha]
    ext i
    fin_cases i <;> simp [v0, v1, v2, ← hv, c]
  · by_cases hb : q ∈ D.bundle <;> by_cases hb' : q' ∈ D.bundle
    · obtain ⟨a, ha, rfl⟩ := hb
      obtain ⟨a', ha', rfl⟩ := hb'
      rw [B.straightArcs_bundle ha, B.straightArcs_bundle ha'] at e
      exact (B.arcs_props hq hu).2.2 _ hq' _ hu' (straighten_injective hε ha ha' hs e)
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [B.straightArcs_bundle ha, B.straightArcs_other hb'] at e
      exact absurd e (straighten_ne hε ha hu hs hq' hb' hu')
    · obtain ⟨a, ha, rfl⟩ := hb'
      rw [B.straightArcs_bundle ha, B.straightArcs_other hb] at e
      exact absurd e.symm (straighten_ne hε ha hu' hs hq hb hu)
    · rw [B.straightArcs_other hb, B.straightArcs_other hb'] at e
      exact (B.arcs_props hq hu).2.2 _ hq' _ hu' e

/-- The pushed band misses the cores. -/
theorem straightArcs_notMem_cores {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℂ} (hq : q ∈ D.points)
    {u : ℝ} : B.straightArcs ε s q u ∉ M.cores := by
  intro hm
  obtain ⟨hC, hz⟩ := M.region_subset _ (M.cores_subset hm)
  have hcol : ∀ {p : V}, p ∈ M.cores → shadow p ∈ leafColumn → p 0 ∈ Icc (-1 / 2 : ℝ) 2 →
      p 1 ^ 2 = 1 := fun {p} hp hl h0 => by
    rw [(M.cores_column p hp hl h0.2).2.1, hairpinProfile,
      Real.smoothTransition.one_of_one_le (by linarith [h0.1])]
    ring
  rcases D.points_cases hq with hb | ⟨hb, hrest⟩
  · obtain ⟨a, ha, rfl⟩ := hb
    rw [B.straightArcs_bundle ha] at hm hC hz
    have hz2 : B.arcs ⟨a, D.route.L⟩ u 2 ∈ Icc M.lo M.hi :=
      ⟨by simpa [straighten] using hz.1.le, by simpa [straighten] using hz.2.le⟩
    obtain ⟨x, y, d, z, p1, p2, -, p3, p4⟩ := straighten_cases hε ha hs
      ⟨by linarith [hz2.1, hε.pos], by linarith [hz2.2, hε.pos]⟩
    rw [p2] at hm hC
    have hzz : z ∈ Icc M.lo M.hi := by simpa [p1] using hz2
    obtain ⟨b1, b2⟩ := abs_lt.1 (p3 hzz)
    rcases p4 with ⟨rfl, -, -⟩ | ⟨rfl, hx, rfl, hw⟩
    · exact D.notMem_C _ (by simp [shadow]) hC
    have hleg : |x + 3 / 10| < 1 / 10 ∨ |x - 6 / 5| < 1 / 10 :=
      (B.legs a ha x hx hzz).imp And.left And.left
    have hx' : x + d * (s * B.push ε (B.height a x)) ∈ Icc (-1 / 2 : ℝ) 2 := by
      rcases hleg with h | h <;> constructor <;> linarith [abs_lt.1 h]
    have h1 := hcol hm ⟨⟨by simp [shadow]; linarith [hx'.1], by simp [shadow]; linarith [hx'.2]⟩,
      by simp [shadow]⟩ (by simpa using hx')
    simp at h1
  · rw [B.straightArcs_other hb, B.arcs_other hb] at hm hC hz
    rcases hrest with rfl | ⟨hp, hS | ⟨hre, him⟩⟩
    · simp only [if_true] at hm hC hz
      have hy : B.y u = -11 / 4 := B.y_middle u ⟨by simpa using hz.1.le, by simpa using hz.2.le⟩
      have h1 := hcol hm (by simp [shadow, leafColumn, hy]; norm_num) (by norm_num)
      simp [hy] at h1
      norm_num at h1
    · rw [if_neg hp] at hm
      exact M.others_avoid _ hm (by simpa using hS)
    · rw [if_neg hp] at hC
      exact D.notMem_C q (by linarith [him.2]) (by simpa using hC)

variable (hc : ∀ z, M.F.toFun z ⟨0, -11 / 4⟩ = ⟨0, -11 / 4⟩)
include hc

/-- The motion leaves the bundle and the line beside the arm. -/
theorem moved_straightArcs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℂ}
    (hq : q ∈ D.bundle ∨ q = leafPoint (M := M)) (u : ℝ) :
    M.moved (B.straightArcs ε s) q u = B.straightArcs ε s q u := by
  rw [LeafModel.moved]
  split_ifs with h
  swap
  · rfl
  obtain ⟨hC, hz⟩ := h
  suffices ∀ z, M.F.toFun z (shadow (B.straightArcs ε s q u)) = shadow (B.straightArcs ε s q u) by
    rw [this, PlaneMotion.point_shadow]
  intro w
  rcases hq with ⟨a, ha, rfl⟩ | rfl
  · rw [B.straightArcs_bundle ha] at hC hz ⊢
    have hz2 : B.arcs ⟨a, D.route.L⟩ u 2 ∈ Icc M.lo M.hi := by simpa [straighten] using hz
    obtain ⟨x, y, d, z, -, p2, p3, -, p4⟩ := straighten_cases hε ha hs
      ⟨by linarith [hz2.1, hε.pos], by linarith [hz2.2, hε.pos]⟩
    rw [p2] at hC ⊢
    obtain ⟨b1, b2⟩ := abs_lt.1 p3
    rcases p4 with ⟨rfl, -, -⟩ | ⟨rfl, hx, -, -⟩
    · exact absurd hC (D.notMem_C _ (by simp [shadow]))
    · refine M.supportedIn w _ fun hn => hn.2 ?_
      simp [shadow]
      constructor <;> linarith [hx.1, hx.2]
  · rw [B.straightArcs_other D.leafPoint_notMem_bundle,
      B.arcs_other D.leafPoint_notMem_bundle, if_pos rfl] at hz ⊢
    have hy : B.y u = -11 / 4 := B.y_middle u (by simpa using hz)
    simpa [shadow, hy] using hc w

omit hε hc in
/-- A straight line after the motion. -/
theorem moved_straightArcs_other {q : ℂ} (hq : q ∈ D.points) (hb : q ∉ D.bundle)
    (hp : q ≠ leafPoint (M := M)) (ε s u : ℝ) :
    M.moved (B.straightArcs ε s) q u =
      point (M.F.toFun ((u - M.lo) / (M.hi - M.lo)) q) u := by
  have hw := sub_pos.2 M.lo_lt_hi
  have e : B.straightArcs ε s q u = point q u := by
    rw [B.straightArcs_other hb, B.arcs_other hb, if_neg hp]
  rw [LeafModel.moved]
  split_ifs with h <;> rw [e]
  · simp
  rcases D.points_cases hq with hb' | ⟨-, rfl | ⟨-, hS | ⟨-, him⟩⟩⟩
  · exact absurd hb' hb
  · exact absurd rfl hp
  · have hu : u ∉ Icc M.lo M.hi := fun hu =>
      h ⟨by rw [e, PlaneMotion.shadow_point]; exact interior_subset (M.subset_interior (.inl hS)),
        by rw [e, PlaneMotion.point_two]; exact hu⟩
    rcases not_and_or.1 hu with h' | h' <;> rw [not_le] at h'
    · rw [M.F.before _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)]
    · rw [M.F.after _ ((one_le_div hw).2 (by linarith)), M.others_back q hS]
  · rw [M.supportedIn _ q fun hn => D.notMem_C q (by linarith [him.2]) hn.1]

theorem contDiff_moved_straightArcs {q : ℂ} (hq : q ∈ D.points) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      M.moved (B.straightArcs ε (Real.smoothTransition x.1)) q x.2 := by
  by_cases h : q ∈ D.bundle ∨ q = leafPoint (M := M)
  · simp only [fun x : ℝ => moved_straightArcs hε hc
      ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩ h]
    exact (B.contDiff_straightArcs ε).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  · rw [not_or] at h
    simp only [moved_straightArcs_other hq h.1 h.2]
    exact PlaneMotion.contDiff_point.comp ((M.F.contDiff_toFun_comp le_rfl
      ((contDiff_snd.sub contDiff_const).div_const _) contDiff_const).prodMk contDiff_snd)

theorem isArcs_straight {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsArcs D.C' D.points (chartArcs D.Lo D.Hi (B.straightArcs ε s)) ∧
      IsArcs D.C' D.points (chartArcs D.Lo D.Hi (M.moved (B.straightArcs ε s))) := by
  obtain ⟨hends, hmem, hd, hinj⟩ := straightArcs_props hε hs
  have hL := Lo_lt_Hi (D := D)
  have hsm : ∀ q, ContDiff ℝ ∞ (B.straightArcs ε s q) := fun q =>
    (B.contDiff_straightArcs ε).comp (f := fun u : ℝ => (s, u))
      (contDiff_const.prodMk contDiff_id)
  refine ⟨PlaneMotion.isArcs_chartArcs hL (fun q _ => hsm q) hends hmem hd hinj,
    PlaneMotion.isArcs_chartArcs hL (fun q hq => ?_) (fun q hq u hu => ?_)
      (fun q hq u hu => ⟨LeafModel.shadow_moved_mem D.C_subset (hmem q hq u hu).1,
        (M.moved_apply_two _ q u).symm ▸ (hmem q hq u hu).2⟩)
      (fun q hq u hu => ?_)
      fun q hq q' hq' u hu u' hu' e => hinj q hq q' hq' u hu u' hu' (LeafModel.eq_of_moved_eq e)⟩
  · by_cases h : q ∈ D.bundle ∨ q = leafPoint (M := M)
    · rw [show M.moved (B.straightArcs ε s) q = B.straightArcs ε s q from
        funext (moved_straightArcs hε hc hs h)]
      exact hsm q
    · rw [not_or] at h
      rw [show M.moved (B.straightArcs ε s) q = fun u =>
          point (M.F.toFun ((u - M.lo) / (M.hi - M.lo)) q) u from
        funext (moved_straightArcs_other hq h.1 h.2 ε s)]
      exact PlaneMotion.contDiff_point.comp ((M.F.contDiff_toFun_comp le_rfl
        ((contDiff_id.sub contDiff_const).div_const _) contDiff_const).prodMk contDiff_id)
  · rw [LeafModel.moved, hends q hq u hu, if_neg fun h => hu ?_]
    obtain ⟨h1, h2⟩ := h.2
    rw [PlaneMotion.point_two] at h1 h2
    exact ⟨by linarith [D.Lo_lt], by
      linarith [D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
  · by_cases h : q ∈ D.bundle ∨ q = leafPoint (M := M)
    · rw [show M.moved (B.straightArcs ε s) q = B.straightArcs ε s q from
        funext (moved_straightArcs hε hc hs h)]
      exact hd q hq u hu
    · rw [not_or] at h
      rw [show M.moved (B.straightArcs ε s) q = fun u =>
          point (M.F.toFun ((u - M.lo) / (M.hi - M.lo)) q) u from
        funext (moved_straightArcs_other hq h.1 h.2 ε s)]
      intro h0
      have hg : ContDiff ℝ ∞ fun u => point (M.F.toFun ((u - M.lo) / (M.hi - M.lo)) q) u :=
        PlaneMotion.contDiff_point.comp ((M.F.contDiff_toFun_comp le_rfl
          ((contDiff_id.sub contDiff_const).div_const _) contDiff_const).prodMk contDiff_id)
      have h2 := PlaneMotion.hasDerivAt_two (hg.differentiable (by simp) u).hasDerivAt
      rw [h0] at h2
      exact zero_ne_one (α := ℝ) (h2.unique (by simpa using hasDerivAt_id' u))

omit hc hε
variable (B)

/-- The feet of the upright legs. -/
def feet : Set ℂ :=
  (fun a => (⟨-3 / 10 + (D.route.level a - (M.lo + M.hi) / 2) / B.slope, 0⟩ : ℂ)) '' D.route.I ∪
    (fun a => (⟨6 / 5 + ((M.lo + M.hi) / 2 - D.route.level a) / B.slope, 0⟩ : ℂ)) '' D.route.I

variable {B}

theorem feet_subset :
    B.feet ⊆ {w | w.re ∈ Ioo (-1 / 2 : ℝ) 4 ∧ w.im = 0} ∩ interior M.C := by
  have hmid : (M.lo + M.hi) / 2 ∈ Icc M.lo M.hi :=
    ⟨by linarith [M.lo_lt_hi], by linarith [M.lo_lt_hi]⟩
  rintro w (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · obtain ⟨⟨x, -, -, e, h⟩, -⟩ := B.exists_leg ha hmid
    refine ⟨⟨⟨?_, ?_⟩, rfl⟩, M.subset_interior (.inr ⟨⟨?_, ?_⟩, by simp⟩)⟩ <;>
      (dsimp only; linarith [abs_lt.1 h])
  · obtain ⟨-, x, -, -, e, h⟩ := B.exists_leg ha hmid
    refine ⟨⟨⟨?_, ?_⟩, rfl⟩, M.subset_interior (.inr ⟨⟨?_, ?_⟩, by simp⟩)⟩ <;>
      (dsimp only; linarith [abs_lt.1 h])

include hε

/-- The upright legs cross the slab of the model in lines. -/
theorem inter_straightArcs_one :
    {p : V | shadow p ∈ M.C ∧ p 2 ∈ Icc M.lo M.hi} ∩
        ⋃ q ∈ D.points, B.straightArcs ε 1 q '' Icc D.Lo D.Hi =
      {p : V | shadow p ∈ M.S ∪ B.feet ∪ {⟨0, -11 / 4⟩} ∧ p 2 ∈ Icc M.lo M.hi} := by
  have hin : ∀ w ∈ Icc M.lo M.hi, w ∈ Icc D.Lo D.Hi := fun w hw =>
    ⟨by linarith [D.Lo_lt, hw.1], by
      linarith [hw.2, D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
  have hside : ∀ q : ℂ, q.im ∈ Ioo (D.route.L - 3) (D.route.L - 2) → q ∉ M.C := fun q hq =>
    D.notMem_C q (by linarith [hq.2])
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨⟨hC, hz⟩, hp⟩
    obtain ⟨q, hq, u, hu, rfl⟩ := mem_iUnion₂.1 hp
    refine ⟨?_, hz⟩
    rcases D.points_cases hq with hb | ⟨hb, hrest⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [B.straightArcs_bundle ha] at hC hz ⊢
      have hz2 : B.arcs ⟨a, D.route.L⟩ u 2 ∈ Icc M.lo M.hi := by simpa [straighten] using hz
      obtain ⟨x, y, d, z, p1, p2, -, -, p4⟩ := straighten_cases hε ha ⟨zero_le_one, le_rfl⟩
        ⟨by linarith [hz2.1, hε.pos], by linarith [hz2.2, hε.pos]⟩
      rw [p2] at hC ⊢
      have hzz : z ∈ Icc M.lo M.hi := by simpa [p1] using hz2
      rcases p4 with ⟨rfl, -, -⟩ | ⟨rfl, hx, rfl, hw⟩
      · exact absurd hC (D.notMem_C _ (by simp [shadow]))
      rw [push_of_mem hε hzz]
      refine .inl (.inr ?_)
      have hs := B.slope_pos.ne'
      rcases B.legs a ha x hx hzz with ⟨h, hl⟩ | ⟨h, hl⟩ <;>
        rcases hw with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · refine .inl ⟨a, ha, ?_⟩
        have e : x = -3 / 10 + (D.route.level a - B.height a x) / B.slope := by
          rw [height, show D.route.level a + D.route.psi x - B.dip x =
            D.route.level a + -B.slope * (x + 3 / 10) by linarith]
          field_simp
          ring
        apply Complex.ext <;> simp [shadow]
        generalize B.height a x = w at e ⊢
        rw [e]
        ring
      · linarith [abs_lt.1 h, abs_lt.1 h']
      · linarith [abs_lt.1 h, abs_lt.1 h']
      · refine .inr ⟨a, ha, ?_⟩
        have e : x = 6 / 5 + (B.height a x - D.route.level a) / B.slope := by
          rw [height, show D.route.level a + D.route.psi x - B.dip x =
            D.route.level a + B.slope * (x - 6 / 5) by linarith]
          field_simp
          ring
        apply Complex.ext <;> simp [shadow]
        generalize B.height a x = w at e ⊢
        rw [e]
        ring
    · rw [B.straightArcs_other hb, B.arcs_other hb] at hC hz ⊢
      rcases hrest with rfl | ⟨hp, hS | ⟨-, him⟩⟩
      · rw [if_pos rfl] at hz ⊢
        have hy : B.y u = -11 / 4 := B.y_middle u (by simpa using hz)
        exact .inr (by apply Complex.ext <;> simp [shadow, hy])
      · rw [if_neg hp]
        exact .inl (.inl (by simpa using hS))
      · rw [if_neg hp] at hC
        exact absurd (by simpa using hC) (hside q him)
  · rintro p ⟨hs, hz⟩
    have hC : shadow p ∈ M.C := by
      rcases hs with (h | h) | h
      · exact interior_subset (M.subset_interior (.inl h))
      · exact interior_subset (feet_subset h).2
      · rw [mem_singleton_iff.1 h]
        exact interior_subset (M.subset_interior (.inr ⟨by norm_num, by norm_num⟩))
    refine ⟨⟨hC, hz⟩, ?_⟩
    rcases hs with (h | (⟨a, ha, e⟩ | ⟨a, ha, e⟩)) | h
    · have hb : shadow p ∉ D.bundle := by
        rintro ⟨a, -, e⟩
        exact D.notMem_C _ (by rw [← e]; simp) hC
      have hp : shadow p ≠ leafPoint (M := M) := fun e => by
        have hpl := leafPoint_im_mem (M := M)
        refine disjoint_left.1 M.others_outside h (e ▸ .inr ⟨?_, hpl.2⟩)
        norm_num [leafPoint]
      refine mem_biUnion (.inl (.inl (.inl h))) ⟨p 2, hin _ hz, ?_⟩
      rw [B.straightArcs_other hb, B.arcs_other hb, if_neg hp, PlaneMotion.point_shadow]
    pick_goal 3
    · refine mem_biUnion (show leafPoint (M := M) ∈ D.points from .inl (.inl (.inr rfl)))
        ⟨p 2, hin _ hz, ?_⟩
      rw [B.straightArcs_other D.leafPoint_notMem_bundle,
        B.arcs_other D.leafPoint_notMem_bundle, if_pos rfl]
      obtain ⟨e0, e1⟩ := Complex.ext_iff.1 (mem_singleton_iff.1 h)
      simp [shadow] at e0 e1
      ext i
      fin_cases i <;> simp [e0, e1, B.y_middle _ hz]
    all_goals
      obtain ⟨e0, e1⟩ := Complex.ext_iff.1 e.symm
      simp [shadow] at e0 e1
      obtain ⟨⟨x, hx, ez, ex, hl⟩, ⟨x', hx', ez', ex', hr⟩⟩ := B.exists_leg ha hz
      refine mem_biUnion (show (⟨a, D.route.L⟩ : ℂ) ∈ D.points from .inl (.inr ⟨a, ha, rfl⟩)) ?_
    · obtain ⟨u, hu, hu'⟩ := B.exists_time ha hx
      refine ⟨u, hu, ?_⟩
      have hst : smoothTransition x = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [abs_lt.1 hl])
      rw [B.straightArcs_bundle ha, hu']
      ext i
      fin_cases i <;> simp [straighten, ez, e0, e1, push_of_mem hε hz, hst]
      have hx'' : x = -3 / 10 + (D.route.level a - p 2) / B.slope := by linarith
      rw [hx'']
      ring
    · obtain ⟨u, hu, hu'⟩ := B.exists_time ha hx'
      refine ⟨u, hu, ?_⟩
      have hst : smoothTransition x' = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [abs_lt.1 hr])
      rw [B.straightArcs_bundle ha, hu']
      ext i
      fin_cases i <;> simp [straighten, ez', e0, e1, push_of_mem hε hz, hst]
      have hx'' : x' = 6 / 5 + (p 2 - D.route.level a) / B.slope := by linarith
      rw [hx'']
      ring

variable (B) in
omit hε in
/-- Surgery on the model gives the band with the motion in the place of the lines through the
tree. -/
theorem sameType_insert (hS : M.S.Finite) (hc : ∀ z, M.F.toFun z ⟨0, -11 / 4⟩ = ⟨0, -11 / 4⟩) :
    SameType D.C' D.points (slabConj D.Lo D.Hi M.psi) id (chartArcs D.Lo D.Hi B.arcs)
      (chartArcs D.Lo D.Hi (M.moved B.arcs)) := by
  obtain ⟨ε, hε⟩ := B.exists_isMargin
  have hL := Lo_lt_Hi (D := D)
  have hI : ∀ r : ℝ, Real.smoothTransition r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hLH : ∀ w ∈ Icc M.lo M.hi, w ∈ Icc D.Lo D.Hi := fun w hw =>
    ⟨by linarith [D.Lo_lt, hw.1], by
      linarith [hw.2, D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
  have h0 : B.straightArcs ε (Real.smoothTransition 0) = B.arcs := by
    rw [Real.smoothTransition.zero, straightArcs_zero]
  have h1 : B.straightArcs ε (Real.smoothTransition 1) = B.straightArcs ε 1 := by
    rw [Real.smoothTransition.one]
  have f₁ := PlaneMotion.sameType_of_family (ψ := M.psi) (S := D.points) hL M.isClosed_cores
    (fun p hp => ⟨D.C_subset (M.region_subset p (M.cores_subset hp)).1,
      hLH _ (Ioo_subset_Icc_self (M.region_subset p (M.cores_subset hp)).2)⟩)
    M.contDiffOn_psi M.injOn_psi M.injective_fderiv_psi
    (fun p hp => M.psi_eq p fun hm => hp ⟨D.C_subset (M.region_subset p hm).1,
      hLH _ (Ioo_subset_Icc_self (M.region_subset p hm).2)⟩)
    (c := fun s => B.straightArcs ε (Real.smoothTransition s))
    (fun q _ => (B.contDiff_straightArcs ε).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    (fun s _ => (isArcs_straight hε hc (hI s)).1)
    fun s _ q hq u _ => straightArcs_notMem_cores hε (hI s) hq
  have f₂ := PlaneMotion.sameType_of_family (ψ := id) (S := D.points) (C := D.C') hL
    (isClosed_empty (X := V)) (fun p hp => absurd hp (notMem_empty p)) contDiffOn_id (injOn_id _)
    (fun x _ => by rw [fderiv_id]; exact fun a b e => by simpa using e) (fun _ _ => rfl)
    (c := fun s => M.moved (B.straightArcs ε (Real.smoothTransition s)))
    (fun q hq => contDiff_moved_straightArcs hε hc hq)
    (fun s _ => (isArcs_straight hε hc (hI s)).2) fun _ _ _ _ _ _ => notMem_empty _
  simp only [h0, h1] at f₁ f₂
  rw [show slabConj D.Lo D.Hi id = id from funext (PlaneMotion.ofSlab_toSlab hL)] at f₂
  refine (f₁.trans (LeafModel.sameType_moved (by linarith [D.Lo_lt])
    (by linarith [D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]) D.C_subset
    (P := M.S ∪ B.feet ∪ {⟨0, -11 / 4⟩}) ?_ (subset_union_left.trans subset_union_left) ?_ ?_
    f₁.right (inter_straightArcs_one hε))).trans f₂.symm
  · exact union_subset_union (union_subset_union le_rfl fun w hw => (feet_subset hw).1)
      (singleton_subset_iff.2 ⟨rfl, by norm_num, by norm_num⟩)
  · exact (hS.union ((D.finite_I.image _).union (D.finite_I.image _))).union (finite_singleton _)
  · refine union_subset (union_subset (fun w hw => M.subset_interior (.inl hw))
      fun w hw => (feet_subset hw).2) (singleton_subset_iff.2 (M.subset_interior (.inr ?_)))
    exact ⟨by norm_num, by norm_num⟩

end BandShape

end Canon.Clasper
