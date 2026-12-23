import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Faces.Cycle
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Faces.Types
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.Drawing
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.CycleRegion

/-!
# The face of a Scharlemann cycle on the level of the knot

In the drawing on the level of the knot the corner after a position is, in the meridian disc at its
point, the sector between the directions in which two neighbouring points of the dual knot are
wound to, the earlier one at the smaller angle when the framing is negative. So the face of a
Scharlemann cycle of the labelled graph is a Scharlemann cycle on the level.

## Main results

* `Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.nonempty_scharlemannCycle`
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold Topology Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open PropertyR (SphereGraph mirror sectors)

/-- Beside a crossing the levels of the collar follow its sign. -/
theorem SphereLevel.eventually_collar_side {f : Circle × ℂ → SphereThree} (L : SphereLevel f)
    (hf : Continuous f) {z : Circle} (hz : z ∈ L.points) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, L.collar q = f (z * Circle.exp t, 0) →
      (L.crossingSign z = 1 → (0 ≤ q.2 ↔ 0 ≤ t)) ∧
        (L.crossingSign z = -1 → (q.2 ≤ 0 ↔ 0 ≤ t)) := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  have hd := L.crossing _ hz
  have h0 : L.side (f (Circle.exp a * Circle.exp 0, 0)) = 0 := by
    simpa using (L.tube_mem_iff _ 0 (by simp)).2 hz
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → L.side (f (Circle.exp a * Circle.exp t, 0)) ≠ 0 :=
    eventually_nhdsWithin_iff.1 <|
      (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd
  have hshift : Tendsto (fun t : ℝ => a + t) (𝓝 0) (𝓝 a) :=
    (continuous_const.add continuous_id).tendsto' _ _ (add_zero a)
  filter_upwards [hne, hshift.eventually (L.eventually_pos_iff hf hz rfl)] with t hne' hpos q hq
  have hp := hpos 0 (by simp)
  rw [Circle.exp_add, ← hq, add_sub_cancel_left, L.side_collar_pos q.1 q.2] at hp
  have hzero : L.side (L.collar q) = 0 ↔ q.2 = 0 := by
    rw [L.side_eq_zero_iff]
    exact ⟨fun ⟨y, hy⟩ => by rw [← L.collar_isOpenEmbedding.injective hy],
      fun h => ⟨q.1, congrArg L.collar (Prod.ext rfl h.symm)⟩⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hzero.1 (hq ▸ h0)]
  have hq0 : q.2 ≠ 0 := fun h => hne' ht (hq ▸ hzero.2 h)
  constructor <;> intro h <;> simp only [h, Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg, one_mul, neg_mul, neg_pos] at hp
  · exact ⟨fun h => (hp.1 (h.lt_of_ne' hq0)).le, fun h => (hp.2 (h.lt_of_ne' ht)).le⟩
  · exact ⟨fun h => not_lt.1 fun h' => (hp.2 h').not_ge h, fun h' => not_lt.1 fun h =>
      (hp.1 h).not_ge h'⟩

namespace SurgeryPair.GoodLevels.Drawing

variable {S : SurgeryPair} {L : S.GoodLevels} (D : L.Drawing)

/-- The positions round a vertex on the level of the knot are at least two. -/
theorem one_lt_knot_positions : 1 < S.framing.natAbs * L.dualLevel.points.card :=
  (L.dualLevel.one_lt_card_points S.dual_seifert.1.isOpenEmbedding.continuous).trans_le
    (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 S.framing_ne_zero))

/-- The direction at a point of the knot of a position. -/
def dir (l : ZMod L.level.points.card) (k : ZMod (S.framing.natAbs * L.dualLevel.points.card)) :
    Circle :=
  windingPoint D.dualAngle (-S.framing) (D.knotAngle l.val) k.val

/-- The position at the smaller angle of the corner after a position. -/
def startPos (i : ZMod (S.framing.natAbs * L.dualLevel.points.card)) :
    ZMod (S.framing.natAbs * L.dualLevel.points.card) :=
  if S.framing < 0 then i else i + 1

/-- The position at the larger angle of the corner after a position. -/
def stopPos (i : ZMod (S.framing.natAbs * L.dualLevel.points.card)) :
    ZMod (S.framing.natAbs * L.dualLevel.points.card) :=
  if S.framing < 0 then i + 1 else i

/-- The length of the interval of the dual knot under the corner after a position. -/
def cornerWidth (i : ZMod (S.framing.natAbs * L.dualLevel.points.card)) : ℝ :=
  D.dualAngle (i.val + 1) - D.dualAngle i.val

variable (l : ZMod L.level.points.card)
  (i : ZMod (S.framing.natAbs * L.dualLevel.points.card))

theorem exp_mul_dir_zpow (k) :
    Circle.exp (D.knotAngle l.val) * D.dir l k ^ (-S.framing) =
      Circle.exp (D.dualAngle k.val) :=
  exp_mul_windingPoint_zpow _ (neg_ne_zero.2 S.framing_ne_zero) _ _

theorem exp_dualAngle_add_one :
    Circle.exp (D.dualAngle ((i + 1).val : ℤ)) = Circle.exp (D.dualAngle (i.val + 1)) := by
  have : NeZero S.framing.natAbs := inferInstance
  rw [D.dual_lift.exp_eq_iff, ← windingLabel_eq, map_add, map_one, windingLabel_eq]
  push_cast
  rfl

theorem cornerWidth_pos : 0 < D.cornerWidth i :=
  sub_pos.2 (D.dual_lift.strictMono (lt_add_one _))

theorem cornerWidth_lt : D.cornerWidth i < 2 * π := by
  have h := L.dualLevel.one_lt_card_points S.dual_seifert.1.isOpenEmbedding.continuous
  have hc := D.dual_lift.strictMono
    (show (i.val : ℤ) + 1 < i.val + L.dualLevel.points.card by omega)
  rw [D.dual_lift.add_card] at hc
  simp only [cornerWidth]
  linarith

/-- The corner runs anticlockwise over an angle of its width over the framing. -/
theorem dir_stopPos : D.dir l (stopPos i) =
    D.dir l (startPos i) * Circle.exp (D.cornerWidth i / S.framing.natAbs) := by
  obtain ⟨-, hnext, -⟩ := D.dual_lift.windingPoint_next (neg_ne_zero.2 S.framing_ne_zero)
    (D.knotAngle l.val) i.val
  have hcast : windingPoint D.dualAngle (-S.framing) (D.knotAngle l.val) ((i + 1).val : ℤ) =
      windingPoint D.dualAngle (-S.framing) (D.knotAngle l.val) (i.val + 1) := by
    rw [D.dual_lift.windingPoint_eq_iff (neg_ne_zero.2 S.framing_ne_zero), Int.natAbs_neg]
    push_cast
    simp
  rw [← hcast, Int.natAbs_neg] at hnext
  rcases S.framing_ne_zero.lt_or_gt with h | h
  · simp only [dir, startPos, stopPos, if_pos h, cornerWidth]
    rw [hnext, Int.sign_neg, Int.sign_eq_neg_one_of_neg h, mul_comm]
    simp
  · simp only [dir, startPos, stopPos, if_neg h.not_gt, cornerWidth]
    rw [hnext, Int.sign_neg, Int.sign_eq_one_of_pos h, Int.cast_neg, Int.cast_one, neg_one_mul,
      Circle.exp_neg, mul_right_comm, inv_mul_cancel, one_mul]

/-- The dart after which the corner lies. -/
theorem after_symm_knotMap : D.knotMap.after.symm (l, i) =
    (l, if D.knotSide l then startPos i else stopPos i) := by
  simp only [LabelledGraph.after, Equiv.coe_fn_symm_mk, knotMap_sign, knotSign, startPos, stopPos]
  rcases Bool.eq_false_or_eq_true (D.knotSide l) with hs | hs <;>
    by_cases h : S.framing < 0 <;> simp [hs, h]

/-- A ray in the wedge after a dart, in the coordinate of the tube. -/
theorem mirror_ray (r φ : ℝ) :
    mirror (D.knotSide l) ((r : ℂ) * (Complex.exp ((φ : ℝ) * Complex.I) *
        D.knotDraw.point (D.knotMap.after.symm (l, i)))) =
      (r : ℂ) * (D.dir l (startPos i) * Circle.exp
        (if D.knotSide l then φ else D.cornerWidth i / S.framing.natAbs - φ) : Circle) := by
  rw [D.point_knotDraw, D.after_symm_knotMap]
  cases hs : D.knotSide l with
  | true => simp [dir, mul_comm]
  | false =>
    change starRingEnd ℂ ((r : ℂ) * (Complex.exp _ * starRingEnd ℂ (D.dir l (stopPos i) : ℂ))) = _
    rw [D.dir_stopPos l i, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp only [Bool.false_eq_true, if_false, Circle.coe_mul, Circle.coe_exp, Complex.ofReal_sub,
      sub_mul, Complex.exp_sub, mul_neg, Complex.exp_neg]
    ring

/-- The angle of a corner in the drawing. -/
theorem gap_knotDraw :
    D.knotDraw.gap (D.knotMap.after.symm (l, i)) = D.cornerWidth i / S.framing.natAbs := by
  set c := D.knotMap.after.symm (l, i) with hc
  set δ := D.cornerWidth i / S.framing.natAbs
  obtain ⟨hg0, hg1⟩ := D.knotDraw.gap_mem c
  have hone : (1 : ℝ) ≤ S.framing.natAbs := mod_cast Int.natAbs_pos.2 S.framing_ne_zero
  have hδ : 0 < δ ∧ δ < 2 * π := by
    refine ⟨div_pos (D.cornerWidth_pos i) (by linarith), ?_⟩
    exact lt_of_le_of_lt (div_le_self (D.cornerWidth_pos i).le hone) (D.cornerWidth_lt i)
  have hrot : D.knotDraw.rotation c = (l, if D.knotSide l then stopPos i else startPos i) := by
    rw [D.rotation_knotDraw, hc, D.after_symm_knotMap]
    simp only [startPos, stopPos]
    cases D.knotSide l <;> by_cases h : S.framing < 0 <;> simp [h]
  have hray := D.mirror_ray l i 1 (D.knotDraw.gap c)
  rw [← hc, ← D.knotDraw.point_rotation, hrot, D.point_knotDraw, Complex.ofReal_one, one_mul,
    one_mul, PropertyR.mirror_mirror] at hray
  have h := Circle.coe_injective hray
  change D.dir l (if D.knotSide l then stopPos i else startPos i) = _ at h
  have key : Circle.exp (D.knotDraw.gap c) = Circle.exp δ := by
    cases hs : D.knotSide l <;> simp only [hs, if_true, Bool.false_eq_true, if_false,
      D.dir_stopPos l i] at h
    · rw [left_eq_mul, Circle.exp_sub, div_eq_one] at h
      exact h.symm
    · exact (mul_left_cancel h).symm
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 key
  have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- The wedge of a corner is the sector from the direction of its start to that of its end. -/
theorem mirror_wedge (u : ℂ) :
    mirror (D.knotSide l) u ∈ D.knotDraw.wedge (D.knotMap.after.symm (l, i)) ↔
      1 < ‖u‖ ∧ ‖u‖ < 2 ∧ ∃ r : ℝ, 0 < r ∧
        ∃ t ∈ Ioo 0 (D.cornerWidth i / S.framing.natAbs),
          u = (r : ℂ) * (D.dir l (startPos i) * Circle.exp t : Circle) := by
  have hg := D.gap_knotDraw l i
  have hnorm : ∀ (r : ℝ) (x : Circle), 0 < r → ‖(r : ℂ) * x‖ = r := fun r x hr => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · rintro ⟨⟨r, φ⟩, ⟨⟨hr1, hr2⟩, hφ1, hφ2⟩, he⟩
    have hu := D.mirror_ray l i r φ
    rw [show (r : ℂ) * (Complex.exp ((φ : ℝ) * Complex.I) * _) = _ from he,
      PropertyR.mirror_mirror] at hu
    have hn : ‖u‖ = r := by rw [hu, hnorm r _ (by linarith)]
    rw [hg] at hφ2
    refine ⟨by rwa [hn], by rwa [hn], r, by linarith, _, ?_, hu⟩
    split_ifs <;> constructor <;> linarith
  · rintro ⟨h1, h2, r, hr, t, ht, rfl⟩
    rw [hnorm r _ hr] at h1 h2
    set φ := if D.knotSide l then t else D.cornerWidth i / S.framing.natAbs - t with hφ
    have hu := D.mirror_ray l i r φ
    have ht' : (if D.knotSide l then φ else D.cornerWidth i / S.framing.natAbs - φ) = t := by
      rw [hφ]; split_ifs <;> ring
    rw [ht'] at hu
    refine ⟨(r, φ), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
    · rw [hg, hφ]; split_ifs <;> constructor <;> linarith [ht.1, ht.2]
    · show (r : ℂ) * _ = _
      rw [← hu, PropertyR.mirror_mirror]

/-- A radius at a position lies in the trace of the level of the dual knot. -/
theorem radius_mem_trace (k : ZMod (S.framing.natAbs * L.dualLevel.points.card)) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    S.tube (Circle.exp (D.knotAngle l.val), (r : ℂ) * D.dir l k) ∈
      (coreCircle S.tube)ᶜ ∩ {x | L.dualLevel.side (S.map x) = 0} := by
  refine ⟨S.tube_notMem_coreCircle _ _ hr.1, ?_⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (D.dir l k)
  show L.dualLevel.side (S.map _) = 0
  rw [← hθ, S.map_tube_exp _ _ hr.1, hθ, exp_mul_dir_zpow,
    L.dualLevel.tube_mem_iff _ _ (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      exact hr.2)]
  exact D.dual_lift.mem _

/-- An end of an edge, in the tube. -/
theorem collar_point (d) : L.level.collar (D.knotDraw.chart d.1 (D.knotDraw.point d), 0) =
    S.tube (Circle.exp (D.knotAngle d.1.val), ((1 / 2 : ℝ) : ℂ) * D.dir d.1 d.2) := by
  rw [D.point_knotDraw, D.collar_knotDraw d.1 _ (mem_ball_zero_iff.2 (by
    rw [Circle.norm_coe]; norm_num))]
  congr 2
  push_cast
  simp only [dir]
  ring

/-- **The face of a Scharlemann cycle** in the drawing on the level of the knot. -/
theorem nonempty_scharlemannCycle {p : ℕ} [NeZero p] (hp : 1 < p)
    {v : ZMod p → ZMod L.level.points.card}
    {i : ZMod (S.framing.natAbs * L.dualLevel.points.card)} (hv : Injective v)
    (hsign : ∀ k, D.knotMap.sign (v k) = D.knotMap.sign (v 0))
    (hedge : ∀ k, D.knotMap.edge (v k, i + 1) = (v (k + 1), i))
    (hface : ∀ c, D.knotDraw.cornerRegion D.knotMap c =
      D.knotDraw.cornerRegion D.knotMap (v 0, i) ↔ ∃ k, c = (v k, i)) :
    Nonempty (S.ScharlemannCycle L.level L.dualLevel) := by
  classical
  have : Fact (1 < p) := ⟨hp⟩
  set A := (coreCircle S.tube)ᶜ ∩ {x | L.dualLevel.side (S.map x) = 0}
  set G := D.knotDraw with hG
  have hpos := one_lt_knot_positions (L := L)
  obtain ⟨g, hgc, hgi, hball, hsphere, hang⟩ := G.exists_disc_of_cycle D.base_knotDraw
    (fun _ => rfl) D.before_rotation_knotDraw hpos hv hsign hedge hface
  have hR : g '' ball 0 1 ⊆ G.carrierᶜ := hball ▸ connectedComponentIn_subset _ _
  have htube : ∀ j w, ‖w‖ < 1 →
      L.level.collar (G.chart j (mirror (D.knotSide j) (2 * w)), 0) =
        S.tube (Circle.exp (D.knotAngle j.val), w) := fun j w hw => by
    rw [D.collar_knotDraw j _ (by simp; linarith), mul_div_cancel_left₀ w two_ne_zero]
  have hlevel : ∀ z w, ‖w‖ < 1 → S.tube (z, w) ∈ range (fun x => L.level.collar (x, 0)) →
      z ∈ L.level.points := fun z w hw h =>
    (L.level.tube_mem_iff z w hw.le).1 ((L.level.side_eq_zero_iff _).2 h)
  -- the vertices and the beginnings of their corners
  let z : ZMod p → Circle := fun k => Circle.exp (D.knotAngle (v k).val)
  let c : ZMod p → Circle := fun k => D.dir (v k) (startPos i)
  let first : Circle := Circle.exp (D.dualAngle (startPos i).val)
  let δ : ℝ := D.cornerWidth i / S.framing.natAbs
  have hzc : ∀ k, first * c k ^ S.framing = z k := fun k => by
    rw [show first = z k * c k ^ (-S.framing) from (D.exp_mul_dir_zpow (v k) (startPos i)).symm,
      mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hzinj : Injective z := fun a b h => hv (by simpa using D.knot_lift.exp_eq_iff.1 h)
  have hcinj : Injective c := fun a b h => hzinj (by rw [← hzc, ← hzc, h])
  let corners : Finset Circle := Finset.univ.image c
  have hzs : ∀ {x}, x ∈ corners.image (fun u => first * u ^ S.framing) ↔ ∃ k, z k = x :=
      fun {x} => by
    simp [corners, hzc]
  have hsectors : ∀ {k w},
      w ∈ sectors (cycleAngles S.framing first (D.cornerWidth i) corners (z k)) ↔
      ∃ r : ℝ, 0 < r ∧ ∃ t ∈ Ioo 0 δ, w = (r : ℂ) * (c k * Circle.exp t : Circle) := by
    intro k w
    rw [mem_sectors_cycleAngles]
    constructor
    · rintro ⟨u, hu, huz, h⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      rwa [hzinj ((hzc j).symm.trans huz)] at h
    · exact fun h => ⟨c k, Finset.mem_image_of_mem _ (Finset.mem_univ k), hzc k, h⟩
  have hwedge : ∀ k (w : ℂ), mirror (D.knotSide (v k)) (2 * w) ∈
      G.wedge (D.knotMap.after.symm (v k, i)) ↔
      1 / 2 < ‖w‖ ∧ ‖w‖ < 1 ∧
        w ∈ sectors (cycleAngles S.framing first (D.cornerWidth i) corners (z k)) := by
    intro k w
    rw [D.mirror_wedge, hsectors, norm_mul, RCLike.norm_ofNat]
    refine ⟨fun ⟨h1, h2, r, hr, t, ht, he⟩ => ⟨by linarith, by linarith, r / 2, half_pos hr, t, ht,
      ?_⟩, fun ⟨h1, h2, r, hr, t, ht, he⟩ => ⟨by linarith, by linarith, 2 * r,
      mul_pos two_pos hr, t, ht, ?_⟩⟩
    · show w = _ * ((D.dir (v k) (startPos i) * Circle.exp t : Circle) : ℂ)
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]
      linear_combination (1 / 2 : ℂ) * he
    · rw [he]
      push_cast
      ring
  let shift : ZMod p := if S.framing < 0 then 1 else -1
  let next : Circle → Circle := fun u =>
    if h : ∃ k, c k = u then c (h.choose + shift) else u
  have next_eq : ∀ k, next (c k) = c (k + shift) := fun k => by
    have h : ∃ j, c j = c k := ⟨k, rfl⟩
    simp only [next, dif_pos h]
    rw [hcinj h.choose_spec]
  have hdual := D.exp_dualAngle_add_one i
  refine ⟨{
    first := first
    width := D.cornerWidth i
    width_pos := D.cornerWidth_pos i
    width_lt := D.cornerWidth_lt i
    first_mem := D.dual_lift.mem _
    last_mem := ?_
    gap := ?_
    corners := corners
    one_lt_card := by
      rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, ZMod.card]; exact hp
    face :=
      { end_mem := ?_
        level := L.level.points
        tube_mem_level := hlevel
        tube_mem := ?_
        disc := g
        continuousOn_disc := hgc
        injOn_disc := hgi
        disc_tube := ?_
        tube_disc := ?_
        disc_rim := ?_
        disc_circles := ?_
        side := ?_ }
    next := next
    next_mem := ?_
    next_ne := ?_
    edge := ?_ }⟩
  · rcases S.framing_ne_zero.lt_or_gt with h | h
    · rw [show first = Circle.exp (D.dualAngle i.val) by simp only [first, startPos, if_pos h],
        ← Circle.exp_add, Int.sign_eq_neg_one_of_neg h]
      convert D.dual_lift.mem (i.val + 1) using 2
      simp [cornerWidth]
    · rw [show first = Circle.exp (D.dualAngle (i.val + 1)) by
          simp only [first, startPos, if_neg h.not_gt, hdual],
        ← Circle.exp_add, Int.sign_eq_one_of_pos h]
      convert D.dual_lift.mem (i.val : ℤ) using 2
      simp [cornerWidth]
  · intro t ht
    rcases S.framing_ne_zero.lt_or_gt with h | h
    · rw [show first = Circle.exp (D.dualAngle i.val) by simp only [first, startPos, if_pos h],
        ← Circle.exp_add, Int.sign_eq_neg_one_of_neg h]
      refine D.dual_lift.notMem_of_mem_Ioo (j := i.val) ⟨?_, ?_⟩ <;>
        simp [cornerWidth] at ht ⊢ <;> linarith [ht.1, ht.2]
    · rw [show first = Circle.exp (D.dualAngle (i.val + 1)) by
          simp only [first, startPos, if_neg h.not_gt, hdual],
        ← Circle.exp_add, Int.sign_eq_one_of_pos h]
      refine D.dual_lift.notMem_of_mem_Ioo (j := i.val) ⟨?_, ?_⟩ <;>
        simp [cornerWidth] at ht ⊢ <;> linarith [ht.1, ht.2]
  · intro x hx q hq r hr
    obtain ⟨k, rfl⟩ := hzs.1 hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hu, huz⟩ := Finset.mem_filter.1 hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    obtain rfl := hzinj ((hzc j).symm.trans huz)
    rw [Circle.exp_arg, Circle.exp_add, Circle.exp_arg, ← D.dir_stopPos]
    exact ⟨D.radius_mem_trace _ _ hr, D.radius_mem_trace _ _ hr⟩
  · intro x hx w hw
    obtain ⟨k, rfl⟩ := hzs.1 hx
    exact (L.level.side_eq_zero_iff _).1 ((L.level.tube_mem_iff _ w hw).2 (D.knot_lift.mem _))
  · intro x hx u w hw he
    obtain ⟨j, rfl⟩ := D.knot_lift.range_exp.symm.subset (hlevel u w hw ⟨_, he⟩)
    obtain ⟨l, hl⟩ : ∃ l : ZMod L.level.points.card, (j : ZMod L.level.points.card) = l := ⟨_, rfl⟩
    have hj : Circle.exp (D.knotAngle j) = Circle.exp (D.knotAngle l.val) :=
      D.knot_lift.exp_eq_iff.2 (by simp [hl])
    simp only [hj] at he ⊢
    have hgx : g x = G.chart l (mirror (D.knotSide l) (2 * w)) :=
      congrArg Prod.fst (L.level.collar_isOpenEmbedding.injective (he.trans (htube l w hw).symm))
    set u := mirror (D.knotSide l) (2 * w)
    have hu2 : u ∈ ball (0 : ℂ) 2 := by simp [u]; linarith
    have hoff : G.chart l u ∉ G.carrier := hgx ▸ hR (mem_image_of_mem g hx)
    have hu1 : 1 < ‖u‖ := by
      by_contra! hle
      exact hoff (Or.inl (mem_iUnion.2 ⟨l, u, mem_closedBall_zero_iff.2 hle, rfl⟩))
    obtain ⟨e, hel, hue⟩ := G.exists_mem_wedge ⟨(l, 0), D.base_knotDraw _⟩ hu2 hu1
      fun e he' hue => hoff <| Or.inr ((G.chart_mem_arcs l u hu2).2
        ⟨e, ‖u‖, he', ⟨hu1.le, mem_ball_zero_iff.1 hu2⟩, hue⟩)
    have hsec : G.sector e = G.cornerRegion D.knotMap (v 0, i) := by
      have h1 := G.chart_wedge_subset_sector e (mem_image_of_mem _ hue)
      rw [hel] at h1
      have h2 : G.chart l u ∈ G.sector (D.knotMap.after.symm (v 0, i)) :=
        hgx ▸ hball.subset (mem_image_of_mem g hx)
      exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    obtain ⟨k, hk⟩ := (hface (D.knotMap.after e)).1
      (Subtype.ext ((G.cornerRegion_after e).trans hsec))
    obtain rfl : e = D.knotMap.after.symm (v k, i) := by rw [← hk, Equiv.symm_apply_apply]
    obtain rfl : l = v k := hel.symm.trans (D.base_knotDraw _)
    obtain ⟨h1, -, h⟩ := (hwedge k w).1 hue
    exact ⟨hzs.2 ⟨k, rfl⟩, h, h1⟩
  · intro x hx w hws hw1 hw2
    obtain ⟨k, rfl⟩ := hzs.1 hx
    have h := G.chart_wedge_subset_sector _ (mem_image_of_mem _ ((hwedge k w).2 ⟨hw1, hw2, hws⟩))
    have hb : G.base (D.knotMap.after.symm (v k, i)) = v k := D.base_knotDraw _
    have hsec : G.sector (D.knotMap.after.symm (v k, i)) = g '' ball 0 1 :=
      (congrArg Subtype.val ((hface (v k, i)).2 ⟨k, rfl⟩)).trans hball.symm
    rw [hsec, hb] at h
    obtain ⟨y, hy, hye⟩ := h
    exact ⟨y, hy, by show L.level.collar (g y, 0) = _; rw [hye, htube _ w hw2]⟩
  · intro x hx
    have h := hsphere.subset (mem_image_of_mem g hx)
    obtain ⟨k, ⟨t, ht, h⟩ | ⟨φ, -, h⟩⟩ := mem_iUnion.1 h
    · refine Or.inl (h ▸ ⟨D.arc_notMem _ t ht, ?_⟩)
      obtain ⟨e, he⟩ := D.pair.surjective (v k, i + 1)
      rw [← he]
      exact (L.dualLevel.side_eq_zero_iff _).2 ⟨_, (D.map_arc e t ht).symm⟩
    refine Or.inr ⟨z k, hzs.2 ⟨k, rfl⟩, mirror (D.knotSide (v k)) (Complex.exp
      ((φ : ℝ) * Complex.I) * G.point (D.knotMap.after.symm (v k, i))) / 2, ?_, ?_⟩
    · simp [G.norm_point, Complex.norm_exp_ofReal_mul_I]; norm_num
    · rw [← htube _ _ (by simp [G.norm_point, Complex.norm_exp_ofReal_mul_I]; norm_num), ← h,
        mul_div_cancel₀ _ two_ne_zero, PropertyR.mirror_mirror, SphereGraph.cornerPoint,
        D.base_knotDraw]
      rfl
  · intro x hx hcl
    obtain ⟨F, hF, hFeq⟩ := continuousOn_iff_isClosed.1 hgc _ D.isClosed_knotCircles
    have hsub : ball 0 1 ∩ (fun y => L.level.collar (g y, 0)) ⁻¹' A ⊆ F ∩ closedBall 0 1 :=
      fun y hy => hFeq ▸ ⟨⟨hy.2, hR (mem_image_of_mem g hy.1)⟩, ball_subset_closedBall hy.1⟩
    have h := hFeq.symm ▸ closure_minimal hsub (hF.inter isClosed_closedBall) hcl
    refine h.1.2 ?_
    obtain ⟨k, hk | ⟨φ, -, hk⟩⟩ := mem_iUnion.1 (hsphere.subset (mem_image_of_mem g hx))
    · exact Or.inr (subset_iUnion (fun d => G.arc d '' Icc 0 1) _ hk)
    · exact hk ▸ Or.inl (mem_iUnion.2 ⟨_, G.cornerPoint_mem_disc _ φ⟩)
  · have hev := fun k => L.level.eventually_collar_side S.seifert.1.isOpenEmbedding.continuous
      (D.knot_lift.mem ((v k).val : ℤ))
    have hcross : ∀ k, L.level.crossingSign (z k) = L.level.crossingSign (z 0) := fun k => by
      refine (D.knotSide_eq_iff _ _).1 ?_
      have := hsign k
      revert this
      simp only [knotMap_sign, knotSign]
      cases D.knotSide (v k) <;> cases D.knotSide (v 0) <;> simp
    rcases Int.units_eq_one_or (L.level.crossingSign (z 0)) with h | h
    · refine Or.inl fun x hx => ?_
      obtain ⟨k, rfl⟩ := hzs.1 hx
      exact (hev k).mono fun t ht q hq => (ht q hq).1 ((hcross k).trans h)
    · refine Or.inr fun x hx => ?_
      obtain ⟨k, rfl⟩ := hzs.1 hx
      exact (hev k).mono fun t ht q hq => (ht q hq).2 ((hcross k).trans h)
  · intro u hu
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    rw [next_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro u hu h
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    rw [next_eq] at h
    have := add_eq_left.1 (hcinj h)
    simp only [shift] at this
    split_ifs at this <;> simp at this
  · intro u hu
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    have harc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
        L.level.collar (G.arc (v j, i + 1) t, 0) ∈ A := fun j t ht => by
      refine ⟨D.arc_notMem _ t ht, ?_⟩
      obtain ⟨e, he⟩ := D.pair.surjective (v j, i + 1)
      rw [← he]
      exact (L.dualLevel.side_eq_zero_iff _).2 ⟨_, (D.map_arc e t ht).symm⟩
    have hends : ∀ j α β, g (Circle.exp α : ℂ) = G.arc (v j, i + 1) 0 →
        g (Circle.exp β : ℂ) = G.arc (v j, i + 1) 1 →
        L.level.collar (g (Circle.exp α : ℂ), 0) =
            S.tube (z j, ((1 / 2 : ℝ) : ℂ) * D.dir (v j) (i + 1)) ∧
          L.level.collar (g (Circle.exp β : ℂ), 0) =
            S.tube (z (j + 1), ((1 / 2 : ℝ) : ℂ) * D.dir (v (j + 1)) i) := fun j α β hα hβ => by
      rw [hα, hβ, G.arc_zero, G.arc_one, show G.flip (v j, i + 1) = (v (j + 1), i) from hedge j,
        D.base_knotDraw, D.base_knotDraw, D.collar_point, D.collar_point]
      exact ⟨rfl, rfl⟩
    rw [next_eq, hzc, hzc, ← D.dir_stopPos]
    by_cases h : S.framing < 0
    · obtain ⟨α, β, hα, hβ, hI⟩ := hang k
      obtain ⟨h1, h2⟩ := hends k α β hα hβ
      refine ⟨α, β, ?_, ?_, fun t ht => ?_⟩
      · simpa [stopPos, h] using h1
      · simpa [startPos, shift, c, h] using h2
      · obtain ⟨s, hs, he⟩ := hI t ht
        show L.level.collar (g _, 0) ∈ A
        exact he ▸ harc k s hs
    · obtain ⟨α, β, hα, hβ, hI⟩ := hang (k - 1)
      obtain ⟨h1, h2⟩ := hends (k - 1) α β hα hβ
      refine ⟨β, α, ?_, ?_, fun t ht => ?_⟩
      · simpa [stopPos, h] using h2
      · simpa [startPos, shift, c, h, ← sub_eq_add_neg] using h1
      · obtain ⟨s, hs, he⟩ := hI t (uIcc_comm α β ▸ ht)
        show L.level.collar (g _, 0) ∈ A
        exact he ▸ harc (k - 1) s hs

end SurgeryPair.GoodLevels.Drawing

end Canon.GordonLuecke

end
