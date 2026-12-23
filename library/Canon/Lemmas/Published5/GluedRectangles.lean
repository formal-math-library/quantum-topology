/-
Real functions on the rectangles of all heights, in the coordinate of the disk.
-/
import Canon.Lemmas.Published5.GluedParameter
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Functions on rectangles in the coordinate of the disk
-/

open Complex HeegaardFloer FloerAnalysis
open Filter Metric
open scoped ContDiff Topology Real

noncomputable section

namespace Published5.GluedParameter

variable {F : Fin 4 → Fin 4 → ℝ → ℝ}

/-! ### The disk -/

/-- The coordinate of the fourth vertex. -/
theorem halfPlanePoint_fourthVertex (h : ℝ) :
    halfPlanePoint (fourthVertex h) = Real.exp (-(π * h)) := by
  have e1 : π * I * (h * I) = (-(π * h) : ℝ) := by
    push_cast
    linear_combination (π * h : ℂ) * I_mul_I
  have e2 : fourthVertex h = stripMap (h * I) := by
    rw [fourthVertex, HeegaardFloer.stripPoint, stripMap]
    simp only [ofReal_zero, zero_add]
    rw [show (π : ℂ) * I * (h * I) = I * π * (I * h) by ring]
  rw [e2, halfPlanePoint_stripMap, e1, ofReal_exp]
  rw [e1, ← ofReal_exp]
  intro h
  have h := congrArg im h
  rw [add_im, ofReal_im, I_im, zero_im, zero_add] at h
  exact one_ne_zero h

/-- The coordinate is injective. -/
theorem eq_of_eq {v z : ℂ} (hz : z ≠ -I) (hv : v ≠ -I) (h : halfPlanePoint z = halfPlanePoint v) :
    z = v := by
  rw [eq_of_halfPlanePoint hz, h, ← eq_of_halfPlanePoint hv]

/-- At the vertex `-i`, which has the coordinate `∞`, the formula gives zero. -/
theorem halfPlanePoint_neg_I : halfPlanePoint (-I) = 0 := by
  rw [halfPlanePoint, show 1 - I * -I = 0 by linear_combination I_mul_I, div_zero]

/-- The coordinate of the vertex `-1`. -/
theorem halfPlanePoint_neg_one : halfPlanePoint (-1) = 1 := by
  rw [halfPlanePoint, div_eq_one_iff_eq fun h => by simpa using congrArg re h]
  linear_combination -I_mul_I

/-- The coordinate of the point `1`. -/
theorem halfPlanePoint_one : halfPlanePoint 1 = -1 := by
  rw [halfPlanePoint, mul_one, div_eq_iff fun h => by simpa using congrArg re h]
  linear_combination I_mul_I

/-- The coordinates of the points of the disk that are no vertices of the triangle. -/
theorem halfPlanePoint_mem {z : ℂ} (hz : z ∈ puncturedTriangle) :
    halfPlanePoint z ∈ halfPlane \ {0, 1} := by
  have h1 : z ≠ -I := fun h => hz.2 (Or.inl h)
  have hn : 1 + I * z ≠ 0 := fun h =>
    hz.2 (Or.inr (Or.inr (show z = I by linear_combination (-I) * h + z * I_mul_I)))
  refine ⟨?_, fun h => h.elim
    (div_ne_zero (mul_ne_zero I_ne_zero hn) (one_sub_I_mul_ne_zero h1)) fun h => ?_⟩
  · change 0 ≤ (halfPlanePoint z).im
    rw [im_halfPlanePoint]
    refine div_nonneg (sub_nonneg.2 ?_) (normSq_nonneg _)
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz.1)
  · exact hz.2 (Or.inr (Or.inl (eq_of_eq h1 (fun h => by simpa using congrArg re h)
      (Eq.trans h halfPlanePoint_neg_one.symm))))

/-- The coordinates of the points of the disk that are no vertices of the rectangle. -/
theorem mem_domain {h : ℝ} {z : ℂ} (hh : 0 < h) (hz : z ∈ puncturedTriangle)
    (h4 : z ≠ fourthVertex h) : (Real.exp (-(π * h)), halfPlanePoint z) ∈ domain := by
  have hw := halfPlanePoint_mem hz
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hh)), hw.1,
    fun h => hw.2 (Or.inl h), fun h => hw.2 (Or.inr h), fun h' => h4 (eq_of_eq
      (fun h => hz.2 (Or.inl h)) (fun h'' => ?_) (h'.trans (halfPlanePoint_fourthVertex _).symm))⟩
  have h2 := halfPlanePoint_fourthVertex h
  rw [h'', halfPlanePoint_neg_I] at h2
  exact (Real.exp_pos _).ne (by exact_mod_cast h2)

/-- The coordinate is smooth but at its pole. -/
theorem contDiffOn_halfPlanePoint : ContDiffOn ℝ ∞ halfPlanePoint {-I}ᶜ := fun z hz => by
  have h1 : ContDiffAt ℂ ∞ (fun z => I * (1 + I * z)) z := by fun_prop
  have h2 : ContDiffAt ℂ ∞ (fun z => 1 - I * z) z := by fun_prop
  exact ((h1.div h2 (one_sub_I_mul_ne_zero hz) : ContDiffAt ℂ ∞ halfPlanePoint z).restrict_scalars
    ℝ).contDiffWithinAt

/-- The incoming ends in the coordinate. -/
theorem mem_incomingEnd_iff {T : ℝ} {z : ℂ} (hz : z ≠ -I) :
    z ∈ incomingEnd T ↔ Real.exp (π * T) < ‖halfPlanePoint z‖ := by
  rw [halfPlanePoint, norm_div, norm_mul, norm_I, one_mul,
    lt_div_iff₀ (norm_pos_iff.2 (one_sub_I_mul_ne_zero hz))]
  rfl

/-- The outgoing ends in the coordinate. -/
theorem mem_outgoingEnd_iff {T : ℝ} {z : ℂ} (hz : z ≠ -I) :
    z ∈ outgoingEnd T ↔ ‖halfPlanePoint z‖ < (Real.exp (π * T))⁻¹ := by
  rw [halfPlanePoint, norm_div, norm_mul, norm_I, one_mul, inv_eq_one_div,
    div_lt_div_iff₀ (norm_pos_iff.2 (one_sub_I_mul_ne_zero hz)) (Real.exp_pos _), one_mul, mul_comm]
  rfl

/-- Ends of greater size are smaller. -/
theorem incomingEnd_anti {T T' : ℝ} (h : T ≤ T') : incomingEnd T' ⊆ incomingEnd T := fun _ hz =>
  (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h Real.pi_pos.le))
    (norm_nonneg _)).trans_lt hz

/-- The end at the upper vertex, in terms of the antipode. -/
theorem neg_mem_incomingEnd_iff {T : ℝ} {z : ℂ} : -z ∈ incomingEnd T ↔ z ∈ outgoingEnd T := by
  simp [outgoingEnd, incomingEnd, ← sub_eq_add_neg]

/-- A size of the ends for which the cut-off functions are constant. -/
theorem two_hundred_lt : 200 < Real.exp (π * 2) := by
  have h1 : Real.exp 6 < Real.exp (π * 2) := Real.exp_lt_exp.2 (by linarith [Real.pi_gt_three])
  have h2 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : (2.7 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
  norm_num at h3
  linarith

/-- The points of the incoming end of size two have far coordinates. -/
theorem le_norm_of_mem {z : ℂ} (hz : z ≠ -I) (h : z ∈ incomingEnd 2) : 200 ≤ ‖halfPlanePoint z‖ :=
  two_hundred_lt.le.trans ((mem_incomingEnd_iff hz).1 h).le

/-- The points of the outgoing end of size two have small coordinates. -/
theorem norm_le_of_mem {z : ℂ} (hz : z ≠ -I) (h : z ∈ outgoingEnd 2) :
    ‖halfPlanePoint z‖ ≤ 1 / 200 := by
  refine ((mem_outgoingEnd_iff hz).1 h).le.trans ?_
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) two_hundred_lt.le

/-- The quarter turn carries the vertex `-1` to `-i`. -/
theorem I_mul_ne {z : ℂ} (hz : z ≠ -1) : I * z ≠ -I := fun h =>
  hz (by linear_combination (-I) * h + (z + 1) * I_mul_I)

/-- The function over the triangle in the coordinate of the disk. -/
def overTriangle (f g k : ℝ → ℝ) (z : ℂ) : ℝ := triangle f g k (halfPlanePoint z)

/-- The function over the rectangles of all heights in the coordinate of the disk. -/
def overRectangle (F : Fin 4 → Fin 4 → ℝ → ℝ) (h : ℝ) (z : ℂ) : ℝ :=
  rectangle F (Real.exp (-(π * h))) (halfPlanePoint z)

/-- The rectangles of all heights without their vertices. -/
def disks : Set (ℝ × ℂ) := {p | 0 < p.1 ∧ p.2 ∈ puncturedTriangle ∧ p.2 ≠ fourthVertex p.1}

/-- The vertices one by one. -/
theorem mem_disks_iff {p : ℝ × ℂ} : p ∈ disks ↔
    0 < p.1 ∧ ‖p.2‖ ≤ 1 ∧ p.2 ∉ ({-I, -1, fourthVertex p.1, I} : Set ℂ) := by
  simp only [disks, puncturedTriangle, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_sdiff, mem_closedBall_zero_iff]
  tauto

/-- The function over the rectangles is smooth away from the vertices. -/
theorem contDiffOn_overRectangle (hF : ∀ i j, ContDiff ℝ ∞ (F i j)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => overRectangle F p.1 p.2) disks := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.exp (-(π * p.1)) := by fun_prop
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => halfPlanePoint p.2) disks :=
    contDiffOn_halfPlanePoint.comp contDiffOn_snd fun p hp h => hp.2.1.2 (Or.inl h)
  exact ContDiffOn.comp (g := fun p : ℝ × ℂ => rectangle F p.1 p.2)
    (f := fun p : ℝ × ℂ => (Real.exp (-(π * p.1)), halfPlanePoint p.2)) (contDiffOn_rectangle hF)
    (h1.contDiffOn.prodMk h2) fun p hp => mem_domain hp.1 hp.2.1 hp.2.2

/-- The function over the triangle is smooth away from the vertices. -/
theorem contDiffOn_overTriangle {f g k : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : ContDiff ℝ ∞ k) : ContDiffOn ℝ ∞ (overTriangle f g k) puncturedTriangle :=
  ContDiffOn.comp (g := triangle f g k) (contDiffOn_triangle hf hg hk)
    (contDiffOn_halfPlanePoint.mono fun _ hz h => hz.2 (Or.inl h)) fun _ hz => halfPlanePoint_mem hz

/-- The values over the triangle near its vertices. -/
theorem overTriangle_eq {f g k : ℝ → ℝ} {z : ℂ} (hz : z ∈ puncturedTriangle) :
    (z ∈ incomingEnd 2 → overTriangle f g k z = f (stripCoordinate z)) ∧
      (I * z ∈ incomingEnd 2 → overTriangle f g k z = g (stripCoordinate (I * z))) ∧
      (z ∈ outgoingEnd 2 → overTriangle f g k z = k (stripCoordinate z)) := by
  have h1 : z ≠ -I := fun h => hz.2 (Or.inl h)
  refine ⟨fun h => triangle_eq.1 (le_norm_of_mem h1 h), fun h => ?_,
    fun h => triangle_eq.2.2 (norm_le_of_mem h1 h)⟩
  have h3 := le_norm_of_mem (I_mul_ne fun h => hz.2 (Or.inr (Or.inl h))) h
  rw [halfPlanePoint_I_mul h1] at h3
  refine (triangle_eq.2.1 h3).trans ?_
  rw [← halfPlanePoint_I_mul h1]
  rfl

/-! ### The ends of the rectangles -/

variable {h : ℝ} {z : ℂ}

/-- Moving down carries no other point to `-i`. -/
theorem moveDown_ne (hz : z ≠ -I) : moveDown h z ≠ -I := fun e => by
  have hd : 1 + I * Real.tanh (π * h / 2) * z ≠ 0 := fun h0 => by
    rw [moveDown, h0, div_zero] at e
    simpa using congrArg im e
  rw [moveDown, div_eq_iff hd] at e
  have h1 : (z + I) * (1 - Real.tanh (π * h / 2) : ℝ) = 0 := by
    push_cast at e ⊢
    linear_combination e - Complex.tanh (π * h / 2) * z * I_mul_I
  rcases mul_eq_zero.1 h1 with h1 | h1
  · exact hz (eq_neg_of_add_eq_zero_left h1)
  · linarith [ofReal_eq_zero.1 h1, (abs_lt.1 (Real.abs_tanh_lt_one (π * h / 2))).2]

/-- The fourth vertex is the only point that is carried to `-i`. -/
theorem vertexTurn_ne (hz : (h, z) ∈ disks) : vertexTurn h z ≠ -I := fun e => by
  have e1 : moveDown h z = -1 := by
    by_contra h1
    exact I_mul_ne h1 e
  have h1 := halfPlanePoint_moveDown h (mem_closedBall_zero_iff.1 hz.2.1.1)
  rw [e1, halfPlanePoint_neg_one, eq_comm,
    div_eq_one_iff_eq (ofReal_ne_zero.2 (Real.exp_pos _).ne')] at h1
  exact (mem_domain hz.1 hz.2.1 hz.2.2).2.2.2.2.2 h1

/-- The coordinate at the fourth vertex. -/
theorem halfPlanePoint_vertexTurn (hz : (h, z) ∈ disks) : halfPlanePoint (vertexTurn h z) =
    turn (halfPlanePoint z / Real.exp (-(π * h))) := by
  rw [vertexTurn, halfPlanePoint_I_mul (moveDown_ne fun h => hz.2.1.2 (Or.inl h)),
    halfPlanePoint_moveDown h (mem_closedBall_zero_iff.1 hz.2.1.1)]

/-- A bound for the sizes of the ends. -/
def size (q : ℝ) : ℝ := 200 / dual q + (200 + shift q) / slope q + 200 / q + 200

/-- The bound is continuous. -/
theorem continuousAt_size {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ContinuousAt size q := by
  have hd := (contDiffOn_dual.contDiffAt (Ioi_mem_nhds h0)).continuousAt
  have hs := (contDiffOn_slope.contDiffAt (Ioi_mem_nhds h0)).continuousAt
  have ht := (contDiffOn_shift.contDiffAt (Ioi_mem_nhds h0)).continuousAt
  exact (((continuousAt_const.div hd (dual_mem h0 h1).1.ne').add ((continuousAt_const.add ht).div hs
    (slope_pos h0 h1).ne')).add (continuousAt_const.div continuousAt_id h0.ne')).add
      continuousAt_const

/-- The upper ends, up to sign, of the strips that have the four vertices as lower ends.  Only the
one for the vertex `fourthVertex h` moves. -/
def otherEnd (k : Fin 4) (h : ℝ) : ℝ :=
  if k = 2 then shift (Real.exp (-(π * h))) / slope (Real.exp (-(π * h))) else 0

/-- The upper ends depend smoothly on the height. -/
theorem contDiffOn_otherEnd (k : Fin 4) : ContDiffOn ℝ ∞ (otherEnd k) (Set.Ioi 0) := by
  unfold otherEnd
  split_ifs
  swap
  · exact contDiffOn_const
  have h1 : ContDiffOn ℝ ∞ (fun h => Real.exp (-(π * h))) (Set.Ioi 0) :=
    (show ContDiff ℝ ∞ fun h => Real.exp (-(π * h)) by fun_prop).contDiffOn
  exact (contDiffOn_shift.comp h1 fun _ _ => Real.exp_pos _).div (contDiffOn_slope.comp h1
    fun _ _ => Real.exp_pos _) fun h hh => (slope_pos (Real.exp_pos _) (Real.exp_lt_one_iff.2
      (neg_lt_zero.2 (mul_pos Real.pi_pos hh)))).ne'

/-- The values near the four vertices. -/
theorem exists_overRectangle_eq (F : Fin 4 → Fin 4 → ℝ → ℝ) {h₀ : ℝ} (hh : 0 < h₀) :
    ∃ T, ∀ᶠ h in 𝓝 h₀, ∀ z, (h, z) ∈ disks →
      (z ∈ incomingEnd T →
        overRectangle F h z = F 0 1 (angle (halfPlanePoint z + otherEnd 0 h))) ∧
      (I * z ∈ incomingEnd T →
        overRectangle F h z = F 1 2 (angle (halfPlanePoint (I * z) + otherEnd 1 h))) ∧
      (vertexTurn h z ∈ incomingEnd T →
        overRectangle F h z = F 2 3 (angle (halfPlanePoint (vertexTurn h z) + otherEnd 2 h))) ∧
      (-z ∈ incomingEnd T →
        overRectangle F h z = F 0 3 (1 - angle (halfPlanePoint (-z) + otherEnd 3 h))) := by
  have hq : ∀ h > 0, Real.exp (-(π * h)) < 1 := fun h hh =>
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hh))
  have hc : ContinuousAt (fun h => size (Real.exp (-(π * h)))) h₀ :=
    ContinuousAt.comp (g := size) (continuousAt_size (Real.exp_pos _) (hq h₀ hh)) (by fun_prop)
  refine ⟨Real.log (size (Real.exp (-(π * h₀))) + 1) / π, ?_⟩
  filter_upwards [hc.eventually_lt_const (lt_add_one _), Ioi_mem_nhds hh] with h h1 h2 z hz
  have hdom := mem_domain hz.1 hz.2.1 hz.2.2
  have e3 := halfPlanePoint_vertexTurn hz
  have hz1 : z ≠ -I := fun h => hz.2.1.2 (Or.inl h)
  have hz2 : I * z ≠ -I := I_mul_ne fun h => hz.2.1.2 (Or.inr (Or.inl h))
  have e2 := halfPlanePoint_I_mul hz1
  have hw := halfPlanePoint_mem hz.2.1
  have o : ∀ k : Fin 4, k ≠ 2 → otherEnd k h = 0 := fun k h => if_neg h
  rw [o 0 (by decide), o 1 (by decide), o 3 (by decide), otherEnd, if_pos rfl, overRectangle, e2,
    e3, neg_mem_incomingEnd_iff, ofReal_zero, add_zero, add_zero, add_zero, halfPlanePoint_neg,
    angle_neg_inv hw.1 fun h => hw.2 (Or.inl h), sub_sub_cancel]
  generalize Real.exp (-(π * h)) = q at h1 hdom e3 ⊢
  obtain ⟨q0, q1, -, -, w1, wq⟩ := hdom
  obtain ⟨d0, d1⟩ := dual_mem q0 q1
  obtain ⟨a0, a1⟩ := flatness_mem q
  have s0 := slope_pos q0 q1
  have t0 := shift_nonneg q0
  have p1 : 0 ≤ 200 / dual q := by positivity
  have p2 : 0 ≤ (200 + shift q) / slope q := by positivity
  have p3 : 0 ≤ 200 / q := by positivity
  have hT : π * (Real.log (size (Real.exp (-(π * h₀))) + 1) / π) =
      Real.log (size (Real.exp (-(π * h₀))) + 1) := by field_simp
  have hE : Real.exp (π * (Real.log (size (Real.exp (-(π * h₀))) + 1) / π)) =
      size (Real.exp (-(π * h₀))) + 1 := by
    rw [hT, Real.exp_log]
    rw [size] at h1
    linarith
  rw [size] at h1
  obtain ⟨r1, r2, r3, r4⟩ := rectangle_eq (F := F) q0 q1 w1 wq
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (mem_incomingEnd_iff hz1).1 h
    exact r1 (by linarith)
  · have := (mem_incomingEnd_iff hz2).1 h
    rw [e2, hE] at this
    rw [r2 ((div_le_iff₀' d0).1 (by linarith)), second, angle_mul (by nlinarith)]
  · have := (mem_incomingEnd_iff (vertexTurn_ne hz)).1 h
    rw [e3, hE] at this
    have h3 : 200 + shift q ≤ slope q * ‖turn (halfPlanePoint z / q)‖ :=
      (div_le_iff₀' s0).1 (by linarith)
    have h4 : third q (halfPlanePoint z) =
        slope q * (turn (halfPlanePoint z / q) + (shift q / slope q : ℝ)) := by
      rw [third, mul_add, ← ofReal_mul, mul_div_cancel₀ _ s0.ne']
    have h5 := norm_sub_norm_le (slope q * turn (halfPlanePoint z / q)) (-(shift q : ℂ))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_real, norm_real, Real.norm_of_nonneg s0.le,
      Real.norm_of_nonneg t0] at h5
    rw [r3 (by rw [third]; linarith), h4, angle_mul s0]
  · have := (mem_outgoingEnd_iff hz1).1 h
    rw [hE] at this
    have h3 := this.trans_le (inv_anti₀ (by positivity : 0 < 200 / q) (by linarith))
    rw [inv_div, lt_div_iff₀ (by norm_num)] at h3
    have h4 : ‖halfPlanePoint z / q‖ ≤ 1 / 200 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg q0.le, div_le_iff₀ q0]
      linarith
    rw [r4 h4, fourth, div_eq_inv_mul, ← ofReal_inv, angle_mul (inv_pos.2 (by nlinarith))]

/-- A tall rectangle has the values of two triangles. -/
theorem overRectangle_eq_tall (F : Fin 4 → Fin 4 → ℝ → ℝ) (hh : Real.exp (-(π * h)) ≤ 1 / 4)
    (hz : (h, z) ∈ disks) :
    (moveDown h z ∈ incomingEnd 2 →
      overRectangle F h z = overTriangle (F 0 1) (F 1 2) (F 0 2) z) ∧
      (z ∈ outgoingEnd 2 →
        overRectangle F h z = overTriangle (F 0 2) (F 2 3) (F 0 3) (moveDown h z)) := by
  have e1 := halfPlanePoint_moveDown h (mem_closedBall_zero_iff.1 hz.2.1.1)
  have hz1 : z ≠ -I := fun h => hz.2.1.2 (Or.inl h)
  obtain ⟨r1, r2⟩ := rectangle_eq_tall (F := F) (w := halfPlanePoint z) (Real.exp_pos _) hh
  refine ⟨fun h' => r1 ?_, fun h' => (r2 ?_).trans (by rw [overTriangle, e1])⟩
  · rw [← e1]
    exact le_norm_of_mem (moveDown_ne hz1) h'
  · exact norm_le_of_mem hz1 h'

/-- The quarter turn of the modulus. -/
theorem dual_exp (h : ℝ) : dual (Real.exp (-(π * h))) = Real.tanh (π * h / 2) := by
  have h1 : 1 + Real.tanh (π * h / 2) ≠ 0 := by
    linarith [(abs_lt.1 (Real.abs_tanh_lt_one (π * h / 2))).1]
  rw [exp_neg_eq, dual]
  field_simp
  ring

/-- The coordinate of a point of a flat rectangle, turned and moved. -/
theorem halfPlanePoint_moveDown_I_mul {t : ℝ} (ht : Real.exp (π * t) = Real.tanh (π * h / 2))
    (hz : ‖z‖ ≤ 1) (h1 : z ≠ -I) : halfPlanePoint (moveDown t (I * z)) =
      dual (Real.exp (-(π * h))) * turn (halfPlanePoint z) := by
  rw [halfPlanePoint_moveDown t (by simpa using hz), halfPlanePoint_I_mul h1, Real.exp_neg, ht,
    dual_exp, ofReal_inv, div_inv_eq_mul, mul_comm]

/-- A flat rectangle has the values of the two other triangles. -/
theorem overRectangle_eq_flat (F : Fin 4 → Fin 4 → ℝ → ℝ) {t : ℝ}
    (hh : 1 / 2 ≤ Real.exp (-(π * h))) (ht : Real.exp (π * t) = Real.tanh (π * h / 2))
    (hz : (h, z) ∈ disks) :
    (I * z ∈ incomingEnd 2 → overRectangle F h z =
      overTriangle (F 1 2) (F 2 3) (F 1 3) (moveDown t (I * z))) ∧
      (moveDown t (I * z) ∈ outgoingEnd 2 →
        overRectangle F h z = overTriangle (F 0 1) (F 1 3) (F 0 3) z) := by
  have hdom := mem_domain hz.1 hz.2.1 hz.2.2
  have hz1 : z ≠ -I := fun h => hz.2.1.2 (Or.inl h)
  have hz2 : I * z ≠ -I := I_mul_ne fun h => hz.2.1.2 (Or.inr (Or.inl h))
  have e1 := halfPlanePoint_I_mul hz1
  have e2 := halfPlanePoint_moveDown_I_mul ht (mem_closedBall_zero_iff.1 hz.2.1.1) hz1
  obtain ⟨r1, r2⟩ := rectangle_eq_flat (F := F) hh hdom.2.1 hdom.2.2.2.2.1 hdom.2.2.2.2.2
  refine ⟨fun h' => (r1 ?_).trans (by rw [overTriangle, e2]), fun h' => r2 ?_⟩
  · rw [← e1]
    exact le_norm_of_mem hz2 h'
  · rw [← e2]
    exact norm_le_of_mem (moveDown_ne hz2) h'

/-! ### Limits of rectangles -/

/-- Moving down maps the disk to itself. -/
theorem norm_moveDown_le (h : ℝ) (hz : ‖z‖ ≤ 1) : ‖moveDown h z‖ ≤ 1 :=
  norm_diskTranslationFun_le (Real.abs_tanh_lt_one _) hz

/-- The disk without the vertices of the triangle in the coordinate. -/
theorem mem_puncturedTriangle {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ -I)
    (h2 : halfPlanePoint z ≠ 0) (h3 : halfPlanePoint z ≠ 1) : z ∈ puncturedTriangle := by
  refine ⟨mem_closedBall_zero_iff.2 hz, ?_⟩
  rintro (e | e | e)
  · exact h1 e
  · exact h3 ((congrArg halfPlanePoint e).trans halfPlanePoint_neg_one)
  · refine h2 ?_
    rw [show z = I from e, halfPlanePoint, show 1 + I * I = 0 by linear_combination I_mul_I,
      mul_zero, zero_div]

/-- The disk without the vertices of the rectangle in the coordinate. -/
theorem mem_disks_of_ne (hh : 0 < h) (hz : ‖z‖ ≤ 1) (h1 : z ≠ -I)
    (h2 : halfPlanePoint z ≠ 0) (h3 : halfPlanePoint z ≠ 1)
    (h4 : halfPlanePoint z ≠ Real.exp (-(π * h))) : (h, z) ∈ disks :=
  ⟨hh, mem_puncturedTriangle hz h1 h2 h3, fun e =>
    h4 ((congrArg halfPlanePoint e).trans (halfPlanePoint_fourthVertex h))⟩

/-- Points with a coordinate outside the unit circle are no vertices. -/
theorem mem_disks_of_one_lt (hh : 0 < h) (hz : ‖z‖ ≤ 1) (h1 : z ≠ -I)
    (h2 : 1 < ‖halfPlanePoint z‖) : (h, z) ∈ disks := by
  refine mem_disks_of_ne hh hz h1 ?_ ?_ ?_ <;> intro h3 <;> rw [h3] at h2
  · rw [norm_zero] at h2
    linarith
  · rw [norm_one] at h2
    exact h2.false
  · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hh))]

/-- A point of the rectangle, moved down, is a point of the triangle. -/
theorem moveDown_mem (hz : (h, z) ∈ disks) : moveDown h z ∈ puncturedTriangle := by
  have hdom := mem_domain hz.1 hz.2.1 hz.2.2
  have hn := mem_closedBall_zero_iff.1 hz.2.1.1
  have hq : (Real.exp (-(π * h)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have e := halfPlanePoint_moveDown h hn
  exact mem_puncturedTriangle (norm_moveDown_le _ hn) (moveDown_ne fun h => hz.2.1.2 (Or.inl h))
    (e ▸ div_ne_zero hdom.2.2.2.1 hq) fun h' =>
      hdom.2.2.2.2.2 ((div_eq_one_iff_eq hq).1 (e.symm.trans h'))

/-- A point near the second vertex, turned and moved, is a point of the triangle. -/
theorem moveDown_I_mul_mem {t : ℝ} (ht : Real.exp (π * t) = Real.tanh (π * h / 2))
    (hz : (h, z) ∈ disks) (h' : I * z ∈ incomingEnd 0) :
    moveDown t (I * z) ∈ puncturedTriangle := by
  have hdom := mem_domain hz.1 hz.2.1 hz.2.2
  have hz1 : z ≠ -I := fun h => hz.2.1.2 (Or.inl h)
  have hz2 : I * z ≠ -I := I_mul_ne fun h => hz.2.1.2 (Or.inr (Or.inl h))
  have e := halfPlanePoint_moveDown_I_mul ht (mem_closedBall_zero_iff.1 hz.2.1.1) hz1
  rw [mem_incomingEnd_iff hz2, halfPlanePoint_I_mul hz1, mul_zero, Real.exp_zero] at h'
  obtain ⟨d0, -⟩ := dual_mem hdom.1 hdom.2.1
  refine mem_puncturedTriangle (norm_moveDown_le _ (by simpa using hz.2.1.1)) (moveDown_ne hz2) ?_
    fun h1 => hdom.2.2.2.2.2 ?_
  · rw [e]
    exact mul_ne_zero (ofReal_ne_zero.2 d0.ne') (norm_pos_iff.1 (one_pos.trans h'))
  · have h3 := sub_ne_zero.2 hdom.2.2.2.2.1.symm
    have h4 : (1 : ℂ) + Real.exp (-(π * h)) ≠ 0 := by
      exact_mod_cast (add_pos one_pos hdom.1).ne'
    rw [e, dual, turn] at h1
    push_cast at h1 h4 ⊢
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h4 h3)] at h1
    linear_combination h1 / 2

/-- For tall rectangles a point of the triangle lies in the lower part, and moved up in the upper
part. -/
theorem eventually_tall (hz : z ∈ puncturedTriangle) (T : ℝ) : ∀ᶠ h in atTop,
    ((h, z) ∈ disks ∧ moveDown h z ∈ incomingEnd T) ∧
      (h, moveDown (-h) z) ∈ disks ∧ moveDown (-h) z ∈ outgoingEnd T ∧
        moveDown h (moveDown (-h) z) = z := by
  have hw := halfPlanePoint_mem hz
  have hz1 : z ≠ -I := fun h => hz.2 (Or.inl h)
  have hn := mem_closedBall_zero_iff.1 hz.1
  have w0 : halfPlanePoint z ≠ 0 := fun h => hw.2 (Or.inl h)
  have w1 : halfPlanePoint z ≠ 1 := fun h => hw.2 (Or.inr h)
  have wn := norm_pos_iff.2 w0
  have hE := Real.exp_pos (π * T)
  have hε : ∀ ε > 0, ∀ᶠ h in atTop, Real.exp (-(π * h)) < ε := fun ε h =>
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).eventually_lt_const h
  filter_upwards [hε _ wn, hε _ (div_pos wn hE), hε _ (inv_pos.2 wn),
    hε _ (div_pos (inv_pos.2 hE) wn), eventually_gt_atTop 0] with h h1 h2 h3 h4 h5
  have hq := Real.exp_pos (-(π * h))
  have n1 : ‖(Real.exp (-(π * h)) : ℂ)‖ = Real.exp (-(π * h)) := by
    rw [norm_real, Real.norm_of_nonneg hq.le]
  have hne := moveDown_ne (h := -h) hz1
  have e1 : halfPlanePoint (moveDown (-h) z) = halfPlanePoint z * Real.exp (-(π * h)) := by
    rw [halfPlanePoint_moveDown _ hn, show -(π * -h) = -(-(π * h)) by ring, Real.exp_neg (-(π * h)),
      ofReal_inv, div_inv_eq_mul]
  refine ⟨⟨mem_disks_of_ne h5 hn hz1 w0 w1 fun e => ?_, ?_⟩,
    mem_disks_of_ne h5 (norm_moveDown_le _ hn) hne ?_ ?_ ?_, ?_, ?_⟩
  · rw [e, n1] at h1
    exact h1.false
  · rw [mem_incomingEnd_iff (moveDown_ne hz1), halfPlanePoint_moveDown _ hn, norm_div, n1,
      lt_div_iff₀ hq]
    rw [lt_div_iff₀ hE] at h2
    linarith
  · rw [e1]
    exact mul_ne_zero w0 (ofReal_ne_zero.2 hq.ne')
  · intro e
    rw [e1] at e
    have := congrArg norm e
    rw [norm_mul, n1, norm_one] at this
    have h6 := mul_lt_mul_of_pos_left h3 wn
    rw [mul_inv_cancel₀ wn.ne'] at h6
    exact h6.ne this
  · intro e
    rw [e1] at e
    exact w1 ((mul_eq_right₀ (ofReal_ne_zero.2 hq.ne')).1 e)
  · rw [mem_outgoingEnd_iff hne, e1, norm_mul, n1]
    rw [lt_div_iff₀ wn] at h4
    linarith
  · refine eq_of_eq (moveDown_ne hne) hz1 ?_
    rw [halfPlanePoint_moveDown _ (norm_moveDown_le _ hn), e1,
      mul_div_cancel_right₀ _ (ofReal_ne_zero.2 hq.ne')]

/-- The modulus after a quarter turn is positive. -/
theorem tanh_pos (hh : 0 < h) : 0 < Real.tanh (π * h / 2) := by
  rw [← dual_exp]
  exact (dual_mem (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hh)))).1

/-- For flat rectangles a point of the triangle lies in one part, and turned and moved in the other
part. -/
theorem eventually_flat (hz : z ∈ puncturedTriangle) (T : ℝ) : ∀ᶠ h in 𝓝[>] 0, ∀ t,
    Real.exp (π * t) = Real.tanh (π * h / 2) →
      ((h, z) ∈ disks ∧ moveDown t (I * z) ∈ outgoingEnd T) ∧
      (h, -I * moveDown (-t) z) ∈ disks ∧ moveDown (-t) z ∈ incomingEnd T ∧
        moveDown t (moveDown (-t) z) = z := by
  have hw := halfPlanePoint_mem hz
  have hz1 : z ≠ -I := fun h => hz.2 (Or.inl h)
  have hz2 : I * z ≠ -I := I_mul_ne fun h => hz.2 (Or.inr (Or.inl h))
  have hn := mem_closedBall_zero_iff.1 hz.1
  have hn2 : ‖I * z‖ ≤ 1 := by simpa using hn
  have w0 : halfPlanePoint z ≠ 0 := fun h => hw.2 (Or.inl h)
  have w1 : halfPlanePoint z ≠ 1 := fun h => hw.2 (Or.inr h)
  have wn := norm_pos_iff.2 w0
  have hE := Real.exp_pos (π * T)
  have hc : Continuous fun h : ℝ => Real.tanh (π * h / 2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (by fun_prop : Continuous fun h : ℝ => Real.sinh (π * h / 2)).div (by fun_prop)
      fun h => (Real.cosh_pos _).ne'
  have hε : ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, Real.tanh (π * h / 2) < ε := fun ε h =>
    nhdsWithin_le_nhds (hc.continuousAt.eventually_lt_const (by simpa using h))
  have hq1 : ∀ᶠ h in 𝓝[>] 0, halfPlanePoint z ≠ Real.exp (-(π * h)) := by
    have : ContinuousAt (fun h : ℝ => (Real.exp (-(π * h)) : ℂ)) 0 := by fun_prop
    refine nhdsWithin_le_nhds ((this.eventually_ne (y := halfPlanePoint z) ?_).mono
      fun _ h => h.symm)
    simpa using w1.symm
  have hn3 : 0 < ‖turn (halfPlanePoint z)‖ + 1 := by positivity
  filter_upwards [hq1, hε _ wn, hε _ (div_pos wn hE), hε _ (div_pos (inv_pos.2 hE) hn3),
    self_mem_nhdsWithin] with h h1 h2 h3 h4 h5 t ht
  have hd := tanh_pos h5
  have n1 : ‖(Real.tanh (π * h / 2) : ℂ)‖ = Real.tanh (π * h / 2) := by
    rw [norm_real, Real.norm_of_nonneg hd.le]
  have hne := moveDown_ne (h := -t) hz1
  have e0 := halfPlanePoint_moveDown_I_mul ht hn hz1
  rw [dual_exp] at e0
  have e1 : halfPlanePoint (moveDown (-t) z) = halfPlanePoint z / Real.tanh (π * h / 2) := by
    rw [halfPlanePoint_moveDown _ hn, show -(π * -t) = π * t by ring, ht]
  have n2 : 1 < ‖halfPlanePoint (moveDown (-t) z)‖ := by
    rw [e1, norm_div, n1, one_lt_div hd]
    exact h2
  have e2 : I * (-I * moveDown (-t) z) = moveDown (-t) z := by
    linear_combination (-moveDown (-t) z) * I_mul_I
  have h6 : -I * moveDown (-t) z ≠ -I := fun e => by
    rw [mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (e.trans (mul_one _).symm),
      halfPlanePoint_one, norm_neg, norm_one] at n2
    exact n2.false
  have e3 := halfPlanePoint_I_mul h6
  rw [e2] at e3
  refine ⟨⟨mem_disks_of_ne h5 hn hz1 w0 w1 h1, ?_⟩, mem_disks_of_ne h5 ?_ h6 ?_ ?_ ?_, ?_, ?_⟩
  · rw [mem_outgoingEnd_iff (moveDown_ne hz2), e0, norm_mul, n1]
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith [norm_nonneg (turn (halfPlanePoint z))]
  · simpa using norm_moveDown_le _ hn
  · intro e
    rw [e, turn, add_zero, sub_zero, div_one] at e3
    rw [e3, norm_one] at n2
    exact n2.false
  · intro e
    rw [e, turn, sub_self, div_zero] at e3
    rw [e3, norm_zero] at n2
    linarith
  · intro e
    have e4 : turn (Real.exp (-(π * h))) = (Real.tanh (π * h / 2) : ℂ)⁻¹ := by
      rw [← dual_exp, dual, turn, ofReal_div, inv_div]
      push_cast
      rfl
    rw [e, e4, e1, div_eq_mul_inv, mul_eq_right₀ (inv_ne_zero (ofReal_ne_zero.2 hd.ne'))] at e3
    exact w1 e3
  · rw [mem_incomingEnd_iff hne, e1, norm_div, n1, lt_div_iff₀ hd]
    rw [lt_div_iff₀ hE] at h3
    linarith
  · refine eq_of_eq (moveDown_ne hne) hz1 ?_
    rw [halfPlanePoint_moveDown _ (norm_moveDown_le _ hn), e1, Real.exp_neg, ht, ofReal_inv,
      div_inv_eq_mul, div_mul_cancel₀ _ (ofReal_ne_zero.2 hd.ne')]

/-! ### The strip coordinates near the vertices -/

/-- A point of the disk with given strip coordinates. -/
theorem exists_halfPlanePoint {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ z ≠ -I ∧ ‖halfPlanePoint z‖ = Real.exp (π * t) ∧ stripCoordinate z = s := by
  set w : ℂ := ⟨s, -t⟩ with hw
  have hE := exp_pi_I_mul_add_I_ne_zero (w := w) hs.1 hs.2
  have e := halfPlanePoint_stripMap hE
  refine ⟨stripMap w, norm_stripMap_le hs.1 hs.2, stripMap_ne_neg_I hE, ?_, ?_⟩
  · rw [e, norm_exp]
    simp [hw]
  · change arg (halfPlanePoint _) / π = s
    rw [e, arg_exp_pi_I_mul (by linarith [hs.1]) hs.2, mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- Each point of the closed upper half plane but zero is the coordinate of a point of the disk. -/
theorem exists_halfPlanePoint_eq {w : ℂ} (hw : w ∈ halfPlane) (h0 : w ≠ 0) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ z ≠ -I ∧ halfPlanePoint z = w := by
  obtain ⟨z, hz, h1, h2, h3⟩ := exists_halfPlanePoint (angle_mem hw) (Real.log ‖w‖ / π)
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log (norm_pos_iff.2 h0)] at h2
  exact ⟨z, hz, h1, ext_norm_arg h2 ((div_left_inj' Real.pi_ne_zero).1 h3)⟩

/-- Near each of the three vertices of the triangle each strip coordinate occurs. -/
theorem exists_stripCoordinate (T : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∃ z ∈ puncturedTriangle, z ∈ incomingEnd T ∧ stripCoordinate z = s) ∧
      (∃ z ∈ puncturedTriangle, I * z ∈ incomingEnd T ∧ stripCoordinate (I * z) = s) ∧
      ∃ z ∈ puncturedTriangle, z ∈ outgoingEnd T ∧ stripCoordinate z = s := by
  obtain ⟨z, hz, h1, h2, h3⟩ := exists_halfPlanePoint hs (|T| + 1)
  obtain ⟨y, hy, k1, k2, k3⟩ := exists_halfPlanePoint hs (-(|T| + 1))
  have hT : Real.exp (π * T) < Real.exp (π * (|T| + 1)) :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (by linarith [le_abs_self T]) Real.pi_pos)
  have h4 : 1 < Real.exp (π * (|T| + 1)) := Real.one_lt_exp_iff.2 (by positivity)
  have n0 : ∀ {w : ℂ}, 1 < ‖w‖ → w ≠ 0 ∧ w ≠ 1 ∧ w ≠ -1 := fun h => by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at h
  obtain ⟨m0, m1, m2⟩ := n0 (h2 ▸ h4)
  rw [mul_neg, Real.exp_neg] at k2
  have e : I * (-I * z) = z := by linear_combination (-z) * I_mul_I
  refine ⟨⟨z, mem_puncturedTriangle hz h1 m0 m1, (mem_incomingEnd_iff h1).2 (h2 ▸ hT), h3⟩,
    ⟨-I * z, ⟨mem_closedBall_zero_iff.2 (by simpa using hz), ?_⟩,
      by rwa [e, mem_incomingEnd_iff h1, h2], by rwa [e]⟩,
    y, mem_puncturedTriangle hy k1 ?_ ?_, (mem_outgoingEnd_iff k1).2 ?_, k3⟩
  · rintro (h | h | h)
    · refine m2 ?_
      rw [mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (h.trans (mul_one _).symm), halfPlanePoint_one]
    · exact h1 (by rw [← e, h, mul_neg_one])
    · refine m1 ?_
      rw [← e, h, I_mul_I, halfPlanePoint_neg_one]
  · exact norm_ne_zero_iff.1 (k2 ▸ (inv_pos.2 (Real.exp_pos _)).ne')
  · intro h
    rw [h, norm_one] at k2
    exact h4.ne' (inv_eq_one.1 k2.symm)
  · rw [k2]
    exact inv_strictAnti₀ (Real.exp_pos _) hT

/-- In every rectangle there are points close to the first vertex. -/
theorem exists_mem_incomingEnd (hh : 0 < h) (T : ℝ) : ∃ z, (h, z) ∈ disks ∧ z ∈ incomingEnd T := by
  obtain ⟨z, hz, h1, h2, -⟩ := exists_halfPlanePoint (s := 0) ⟨le_rfl, zero_le_one⟩ (|T| + 1)
  have hT : Real.exp (π * T) < Real.exp (π * (|T| + 1)) :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (by linarith [le_abs_self T]) Real.pi_pos)
  have h4 : 1 < Real.exp (π * (|T| + 1)) := Real.one_lt_exp_iff.2 (by positivity)
  exact ⟨z, mem_disks_of_one_lt hh hz h1 (h2 ▸ h4), (mem_incomingEnd_iff h1).2 (h2 ▸ hT)⟩

end Published5.GluedParameter

end
