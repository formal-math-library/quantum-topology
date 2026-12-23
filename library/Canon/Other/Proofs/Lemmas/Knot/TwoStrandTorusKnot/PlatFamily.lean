import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Diffeomorph
import Canon.Other.Proofs.Lemmas.Knot.ExampleCurves
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.PlatCurve
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Tube
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Symmetry

/-!
# The plat of one twisted band and its ring are the model knot and its axis

The twisted plat and the ring in the plane about its two twisted ends are joined, by interpolating
their cylinder coordinates about the axis of the ring, to the model of `T(2, 2n + 1)` and the great
circle that it winds twice round, read in the chart where that circle is the unit circle of the
plane. So an orientation-preserving diffeomorphism of the sphere carries the one pair onto the
other.

## Main results

* `Canon.TwoStrandTorusKnot.exists_diffeomorph_platSet`
-/

noncomputable section

open Real Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.TwoStrandTorusKnot

open SphereThree
open PlatModel (platSet planeTwist)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The denominator of the model in its chart. -/
def modelDenom (w : ℝ) : ℝ := 1 + √3 / 2 * cos (2 * π * w)

/-- The distance from the axis of the ring at the stage `a`. -/
def familyDistance (a w : ℝ) : ℝ := (1 - a) * platDistance w + a * (2 * modelDenom w)⁻¹

/-- The height at the stage `b`. -/
def familyHeight (b w : ℝ) : ℝ := sin (2 * π * w) * ((1 - b) + b * (√3 / 2 / modelDenom w))

/-- The lift of the angle at the stage `a`. -/
def familyAngle (n : ℕ) (a w : ℝ) : ℝ :=
  (1 - a) * platAngle n w + a * ((2 * n + 1) * π * (w - 1 / 4))

/-- The stage of the distances and angles at the time `u`. -/
def distanceStage (u : ℝ) : ℝ := smoothTransition (2 * u)

/-- The stage of the heights at the time `u`: it starts when the distances are done. -/
def heightStage (u : ℝ) : ℝ := smoothTransition (2 * u - 1)

/-- The knot at the time `u`. -/
def knotFamily (n : ℕ) (u t : ℝ) : E :=
  !₂[1 - distanceStage u + familyDistance (distanceStage u) (2 * t) *
      cos (familyAngle n (distanceStage u) (2 * t)),
    familyDistance (distanceStage u) (2 * t) * sin (familyAngle n (distanceStage u) (2 * t)),
    familyHeight (heightStage u) (2 * t)]

/-- The radius of the ring at the stage `a`. -/
def ringRadius (a : ℝ) : ℝ := (1 - a) * (8 / 5) + a

/-- The ring at the time `u`. -/
def ringFamily (u t : ℝ) : E :=
  !₂[1 - distanceStage u + ringRadius (distanceStage u) * cos (2 * π * t),
    ringRadius (distanceStage u) * sin (2 * π * t), 0]

lemma sqrt_three_div_two_mem : √3 / 2 ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
  have h2 : √3 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  constructor <;> linarith

lemma modelDenom_pos (w : ℝ) : 0 < modelDenom w := by
  obtain ⟨h0, h1⟩ := sqrt_three_div_two_mem
  unfold modelDenom
  nlinarith [neg_one_le_cos (2 * π * w), cos_le_one (2 * π * w)]

lemma distanceStage_mem (u : ℝ) : distanceStage u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma heightStage_mem (u : ℝ) : heightStage u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma stage_cases (u : ℝ) : heightStage u = 0 ∨ distanceStage u = 1 := by
  rcases le_total (2 * u) 1 with h | h
  · exact .inl (smoothTransition.zero_of_nonpos (by linarith))
  · exact .inr (smoothTransition.one_of_one_le h)

lemma familyDistance_pos {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (w : ℝ) : 0 < familyDistance a w := by
  have h1 := platDistance_pos w
  have h2 : 0 < (2 * modelDenom w)⁻¹ := inv_pos.2 (mul_pos two_pos (modelDenom_pos w))
  rcases ha.2.eq_or_lt with rfl | h
  · simpa [familyDistance] using h2
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (mul_nonneg ha.1 h2.le)

lemma height_weight_pos {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    0 < (1 - b) + b * (√3 / 2 / modelDenom w) := by
  have h := div_pos sqrt_three_div_two_mem.1 (modelDenom_pos w)
  rcases hb.2.eq_or_lt with rfl | h'
  · simpa using h
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hb.1 h.le)

lemma ringRadius_pos {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : 0 < ringRadius a := by
  unfold ringRadius; linarith [ha.2]

lemma familyDistance_add_intCast (a w : ℝ) (i : ℤ) :
    familyDistance a (w + i) = familyDistance a w := by
  simp only [familyDistance, platDistance, modelDenom, cupX_add_intCast,
    show 2 * π * (w + i) = 2 * π * w + i * (2 * π) by ring, cos_add_int_mul_two_pi]

lemma familyHeight_add_intCast (b w : ℝ) (i : ℤ) : familyHeight b (w + i) = familyHeight b w := by
  simp only [familyHeight, modelDenom, show 2 * π * (w + i) = 2 * π * w + i * (2 * π) by ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

variable (n : ℕ)

lemma familyAngle_add_one (a w : ℝ) : familyAngle n a (w + 1) =
    familyAngle n a w + (2 * n + 1) * π - 2 * (1 - a) * (cupSide w * arctan (1 - cupX w)) := by
  rw [familyAngle, familyAngle, platAngle_add_one]
  ring

lemma familyAngle_add_two_mul (a w : ℝ) (i : ℤ) :
    familyAngle n a (w + 2 * i) = familyAngle n a w + ((2 * n + 1 : ℕ) : ℤ) * i * (2 * π) := by
  have hp : ∀ v, familyAngle n a (v + 2) = familyAngle n a v + (2 * n + 1) * (2 * π) := fun v => by
    rw [show v + 2 = v + 1 + 1 by ring, familyAngle_add_one, familyAngle_add_one, cupX_add_one,
      cupSide_add_one]
    ring
  induction i using Int.induction_on generalizing w with
  | zero => simp
  | succ k ih =>
    have h := hp (w + 2 * k)
    have e := ih w
    push_cast at e ⊢
    rw [e] at h
    rw [show w + 2 * ((k : ℝ) + 1) = w + 2 * k + 2 by ring, h]
    ring
  | pred k ih =>
    have h := hp (w + 2 * (-(k : ℝ) - 1))
    have e := ih w
    push_cast at e ⊢
    rw [show w + 2 * (-(k : ℝ) - 1) + 2 = w + 2 * -(k : ℝ) by ring, e] at h
    linarith

/-- The two points of one section have different angles. -/
lemma familyAngle_odd_ne {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (w : ℝ) (i l : ℤ) :
    familyAngle n a (w + (2 * i + 1)) ≠ familyAngle n a w + l * (2 * π) := by
  intro h
  rw [show w + (2 * (i : ℝ) + 1) = w + 1 + 2 * i by ring, familyAngle_add_two_mul,
    familyAngle_add_one] at h
  set c := (1 - a) * (cupSide w * arctan (1 - cupX w)) with hc
  have hb : |c| < π / 2 := by
    rw [hc, abs_mul, abs_mul]
    have h1 : |arctan (1 - cupX w)| < π / 2 := abs_lt.2
      ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
    calc |1 - a| * (|cupSide w| * |arctan (1 - cupX w)|) ≤ 1 * (1 * |arctan (1 - cupX w)|) :=
          mul_le_mul (abs_le.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩)
            (mul_le_mul_of_nonneg_right (abs_cupSide_le w) (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ < π / 2 := by simpa using h1
  have e : 2 * c = ((2 * n + 1 + 2 * ((2 * n + 1) * i - l) : ℤ) : ℝ) * π := by
    rw [hc]; push_cast at h ⊢; linarith
  set N : ℤ := 2 * n + 1 + 2 * ((2 * n + 1) * i - l) with hN
  have : |(N : ℝ)| * π < 1 * π := by
    rw [← abs_of_pos pi_pos, ← abs_mul, ← e, abs_mul, abs_two, abs_of_pos pi_pos]
    linarith
  have hN0 : N = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right this pi_pos.le)
  omega

/-! ### Injectivity -/

/-- Equal distance and height force equal sections. -/
lemma exists_int_of_distance_height_eq {a b v w : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : b = 0 ∨ a = 1)
    (hd : familyDistance a v = familyDistance a w) (hh : familyHeight b v = familyHeight b w) :
    ∃ i : ℤ, w = v + i := by
  suffices h : cos (2 * π * v) = cos (2 * π * w) ∧ sin (2 * π * v) = sin (2 * π * w) by
    obtain ⟨i, hi⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h.1.symm h.2.symm)
    exact ⟨i, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩
  have hr := sqrt_three_div_two_mem.1
  rcases hab with rfl | rfl
  · have hs : sin (2 * π * v) = sin (2 * π * w) := by simpa [familyHeight] using hh
    refine ⟨?_, hs⟩
    have hsq : cos (2 * π * v) ^ 2 = cos (2 * π * w) ^ 2 := by
      rw [cos_sq', cos_sq', hs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · by_contra hne
      have key : ∀ x y : ℝ, 0 < cos (2 * π * x) → cos (2 * π * y) = -cos (2 * π * x) →
          sin (2 * π * x) = sin (2 * π * y) → familyDistance a x < familyDistance a y := by
        intro x y hx hy hxy
        have hX : cupX y = -cupX x := by simp [cupX, hy, hxy]
        have hXpos : 0 < cupX x := mul_pos (PlatModel.verticalStretch_pos _) hx
        have h1 : platDistance x < platDistance y :=
          Real.sqrt_lt_sqrt (by positivity) (by rw [hX]; nlinarith)
        have h2 : (2 * modelDenom x)⁻¹ < (2 * modelDenom y)⁻¹ := by
          refine inv_strictAnti₀ (mul_pos two_pos (modelDenom_pos y)) ?_
          unfold modelDenom
          rw [hy]
          nlinarith
        rcases ha.1.eq_or_lt with rfl | h0
        · simpa [familyDistance] using h1
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (by linarith [ha.2]))
            (mul_lt_mul_of_pos_left h2 h0)
      rcases lt_trichotomy (cos (2 * π * v)) 0 with h0 | h0 | h0
      · exact (key w v (by linarith) (by linarith) hs.symm).ne hd.symm
      · exact hne (by rw [h0]; linarith)
      · exact (key v w h0 (by linarith) hs).ne hd
  · have hD : modelDenom v = modelDenom w := by
      simpa [familyDistance] using hd
    have hc : cos (2 * π * v) = cos (2 * π * w) := by
      unfold modelDenom at hD
      exact mul_left_cancel₀ hr.ne' (by linarith)
    refine ⟨hc, ?_⟩
    rw [familyHeight, familyHeight, hD] at hh
    exact mul_right_cancel₀ (height_weight_pos hb w).ne' hh

lemma knotFamily_injective_mod (u : ℝ) {s t : ℝ} (h : knotFamily n u s = knotFamily n u t) :
    ∃ i : ℤ, t = s + i := by
  have h0 := congrArg (fun p : E => p 0) h
  have h1 := congrArg (fun p : E => p 1) h
  have h2 := congrArg (fun p : E => p 2) h
  simp only [knotFamily, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  rw [add_left_cancel_iff] at h0
  have ha := distanceStage_mem u
  have hd : familyDistance (distanceStage u) (2 * s) = familyDistance (distanceStage u) (2 * t) := by
    refine (sq_eq_sq₀ (familyDistance_pos ha _).le (familyDistance_pos ha _).le).1 ?_
    calc _ = (familyDistance (distanceStage u) (2 * s) *
            cos (familyAngle n (distanceStage u) (2 * s))) ^ 2 +
          (familyDistance (distanceStage u) (2 * s) *
            sin (familyAngle n (distanceStage u) (2 * s))) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
      _ = _ := by rw [h0, h1, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  obtain ⟨i, hi⟩ := exists_int_of_distance_height_eq ha (heightStage_mem u) (stage_cases u) hd h2
  rw [hd] at h0 h1
  have hne := (familyDistance_pos ha (2 * t)).ne'
  obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hne h0.symm) (mul_left_cancel₀ hne h1.symm))
  rcases Int.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by push_cast at hi; linarith⟩
  · refine absurd ?_ (familyAngle_odd_ne n ha (2 * s) k l)
    push_cast at hi
    rw [← hi]
    linarith

lemma ringFamily_injective_mod (u : ℝ) {s t : ℝ} (h : ringFamily u s = ringFamily u t) :
    ∃ i : ℤ, t = s + i := by
  have h0 := congrArg (fun p : E => p 0) h
  have h1 := congrArg (fun p : E => p 1) h
  simp only [ringFamily, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [add_left_cancel_iff] at h0
  have hne := (ringRadius_pos (distanceStage_mem u)).ne'
  obtain ⟨i, hi⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hne h0.symm) (mul_left_cancel₀ hne h1.symm))
  exact ⟨i, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩

lemma knotFamily_ne_ringFamily (u s t : ℝ) : knotFamily n u s ≠ ringFamily u t := by
  intro h
  have h0 := congrArg (fun p : E => p 0) h
  have h1 := congrArg (fun p : E => p 1) h
  have h2 := congrArg (fun p : E => p 2) h
  simp only [knotFamily, ringFamily, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  rw [add_left_cancel_iff] at h0
  have ha := distanceStage_mem u
  set a := distanceStage u
  have hd : familyDistance a (2 * s) = ringRadius a := by
    refine (sq_eq_sq₀ (familyDistance_pos ha _).le (ringRadius_pos ha).le).1 ?_
    calc _ = (familyDistance a (2 * s) * cos (familyAngle n a (2 * s))) ^ 2 +
          (familyDistance a (2 * s) * sin (familyAngle n a (2 * s))) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
      _ = _ := by rw [h0, h1, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  have hs : sin (2 * π * (2 * s)) = 0 :=
    (mul_eq_zero.1 h2).resolve_right (height_weight_pos (heightStage_mem u) _).ne'
  have hX : cupX (2 * s) = cos (2 * π * (2 * s)) := by
    simp [cupX, hs, PlatModel.verticalStretch, PlatModel.heightCutoff]
  obtain ⟨hr0, hr1⟩ := sqrt_three_div_two_mem
  rcases sin_eq_zero_iff_cos_eq.1 hs with hc | hc <;>
    simp only [familyDistance, ringRadius, platDistance, hX, modelDenom, hc] at hd
  · have h3 : (2 * (1 + √3 / 2 * 1))⁻¹ < (1 : ℝ) := inv_lt_one_of_one_lt₀ (by linarith)
    norm_num at hd
    norm_num at h3
    rcases ha.2.eq_or_lt with h4 | h4
    · rw [h4] at hd; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h3.le ha.1]
  · have h3 : (1 : ℝ) < (2 * (1 + √3 / 2 * -1))⁻¹ := by
      rw [one_lt_inv₀ (by linarith)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have h5 : (2 : ℝ) < √5 := by rw [Real.lt_sqrt two_pos.le]; norm_num
    norm_num at hd
    norm_num at h3
    rcases ha.2.eq_or_lt with h4 | h4
    · rw [h4] at hd; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h3.le ha.1,
        mul_lt_mul_of_pos_left h5 (sub_pos.2 h4)]

/-! ### Smoothness -/

lemma contDiff_modelDenom : ContDiff ℝ ∞ modelDenom :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_id).cos)

lemma contDiff_knotFamily : ContDiff ℝ ∞ (uncurry (knotFamily n)) := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => distanceStage p.1 :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => heightStage p.1 :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.2 := contDiff_const.mul contDiff_snd
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => modelDenom (2 * p.2) := contDiff_modelDenom.comp hw
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => familyDistance (distanceStage p.1) (2 * p.2) :=
    ((contDiff_const.sub ha).mul (contDiff_platDistance.comp hw)).add
      (ha.mul ((contDiff_const.mul hD).inv fun p => (mul_pos two_pos (modelDenom_pos _)).ne'))
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => familyAngle n (distanceStage p.1) (2 * p.2) :=
    ((contDiff_const.sub ha).mul ((contDiff_platAngle n).comp hw)).add
      (ha.mul (contDiff_const.mul (hw.sub contDiff_const)))
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => familyHeight (heightStage p.1) (2 * p.2) :=
    (contDiff_const.mul hw).sin.mul ((contDiff_const.sub hb).add
      (hb.mul (contDiff_const.div hD fun p => (modelDenom_pos _).ne')))
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [uncurry, knotFamily]
  exacts [(contDiff_const.sub ha).add (hd.mul hθ.cos), hd.mul hθ.sin, hh]

lemma contDiff_ringFamily : ContDiff ℝ ∞ (uncurry ringFamily) := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => distanceStage p.1 :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => ringRadius (distanceStage p.1) :=
    ((contDiff_const.sub ha).mul contDiff_const).add ha
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [uncurry, ringFamily]
  exacts [(contDiff_const.sub ha).add (hR.mul (contDiff_const.mul contDiff_snd).cos),
    hR.mul (contDiff_const.mul contDiff_snd).sin, contDiff_const]

lemma knotFamily_periodic (u : ℝ) : Periodic (knotFamily n u) 1 := fun t => by
  simp only [knotFamily]
  rw [show 2 * (t + 1) = 2 * t + ((2 : ℤ) : ℝ) by push_cast; ring, familyDistance_add_intCast,
    familyHeight_add_intCast, show ((2 : ℤ) : ℝ) = 2 * ((1 : ℤ) : ℝ) by norm_num,
    familyAngle_add_two_mul, show ((2 * n + 1 : ℕ) : ℤ) * ((1 : ℤ) : ℝ) * (2 * π) =
      (((2 * n + 1 : ℕ) : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma ringFamily_periodic (u : ℝ) : Periodic (ringFamily u) 1 := fun t => by
  simp only [ringFamily, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]

lemma hasDerivAt_cupX_of_cos_eq_zero {w : ℝ} (h : cos (2 * π * w) = 0) :
    HasDerivAt cupX (-(2 * π * PlatModel.verticalStretch (sin (2 * π * w)) * sin (2 * π * w))) w := by
  have hφ : HasDerivAt (fun w => 2 * π * w) (2 * π) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * π)
  have hd : ContDiff ℝ ∞ fun w => PlatModel.verticalStretch (sin (2 * π * w)) :=
    PlatModel.contDiff_verticalStretch.comp (contDiff_const.mul contDiff_id).sin
  have hV := (hd.differentiable (by simp) w).hasDerivAt
  refine (hV.mul hφ.cos).congr_deriv ?_
  simp [h]
  ring

lemma deriv_knotFamily_ne_zero (u t : ℝ) : deriv (knotFamily n u) t ≠ 0 := by
  intro h0
  set a := distanceStage u
  set b := heightStage u
  have ha := distanceStage_mem u
  have hc : ContDiff ℝ ∞ (knotFamily n u) :=
    (contDiff_knotFamily n).comp (contDiff_const.prodMk contDiff_id)
  have hder : ∀ k : Fin 3, deriv (fun s => knotFamily n u s k) t = 0 := fun k =>
    (KnotExample.deriv_coord hc k t).trans (by simp [h0])
  have hcd : ∀ k : Fin 3, HasDerivAt (fun s => knotFamily n u s k) 0 t := fun k =>
    hder k ▸ (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hc).differentiable (by simp) t
      ).hasDerivAt
  -- the distance is stationary
  have hsq : HasDerivAt (fun s => familyDistance a (2 * s) ^ 2) 0 t := by
    refine ((((hcd 0).sub_const (1 - a)).pow 2).add ((hcd 1).pow 2)).congr_deriv (by simp) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp [knotFamily, a]
    linear_combination -(familyDistance a (2 * s)) ^ 2 * cos_sq_add_sin_sq (familyAngle n a (2 * s))
  have hρc : ContDiff ℝ ∞ (familyDistance a) :=
    (contDiff_const.mul contDiff_platDistance).add (contDiff_const.mul
      ((contDiff_const.mul contDiff_modelDenom).inv fun w =>
        (mul_pos two_pos (modelDenom_pos w)).ne'))
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hρ0 : deriv (familyDistance a) (2 * t) = 0 := by
    have := (((hρc.differentiable (by simp) _).hasDerivAt.comp t h2).pow 2).unique hsq
    simp at this
    exact this.resolve_left (familyDistance_pos ha (2 * t)).ne'
  have hh0 : HasDerivAt (fun s => familyHeight b (2 * s)) 0 t := hcd 2
  have hhc : ContDiff ℝ ∞ (familyHeight b) := (contDiff_const.mul contDiff_id).sin.mul
    (contDiff_const.add (contDiff_const.mul (contDiff_const.div contDiff_modelDenom
      fun w => (modelDenom_pos w).ne')))
  have hh0' : deriv (familyHeight b) (2 * t) = 0 := by
    have := ((hhc.differentiable (by simp) _).hasDerivAt.comp t h2).unique hh0
    simpa using this
  generalize hwdef : 2 * t = w at hρ0 hh0'
  have hφ : HasDerivAt (fun w => 2 * π * w) (2 * π) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * π)
  have hD : HasDerivAt modelDenom (-(√3 / 2 * (2 * π) * sin (2 * π * w))) w :=
    ((hφ.cos.const_mul (√3 / 2)).const_add 1).congr_deriv (by ring)
  have hDi : HasDerivAt (fun w => (2 * modelDenom w)⁻¹)
      (2 * (√3 / 2 * (2 * π) * sin (2 * π * w)) / (2 * modelDenom w) ^ 2) w :=
    ((hD.const_mul 2).inv (mul_pos two_pos (modelDenom_pos w)).ne').congr_deriv (by ring)
  have hpi := two_pi_pos
  obtain ⟨hr, -⟩ := sqrt_three_div_two_mem
  have hDp := modelDenom_pos w
  rcases stage_cases u with hb0 | ha1
  · -- the height is the sine
    have hcos : cos (2 * π * w) = 0 := by
      have e : HasDerivAt (familyHeight b) (cos (2 * π * w) * (2 * π)) w :=
        hφ.sin.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [familyHeight, b, hb0])
      rw [e.deriv] at hh0'
      exact (mul_eq_zero.1 hh0').resolve_right hpi.ne'
    have hX : cupX w = 0 := by simp [cupX, hcos]
    have hP : HasDerivAt platDistance
        (2 * π * PlatModel.verticalStretch (sin (2 * π * w)) * sin (2 * π * w) / √2) w := by
      refine ((((hasDerivAt_cupX_of_cos_eq_zero hcos).sub_const 1).pow 2).add_const 1).sqrt
        (ne_of_gt (show (0 : ℝ) < (cupX w - 1) ^ 2 + 1 by positivity)) |>.congr_deriv ?_
      simp only [Pi.pow_apply, hX]
      norm_num
      field_simp
    have hV := PlatModel.verticalStretch_pos (sin (2 * π * w))
    rw [((hP.const_mul (1 - a)).add (hDi.const_mul a)).deriv.symm.trans
      (show deriv (fun x => (1 - a) * platDistance x + a * (2 * modelDenom x)⁻¹) w =
        deriv (familyDistance a) w from rfl) |>.symm] at hρ0
    have hpos : 0 < (1 - a) * (2 * π * PlatModel.verticalStretch (sin (2 * π * w)) / √2) +
        a * (2 * (√3 / 2 * (2 * π)) / (2 * modelDenom w) ^ 2) := by
      rcases ha.2.eq_or_lt with h1 | h1
      · simp only [show a = 1 from h1, sub_self, zero_mul, zero_add, one_mul]
        positivity
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by positivity))
          (mul_nonneg ha.1 (by positivity))
    have hsin : sin (2 * π * w) = 0 := (mul_eq_zero.1 (show sin (2 * π * w) * ((1 - a) *
        (2 * π * PlatModel.verticalStretch (sin (2 * π * w)) / √2) +
        a * (2 * (√3 / 2 * (2 * π)) / (2 * modelDenom w) ^ 2)) = 0 by
      refine Eq.trans ?_ hρ0; ring)).resolve_right hpos.ne'
    have := sin_sq_add_cos_sq (2 * π * w)
    rw [hsin, hcos] at this
    norm_num at this
  · -- the distance is the model's
    have hsin : sin (2 * π * w) = 0 := by
      have e : HasDerivAt (familyDistance a)
          (2 * (√3 / 2 * (2 * π) * sin (2 * π * w)) / (2 * modelDenom w) ^ 2) w :=
        hDi.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [familyDistance, a, ha1])
      rw [e.deriv] at hρ0
      exact (mul_eq_zero.1 (show sin (2 * π * w) *
        (2 * (√3 / 2 * (2 * π)) / (2 * modelDenom w) ^ 2) = 0 by
          refine Eq.trans ?_ hρ0; ring)).resolve_right (by positivity)
    have hH := (hφ.sin.mul ((((hasDerivAt_const w (√3 / 2)).div hD hDp.ne').const_mul b
      ).const_add (1 - b))).deriv
    rw [show deriv (familyHeight b) w = _ from hH, hsin] at hh0'
    simp only [zero_mul, add_zero] at hh0'
    have hcos : cos (2 * π * w) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 hh0').resolve_right
        (height_weight_pos (heightStage_mem u) w).ne')).resolve_right hpi.ne'
    have := sin_sq_add_cos_sq (2 * π * w)
    rw [hsin, hcos] at this
    norm_num at this

lemma deriv_ringFamily_ne_zero (u t : ℝ) : deriv (ringFamily u) t ≠ 0 := by
  intro h0
  have hc : ContDiff ℝ ∞ (ringFamily u) :=
    contDiff_ringFamily.comp (contDiff_const.prodMk contDiff_id)
  have hφ : HasDerivAt (fun t => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hR := (ringRadius_pos (distanceStage_mem u)).ne'
  have hx := (KnotExample.deriv_coord hc 0 t).trans (by simp [h0] : _ = (0 : ℝ))
  have hy := (KnotExample.deriv_coord hc 1 t).trans (by simp [h0] : _ = (0 : ℝ))
  simp only [ringFamily, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  rw [((hφ.cos.const_mul _).const_add _).deriv] at hx
  rw [(hφ.sin.const_mul _).deriv] at hy
  have e1 : sin (2 * π * t) = 0 := by simpa [hR, pi_ne_zero] using hx
  have e2 : cos (2 * π * t) = 0 := by simpa [hR, pi_ne_zero] using hy
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [e1, e2] at this
  norm_num at this

/-- The knot and the ring at the time `u`. -/
def pairFamily (i : Fin 2) : ℝ → ℝ → E := ![knotFamily n, ringFamily] i

lemma exists_link_pairFamily (u : ℝ) :
    ∃ (L : Link) (e : Fin 2 ≃ Fin L.numComponents), ∀ i, L.curve (e i) = pairFamily n i u := by
  refine ⟨
    { numComponents := 2
      curve := fun i => pairFamily n i u
      smooth := fun i => ?_
      periodic := fun i => ?_
      deriv_ne_zero := fun i => ?_
      eq_imp := fun i j s t h => ?_ }, Equiv.refl _, fun _ => rfl⟩
  · fin_cases i
    exacts [(contDiff_knotFamily n).comp (contDiff_const.prodMk contDiff_id),
      contDiff_ringFamily.comp (contDiff_const.prodMk contDiff_id)]
  · fin_cases i
    exacts [knotFamily_periodic n u, ringFamily_periodic u]
  · fin_cases i
    exacts [deriv_knotFamily_ne_zero n u, deriv_ringFamily_ne_zero u]
  · fin_cases i <;> fin_cases j
    exacts [⟨rfl, knotFamily_injective_mod n u h⟩, absurd h (knotFamily_ne_ringFamily n u s t),
      absurd h.symm (knotFamily_ne_ringFamily n u t s), ⟨rfl, ringFamily_injective_mod u h⟩]

/-- The end of the family in the exchanged chart is the model knot. -/
lemma planeExchange_knotFamily_one (t : ℝ) :
    GreatCircle.planeExchange (toSphereThree (knotFamily n 1 t)) =
      modelTubeMap n (Circle.exp (π * (2 * t - 1 / 4)), 0) := by
  have ha : distanceStage 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hb : heightStage 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hD := modelDenom_pos (2 * t)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set β := π * (2 * t - 1 / 4)
  have hθ : familyAngle n 1 (2 * t) = ((2 * n + 1 : ℕ) : ℝ) * β := by
    simp [familyAngle, β]; ring
  have hp : knotFamily n 1 t = !₂[cos (((2 * n + 1 : ℕ) : ℝ) * β) / (2 * modelDenom (2 * t)),
      sin (((2 * n + 1 : ℕ) : ℝ) * β) / (2 * modelDenom (2 * t)),
      sin (2 * π * (2 * t)) * (√3 / 2) / modelDenom (2 * t)] := by
    simp only [knotFamily, ha, hb, familyDistance, familyHeight, hθ, sub_self, zero_mul, zero_add,
      one_mul, div_eq_mul_inv]
    ext k
    fin_cases k <;> simp <;> ring
  have hq : sqLength (knotFamily n 1 t) + 1 = 2 / modelDenom (2 * t) := by
    rw [hp, sqLength]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have key : cos (((2 * n + 1 : ℕ) : ℝ) * β) ^ 2 / 4 + sin (((2 * n + 1 : ℕ) : ℝ) * β) ^ 2 / 4 +
        sin (2 * π * (2 * t)) ^ 2 * (√3 ^ 2 / 4) + modelDenom (2 * t) ^ 2 =
        2 * modelDenom (2 * t) := by
      rw [modelDenom, h3]
      linear_combination (1 / 4 : ℝ) * sin_sq_add_cos_sq (((2 * n + 1 : ℕ) : ℝ) * β) +
        (3 / 4 : ℝ) * sin_sq_add_cos_sq (2 * π * (2 * t)) +
        cos (2 * π * (2 * t)) ^ 2 / 4 * h3
    generalize sin (2 * π * (2 * t)) = S at key ⊢
    generalize sin (((2 * n + 1 : ℕ) : ℝ) * β) = S' at key ⊢
    generalize cos (((2 * n + 1 : ℕ) : ℝ) * β) = C' at key ⊢
    field_simp
    linear_combination 4 * key
  have hc : (toSphereThree (knotFamily n 1 t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos (((2 * n + 1 : ℕ) : ℝ) * β) / 2, sin (((2 * n + 1 : ℕ) : ℝ) * β) / 2,
        sin (2 * π * (2 * t)) * (√3 / 2), 1 - modelDenom (2 * t)] := by
    show !₂[2 * knotFamily n 1 t 0 / _, 2 * knotFamily n 1 t 1 / _, 2 * knotFamily n 1 t 2 / _,
      (sqLength (knotFamily n 1 t) - 1) / _] = _
    rw [hq, show sqLength (knotFamily n 1 t) = 2 / modelDenom (2 * t) - 1 by linarith, hp]
    ext k
    fin_cases k <;> simp
    all_goals field_simp
    all_goals ring
  have hn : √(1 + Complex.normSq ((radius : ℂ) * (Circle.exp β : ℂ) ^ (2 * n + 1))) = 2 / √3 := by
    rw [map_mul, map_pow, Circle.normSq_coe, one_pow, mul_one, Complex.normSq_ofReal, radius,
      div_mul_div_comm, Real.mul_self_sqrt (by norm_num),
      show (1 : ℝ) + 1 * 1 / 3 = (2 / √3) ^ 2 by rw [div_pow, h3]; norm_num,
      Real.sqrt_sq (by positivity)]
  have e2 : 2 * π * (2 * t) = 2 * β + π / 2 := by simp [β]; ring
  have hpow : ∀ m : ℕ, ((Circle.exp β : ℂ) ^ m).re = cos (m * β) ∧
      ((Circle.exp β : ℂ) ^ m).im = sin (m * β) := fun m => by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, show (m : ℂ) * ((β : ℂ) * Complex.I) =
      ((m * β : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
  refine ext_coord ?_ ?_
  · rw [modelTubeMap, comp_apply, comp_apply, firstCoord_standardTubeMap]
    simp only [orbitShear, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, mul_zero,
      twoStrandTubeMap, OpenPartialHomeomorph.univBall_apply_zero, add_zero, hn]
    apply Complex.ext
    · rw [Complex.div_ofReal_re, Circle.coe_pow, (hpow 2).1]
      simp [firstCoord, GreatCircle.planeExchange, GreatCircle.coe_sphereDiffeo,
        GreatCircle.planeExchangeIsometry_apply, hc, e2, sin_add_pi_div_two]
      field_simp
    · rw [Complex.div_ofReal_im, Circle.coe_pow, (hpow 2).2]
      simp [firstCoord, GreatCircle.planeExchange, GreatCircle.coe_sphereDiffeo,
        GreatCircle.planeExchangeIsometry_apply, hc, modelDenom, e2, cos_add_pi_div_two]
      field_simp
  · rw [modelTubeMap, comp_apply, comp_apply, secondCoord_standardTubeMap]
    simp only [orbitShear, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, mul_zero,
      twoStrandTubeMap, OpenPartialHomeomorph.univBall_apply_zero, add_zero, hn]
    apply Complex.ext
    · rw [Complex.div_ofReal_re, Complex.re_ofReal_mul, (hpow (2 * n + 1)).1]
      simp [secondCoord, GreatCircle.planeExchange, GreatCircle.coe_sphereDiffeo,
        GreatCircle.planeExchangeIsometry_apply, hc, radius]
      field_simp
    · rw [Complex.div_ofReal_im, Complex.im_ofReal_mul, (hpow (2 * n + 1)).2]
      simp [secondCoord, GreatCircle.planeExchange, GreatCircle.coe_sphereDiffeo,
        GreatCircle.planeExchangeIsometry_apply, hc, radius]
      field_simp

/-- The family starts at the plat. -/
lemma range_knotFamily_zero :
    range (knotFamily n 0) = platSet (planeTwist (1, 0) (2 * n + 1)) := by
  rw [← range_platPoint]
  have ha : distanceStage 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  have hb : heightStage 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  have h : knotFamily n 0 = fun t => platPoint n (2 * t) := funext fun t => by
    simp [knotFamily, platPoint, ha, hb, familyDistance, familyAngle, familyHeight]
  rw [h]
  exact (range_comp_subset_range (fun t : ℝ => 2 * t) (platPoint n)).antisymm fun x ⟨w, hw⟩ =>
    ⟨w / 2, by show platPoint n (2 * (w / 2)) = x; rw [mul_div_cancel₀ w two_ne_zero, hw]⟩

/-- The plat of one twisted band is a knot. -/
lemma exists_knot_platSet :
    ∃ K : Knot, K.1.image = platSet (planeTwist (1, 0) (2 * n + 1)) :=
  ⟨⟨{ numComponents := 1
      curve := fun _ t => knotFamily n 0 t
      smooth := fun _ => (contDiff_knotFamily n).comp (contDiff_const.prodMk contDiff_id)
      periodic := fun _ => knotFamily_periodic n 0
      deriv_ne_zero := fun _ => deriv_knotFamily_ne_zero n 0
      eq_imp := fun i j _ _ h => ⟨Subsingleton.elim i j, knotFamily_injective_mod n 0 h⟩ }, rfl⟩,
    (iUnion_const _).trans (range_knotFamily_zero n)⟩

/-- **The plat of one twisted band is the model knot**: an orientation-preserving diffeomorphism
of the sphere carries it onto the model of `T(2, 2n + 1)` and the ring about the twisted ends onto
the great circle that the model winds twice round. -/
theorem exists_diffeomorph_platSet :
    ∃ g : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) g ∧
      g '' (toSphereThree '' platSet (planeTwist (1, 0) (2 * n + 1))) = knot n ∧
      ∀ p : ℝ × ℝ, (p.1 - 1) ^ 2 + p.2 ^ 2 = (8 / 5) ^ 2 →
        g (toSphereThree !₂[p.1, p.2, 0]) ∈
          range fun z : Circle => swapCoords (standardTubeMap (z, 0)) := by
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family (H := pairFamily n)
    (fun i => by fin_cases i; exacts [contDiff_knotFamily n, contDiff_ringFamily])
    (a := 0) (b := 1) fun u _ => exists_link_pairFamily n u
  have hK : IsCompact (⋃ i, range (pairFamily n i 0)) := isCompact_iUnion fun i => by
    fin_cases i
    exacts [(knotFamily_periodic n 0).compact_of_continuous one_ne_zero
        ((contDiff_knotFamily n).comp (contDiff_const.prodMk contDiff_id)).continuous,
      (ringFamily_periodic 0).compact_of_continuous one_ne_zero
        (contDiff_ringFamily.comp (contDiff_const.prodMk contDiff_id)).continuous]
  obtain ⟨g, hgo, hg⟩ := ψ.exists_preserving_sphereDiffeomorph hK
  have hval : ∀ i t, g (toSphereThree (pairFamily n i 0 t)) =
      toSphereThree (pairFamily n i 1 t) := fun i t => by
    rw [hg _ (mem_iUnion.2 ⟨i, mem_range_self t⟩), hψ]
  refine ⟨g.trans GreatCircle.planeExchange, ?_, ?_, fun p hp => ?_⟩
  · exact IsOrientationPreserving.comp (f := g) (g := GreatCircle.planeExchange)
      GreatCircle.isOrientationPreserving_planeExchange hgo
      (GreatCircle.planeExchange.mdifferentiable (by simp)) (g.mdifferentiable (by simp))
  · rw [← range_knotFamily_zero, ← range_comp, ← range_comp, ← tubeCore_modelTube, tubeCore]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨Circle.exp (π * (2 * t - 1 / 4)), ?_⟩
      show modelTubeMap n _ = GreatCircle.planeExchange (g (toSphereThree (pairFamily n 0 0 t)))
      rw [hval]
      exact (planeExchange_knotFamily_one n t).symm
    · rintro ⟨z, rfl⟩
      obtain ⟨β, rfl⟩ := Circle.exp_surjective z
      refine ⟨(β / π + 1 / 4) / 2, ?_⟩
      show GreatCircle.planeExchange (g (toSphereThree (pairFamily n 0 0 ((β / π + 1 / 4) / 2)))) =
        modelTubeMap n (Circle.exp β, 0)
      rw [hval]
      refine (planeExchange_knotFamily_one n _).trans (congrArg (fun z => modelTubeMap n (z, 0)) ?_)
      congr 1
      field_simp
      ring
  · obtain ⟨t, ht⟩ : ∃ t, pairFamily n 1 0 t = !₂[p.1, p.2, 0] := by
      set z : ℂ := ⟨(p.1 - 1) / (8 / 5), p.2 / (8 / 5)⟩
      have hz : ‖z‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
        linear_combination (25 / 64 : ℝ) * hp
      refine ⟨z.arg / (2 * π), ?_⟩
      have ha : distanceStage 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
      have hc : cos z.arg = (p.1 - 1) / (8 / 5) := by simpa [hz] using Complex.norm_mul_cos_arg z
      have hs : sin z.arg = p.2 / (8 / 5) := by simpa [hz] using Complex.norm_mul_sin_arg z
      simp [pairFamily, ringFamily, ha, ringRadius, mul_div_cancel₀ _ two_pi_pos.ne', hc, hs]
      constructor <;> ring
    refine ⟨Circle.exp (2 * π * t), ?_⟩
    show swapCoords _ = GreatCircle.planeExchange (g _)
    rw [← ht, hval]
    have ha : distanceStage 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
    have hq : pairFamily n 1 1 t = !₂[cos (2 * π * t), sin (2 * π * t), 0] := by
      simp [pairFamily, ringFamily, ha, ringRadius]
    have hsq : sqLength (pairFamily n 1 1 t) = 1 := by simp [hq, sqLength]
    have hc : (toSphereThree (pairFamily n 1 1 t) : EuclideanSpace ℝ (Fin 4)) =
        !₂[cos (2 * π * t), sin (2 * π * t), 0, 0] := by
      show !₂[2 * pairFamily n 1 1 t 0 / _, 2 * pairFamily n 1 1 t 1 / _,
        2 * pairFamily n 1 1 t 2 / _, (sqLength (pairFamily n 1 1 t) - 1) / _] = _
      rw [hsq, hq]
      ext k
      fin_cases k <;> simp <;> ring
    refine ext_coord ?_ ?_
    · rw [swapCoords, firstCoord_ofCoords, secondCoord_standardTubeMap]
      simp [firstCoord, GreatCircle.planeExchange, GreatCircle.coe_sphereDiffeo,
        GreatCircle.planeExchangeIsometry_apply, hc]
      rfl
    · rw [swapCoords, secondCoord_ofCoords, firstCoord_standardTubeMap]
      apply Complex.ext <;>
        simp [secondCoord, GreatCircle.planeExchange, GreatCircle.coe_sphereDiffeo,
          GreatCircle.planeExchangeIsometry_apply, hc, Circle.coe_exp, Complex.exp_re,
          Complex.exp_im]

end Canon.TwoStrandTorusKnot

end
