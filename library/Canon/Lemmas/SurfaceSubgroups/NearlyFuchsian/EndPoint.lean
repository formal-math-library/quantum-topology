/-
The point at infinity to which a nearly isometric family of frames tends along a ray.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.SphereAction
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.Lower
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.Norm
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# End points of nearly isometric frame maps

A map `Φ` that assigns a matrix of `SL(2, ℂ)` to each frame `m ∈ SL(2, ℝ)` of the hyperbolic
plane is a nearly isometric frame map when the relative matrix of two frames at bounded distance
differs from the model one, up to sign, by at most `η`.  Along the ray `m · stretch ^ i` the
relative matrices contract a fixed disc around `∞`, so the images of the discs shrink to one
point, the end point of `m`.  It depends only on the point `m · ∞` of the circle.
-/

open Matrix Filter Topology Hyperbolic OnePoint
open scoped MatrixGroups Matrix.Norms.Frobenius

noncomputable section

namespace SurfaceSubgroups.NearlyFuchsian

/-- The image of `∞` under a matrix. -/
def tip (g : SL(2, ℂ)) : OnePoint ℂ := moebiusAtInfinity g ∞

/-- The inverse coordinate of the image of the point with inverse coordinate `w`. -/
def diskCoord (g : SL(2, ℂ)) (w : ℂ) : ℂ := (g 1 0 + g 1 1 * w) / (g 0 0 + g 0 1 * w)

theorem moebiusAtInfinity_tip (g h : SL(2, ℂ)) :
    moebiusAtInfinity g (tip h) = tip (g * h) := by
  simp [tip, moebiusAtInfinity, map_mul, mul_smul]

theorem tip_eq_ite (g : SL(2, ℂ)) :
    tip g = if g 1 0 = 0 then (∞ : OnePoint ℂ) else ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ) :=
  smul_infty_eq_ite _

theorem mul_lower_col (g : SL(2, ℂ)) (w : ℂ) :
    (g * lower w) 0 0 = g 0 0 + g 0 1 * w ∧ (g * lower w) 1 0 = g 1 0 + g 1 1 * w := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [lower]

theorem tip_mul_lower (g : SL(2, ℂ)) (w : ℂ) (h : g 0 0 + g 0 1 * w ≠ 0) :
    tip (g * lower w) = tip (lower (diskCoord g w)) := by
  obtain ⟨h0, h1⟩ := mul_lower_col g w
  rw [tip_eq_ite, tip_eq_ite, h0, h1]
  by_cases hc : g 1 0 + g 1 1 * w = 0
  · simp [lower, diskCoord, hc]
  · have : diskCoord g w ≠ 0 := div_ne_zero hc h
    rw [if_neg hc, if_neg (by simpa [lower] using this)]
    congr 1
    simp [lower, diskCoord]

theorem continuous_tip : Continuous tip :=
  OnePoint.continuous_sl_smul_left ∞

theorem continuous_lower : Continuous lower := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The points whose inverse coordinate in the frame `g` has absolute value at most `r`. -/
def disc (g : SL(2, ℂ)) (r : ℝ) : Set (OnePoint ℂ) :=
  {p | ∃ w : ℂ, ‖w‖ ≤ r ∧ tip (g * lower w) = p}

theorem disc_mono (g : SL(2, ℂ)) {r s : ℝ} (h : r ≤ s) : disc g r ⊆ disc g s :=
  fun _ ⟨w, hw, hp⟩ => ⟨w, hw.trans h, hp⟩

theorem tip_mul_lower_mem_disc (g h : SL(2, ℂ)) (w : ℂ) {r : ℝ} (h0 : h 0 0 + h 0 1 * w ≠ 0)
    (hr : ‖h 1 0 + h 1 1 * w‖ ≤ r * ‖h 0 0 + h 0 1 * w‖) :
    tip (g * h * lower w) ∈ disc g r := by
  refine ⟨diskCoord h w, ?_, ?_⟩
  · rw [diskCoord, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
    exact hr
  · rw [mul_assoc, ← moebiusAtInfinity_tip, ← moebiusAtInfinity_tip, tip_mul_lower h w h0]

/-- The model translation: the diagonal matrix with entries `4` and `1 / 4`. -/
def stretch : SL(2, ℝ) := ⟨!![4, 0; 0, 1 / 4], by simp [Matrix.det_fin_two]⟩

theorem stretch_pow_apply (i : ℕ) : (stretch ^ i) 0 0 = 4 ^ i ∧ (stretch ^ i) 0 1 = 0 ∧
    (stretch ^ i) 1 0 = 0 ∧ (stretch ^ i) 1 1 = ((4 : ℝ) ^ i)⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨a, b, c, d⟩ := ih
    rw [pow_succ]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d]
    simp [stretch]
    constructor <;> ring

theorem size_stretch_le : size stretch ≤ 5 := by
  refine (sq_le_sq₀ (size_nonneg _) (by norm_num)).1 ?_
  rw [size_sq]
  norm_num [stretch]

/-- A map from frames of the hyperbolic plane to frames of hyperbolic space which is, up to sign
and an error `η`, an isometry on pairs of frames at bounded distance. -/
def IsNearlyFrameMap (Φ : SL(2, ℝ) → SL(2, ℂ)) (η : ℝ) : Prop :=
  ∀ m n : SL(2, ℝ), size (m⁻¹ * n) ≤ 10 → SignNear ((Φ m)⁻¹ * Φ n) (complexify (m⁻¹ * n)) η

theorem SignNear.norm_apply_bounds {g : SL(2, ℂ)} {a : SL(2, ℝ)} {η : ℝ}
    (H : SignNear g (complexify a) η) (i j : Fin 2) :
    |a i j| - η ≤ ‖g i j‖ ∧ ‖g i j‖ ≤ |a i j| + η := by
  have e : ‖(a i j : ℂ)‖ = |a i j| := by simp
  rcases H.norm_apply_sub_le with h | h <;>
    (have h' := h i j; simp only [complexify_apply] at h')
  · have := norm_sub_norm_le (a i j : ℂ) (g i j)
    have := norm_le_norm_add_norm_sub' (g i j) (a i j : ℂ)
    rw [norm_sub_rev] at h'
    rw [norm_sub_rev (g i j) (a i j : ℂ)] at *
    constructor <;> linarith
  · have h1 := norm_add_le (g i j + a i j) (-(a i j : ℂ))
    have h2 := norm_add_le (g i j + a i j) (-(g i j))
    rw [add_neg_cancel_right, norm_neg] at h1
    rw [add_comm (g i j), add_neg_cancel_right, norm_neg, add_comm (a i j : ℂ)] at h2
    constructor <;> linarith

variable {g : SL(2, ℂ)} {η : ℝ} {w w' : ℂ}

theorem near_stretch_bounds (H : SignNear g (complexify stretch) η) (hη : η ≤ 1 / 1000)
    (hw : ‖w‖ ≤ 1) :
    399 / 100 ≤ ‖g 0 0 + g 0 1 * w‖ ∧ ‖g 1 0 + g 1 1 * w‖ ≤ η + (1 / 4 + η) * ‖w‖ := by
  have h00 := (H.norm_apply_bounds 0 0).1
  have h01 := (H.norm_apply_bounds 0 1).2
  have h10 := (H.norm_apply_bounds 1 0).2
  have h11 := (H.norm_apply_bounds 1 1).2
  simp [stretch] at h00 h01 h10 h11
  have hb : ‖g 0 1 * w‖ ≤ η := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans h01
  have hd : ‖g 1 1 * w‖ ≤ (1 / 4 + η) * ‖w‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h1 := norm_sub_norm_le (g 0 0) (-(g 0 1 * w))
  rw [norm_neg, sub_neg_eq_add] at h1
  exact ⟨by linarith, (norm_add_le _ _).trans (by linarith)⟩

theorem diskCoord_le (H : SignNear g (complexify stretch) η) (hη : η ≤ 1 / 1000) {r : ℝ}
    (hr : η ≤ r) (hr1 : r ≤ 1) (hw : ‖w‖ ≤ r) : ‖diskCoord g w‖ ≤ r := by
  obtain ⟨h1, h2⟩ := near_stretch_bounds H hη (hw.trans hr1)
  have hη0 := H.nonneg
  rw [diskCoord, norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg w]

theorem diskCoord_sub_le (H : SignNear g (complexify stretch) η) (hη : η ≤ 1 / 1000)
    (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) :
    ‖diskCoord g w - diskCoord g w'‖ ≤ 1 / 15 * ‖w - w'‖ := by
  obtain ⟨h1, -⟩ := near_stretch_bounds H hη hw
  obtain ⟨h1', -⟩ := near_stretch_bounds H hη hw'
  have n1 : g 0 0 + g 0 1 * w ≠ 0 := norm_pos_iff.1 (by linarith)
  have n1' : g 0 0 + g 0 1 * w' ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : diskCoord g w - diskCoord g w' =
      (w - w') / ((g 0 0 + g 0 1 * w) * (g 0 0 + g 0 1 * w')) := by
    rw [diskCoord, diskCoord, div_sub_div _ _ n1 n1']
    congr 1
    linear_combination (w - w') * det_eq_one g
  rw [e, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (w - w'), mul_le_mul h1 h1' (by norm_num) (norm_nonneg _)]

variable {Φ : SL(2, ℝ) → SL(2, ℂ)} (hΦ : IsNearlyFrameMap Φ η) (hη : η ≤ 1 / 1000)
  (m : SL(2, ℝ))

/-- The relative matrix of two successive frames of the ray from `m`. -/
def step (Φ : SL(2, ℝ) → SL(2, ℂ)) (m : SL(2, ℝ)) (i : ℕ) : SL(2, ℂ) :=
  (Φ (m * stretch ^ i))⁻¹ * Φ (m * stretch ^ (i + 1))

/-- The inverse coordinate, in the frame of `m`, of the point with inverse coordinate `w` in the
frame at step `N` of the ray. -/
def descend (Φ : SL(2, ℝ) → SL(2, ℂ)) (m : SL(2, ℝ)) : ℕ → ℂ → ℂ
  | 0, w => w
  | N + 1, w => descend Φ m N (diskCoord (step Φ m N) w)

include hΦ in
theorem signNear_step (i : ℕ) : SignNear (step Φ m i) (complexify stretch) η := by
  have e : (m * stretch ^ i)⁻¹ * (m * stretch ^ (i + 1)) = stretch := by
    rw [pow_succ]; group
  have := hΦ (m * stretch ^ i) (m * stretch ^ (i + 1)) (by rw [e]; linarith [size_stretch_le])
  rwa [e] at this

theorem step_mul_stretch (i : ℕ) : step Φ (m * stretch) i = step Φ m (i + 1) := by
  simp only [step, mul_assoc, ← pow_succ']

theorem descend_succ' (N : ℕ) (w : ℂ) :
    descend Φ m (N + 1) w = diskCoord (step Φ m 0) (descend Φ (m * stretch) N w) := by
  induction N generalizing w with
  | zero => rfl
  | succ N ih =>
    show descend Φ m (N + 1) (diskCoord (step Φ m (N + 1)) w) = _
    rw [ih, ← step_mul_stretch]
    rfl

include hΦ hη

theorem descend_le {r : ℝ} (hr : η ≤ r) (hr1 : r ≤ 1) (N : ℕ) (hw : ‖w‖ ≤ r) :
    ‖descend Φ m N w‖ ≤ r := by
  induction N generalizing w with
  | zero => exact hw
  | succ N ih => exact ih (diskCoord_le (signNear_step hΦ m N) hη hr hr1 hw)

theorem descend_sub_le (N : ℕ) (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) :
    ‖descend Φ m N w - descend Φ m N w'‖ ≤ (1 / 15) ^ N * ‖w - w'‖ := by
  induction N generalizing w w' with
  | zero => simp [descend]
  | succ N ih =>
    have hη1 : η ≤ 1 := by linarith
    have H := signNear_step hΦ m N
    refine (ih (diskCoord_le H hη hη1 le_rfl hw) (diskCoord_le H hη hη1 le_rfl hw')).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (diskCoord_sub_le H hη hw hw') (by positivity)

theorem tip_descend (N : ℕ) (hw : ‖w‖ ≤ 1) :
    tip (Φ m * lower (descend Φ m N w)) = tip (Φ (m * stretch ^ N) * lower w) := by
  induction N generalizing w with
  | zero => simp [descend]
  | succ N ih =>
    have H := signNear_step hΦ m N
    obtain ⟨h1, -⟩ := near_stretch_bounds H hη hw
    show tip (Φ m * lower (descend Φ m N (diskCoord (step Φ m N) w))) = _
    rw [ih (diskCoord_le H hη (by linarith) le_rfl hw), ← moebiusAtInfinity_tip,
      ← tip_mul_lower _ w (norm_pos_iff.1 (by linarith)), moebiusAtInfinity_tip, step]
    group

omit hΦ hη

/-- The inverse coordinate of the end point of `m` in its own frame. -/
def endCoord (Φ : SL(2, ℝ) → SL(2, ℂ)) (m : SL(2, ℝ)) : ℂ :=
  limUnder atTop fun N => descend Φ m N 0

/-- The end point of the ray from the frame `m`. -/
def endPoint (Φ : SL(2, ℝ) → SL(2, ℂ)) (m : SL(2, ℝ)) : OnePoint ℂ :=
  tip (Φ m * lower (endCoord Φ m))

include hΦ hη

theorem tendsto_descend : Tendsto (fun N => descend Φ m N 0) atTop (𝓝 (endCoord Φ m)) := by
  refine CauchySeq.tendsto_limUnder (cauchySeq_of_le_geometric (1 / 15) 1 (by norm_num) fun n => ?_)
  rw [dist_eq_norm]
  have h := diskCoord_le (signNear_step hΦ m n) hη (by linarith : η ≤ 1) le_rfl
    (w := 0) (by simp)
  refine (descend_sub_le hΦ hη m n (by simp) h).trans ?_
  rw [zero_sub, norm_neg, one_mul]
  exact mul_le_of_le_one_right (by positivity) h

theorem norm_endCoord_le : ‖endCoord Φ m‖ ≤ η := by
  have h0 := (signNear_step hΦ m 0).nonneg
  refine le_of_tendsto (tendsto_descend hΦ hη m).norm (Eventually.of_forall fun N => ?_)
  exact descend_le hΦ hη m le_rfl (by linarith) N (by simpa using h0)

theorem endPoint_mem_disc : endPoint Φ m ∈ disc (Φ m) η :=
  ⟨endCoord Φ m, norm_endCoord_le hΦ hη m, rfl⟩

/-- The end coordinate of a frame is the image of that of the next frame of its ray. -/
theorem endCoord_eq : step Φ m 0 0 0 + step Φ m 0 0 1 * endCoord Φ (m * stretch) ≠ 0 ∧
    endCoord Φ m = diskCoord (step Φ m 0) (endCoord Φ (m * stretch)) := by
  have H := signNear_step hΦ m 0
  have hle : ‖endCoord Φ (m * stretch)‖ ≤ 1 :=
    (norm_endCoord_le hΦ hη _).trans (by linarith)
  have hne : step Φ m 0 0 0 + step Φ m 0 0 1 * endCoord Φ (m * stretch) ≠ 0 :=
    norm_pos_iff.1 (by linarith [(near_stretch_bounds H hη hle).1])
  have hc : ContinuousAt (diskCoord (step Φ m 0)) (endCoord Φ (m * stretch)) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hne
  exact ⟨hne, tendsto_nhds_unique ((tendsto_descend hΦ hη m).comp (tendsto_add_atTop_nat 1))
    ((hc.tendsto.comp (tendsto_descend hΦ hη (m * stretch))).congr
      fun N => (descend_succ' m N 0).symm)⟩

theorem endPoint_mul_stretch : endPoint Φ (m * stretch) = endPoint Φ m := by
  obtain ⟨hne, e⟩ := endCoord_eq hΦ hη m
  rw [endPoint, endPoint, e, ← moebiusAtInfinity_tip (Φ m) (lower (diskCoord _ _)),
    ← tip_mul_lower _ _ hne, moebiusAtInfinity_tip, step]
  simp [← mul_assoc]

theorem endPoint_mul_stretch_pow (i : ℕ) : endPoint Φ (m * stretch ^ i) = endPoint Φ m := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ← mul_assoc, endPoint_mul_stretch hΦ hη, ih]

/-- A point which lies in infinitely many of the discs along the ray is its end point. -/
theorem eq_endPoint_of_frequently {p : OnePoint ℂ}
    (h : ∃ᶠ i in atTop, p ∈ disc (Φ (m * stretch ^ i)) 1) : p = endPoint Φ m := by
  obtain ⟨φ, hφ, hp⟩ := Filter.extraction_of_frequently_atTop h
  choose w hw hwp using hp
  have hlim : Tendsto (fun n => descend Φ m (φ n) (w n)) atTop (𝓝 (endCoord Φ m)) := by
    refine ((tendsto_descend hΦ hη m).comp hφ.tendsto_atTop).congr_dist ?_
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 15)
        (by norm_num)).comp hφ.tendsto_atTop)
    rw [Function.comp_apply, dist_eq_norm]
    refine (descend_sub_le hΦ hη m _ (by simp) (hw n)).trans ?_
    rw [zero_sub, norm_neg]
    exact mul_le_of_le_one_right (by positivity) (hw n)
  have hc : Continuous fun z => tip (Φ m * lower z) :=
    continuous_tip.comp (continuous_const.mul continuous_lower)
  refine tendsto_nhds_unique (tendsto_const_nhds (x := p) (f := (atTop : Filter ℕ)))
    (((hc.tendsto _).comp hlim).congr fun n => ?_)
  rw [Function.comp_apply, tip_descend hΦ hη m _ (hw n), hwp n]

omit hΦ hη in
/-- The entries of an upper triangular matrix conjugated by powers of the model translation. -/
theorem stretch_pow_conj_apply (P : SL(2, ℝ)) (hP : P 1 0 = 0) (I J : ℕ) :
    let Q : SL(2, ℝ) := (stretch ^ I)⁻¹ * P⁻¹ * stretch ^ J
    Q 0 0 = P 1 1 * ((4 : ℝ) ^ J / 4 ^ I) ∧
      Q 0 1 = -(P 0 1) * (((4 : ℝ) ^ I)⁻¹ * ((4 : ℝ) ^ J)⁻¹) ∧ Q 1 0 = 0 ∧
      Q 1 1 = P 0 0 * ((4 : ℝ) ^ I / 4 ^ J) := by
  obtain ⟨s00, s01, s10, s11⟩ := stretch_pow_apply I
  obtain ⟨t00, t01, t10, t11⟩ := stretch_pow_apply J
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, s00, s01, s10, s11, t00, t01, t10, t11, hP, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The end point depends only on the point `m · ∞` of the circle at infinity. -/
theorem endPoint_mul_upper (P : SL(2, ℝ)) (hP : P 1 0 = 0) :
    endPoint Φ (m * P) = endPoint Φ m := by
  have hdet := det_eq_one P
  rw [hP, mul_zero, sub_zero] at hdet
  have ha : P 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hd : P 1 1 = (P 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (abs_pos.2 ha) (by norm_num : (1 : ℝ) < 4)
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℕ, k = (q : ℤ) - p := ⟨(-k).toNat, k.toNat, by omega⟩
  have hb : ∀ᶠ i : ℕ in atTop, |P 0 1| ≤ (4 : ℝ) ^ i :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually_ge_atTop _
  refine (eq_endPoint_of_frequently hΦ hη (m * P) ((tendsto_add_atTop_nat p).frequently
    (p := fun j => endPoint Φ m ∈ disc (Φ (m * P * stretch ^ j)) 1)
    (hb.mono fun i hi => ?_).frequently)).symm
  set u := m * P * stretch ^ (i + p)
  set v := m * stretch ^ (i + q)
  set Q := u⁻¹ * v with hQdef
  have hQ : Q = (stretch ^ (i + p))⁻¹ * P⁻¹ * stretch ^ (i + q) := by
    simp only [hQdef, u, v]; group
  have e1 : (4 : ℝ) ^ (i + q) / 4 ^ (i + p) = 4 ^ k := by
    rw [hpq, zpow_sub₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, pow_add, pow_add,
      mul_div_mul_left _ _ (by positivity)]
  have hQe : Q 0 0 = (P 0 0)⁻¹ * (4 : ℝ) ^ k ∧
      Q 0 1 = -(P 0 1) * (((4 : ℝ) ^ (i + p))⁻¹ * ((4 : ℝ) ^ (i + q))⁻¹) ∧ Q 1 0 = 0 ∧
      Q 1 1 = P 0 0 * ((4 : ℝ) ^ k)⁻¹ := by
    have h := stretch_pow_conj_apply P hP (i + p) (i + q)
    rw [hQ, ← hd, ← e1, inv_div]
    exact h
  obtain ⟨q00, q01, q10, q11⟩ := hQe
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0)] at hk2
  have b00 : |Q 0 0| ≤ 1 ∧ 1 / 4 ≤ |Q 0 0| := by
    rw [q00, abs_mul, abs_inv, abs_of_pos h4k, inv_mul_eq_div, div_le_one (abs_pos.2 ha),
      le_div_iff₀ (abs_pos.2 ha)]
    constructor <;> linarith
  have b11 : |Q 1 1| ≤ 4 := by
    rw [q11, abs_mul, abs_inv, abs_of_pos h4k, ← div_eq_mul_inv, div_le_iff₀ h4k]
    linarith
  have b01 : |Q 0 1| ≤ 1 := by
    rw [q01, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((4 : ℝ) ^ (i + p))⁻¹ * ((4 : ℝ) ^ (i + q))⁻¹),
      ← mul_inv, ← div_eq_mul_inv, div_le_one (by positivity), ← pow_add]
    exact hi.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsize : size Q ≤ 10 := by
    refine (sq_le_sq₀ (size_nonneg _) (by norm_num)).1 ?_
    rw [size_sq, q10]
    simp only [Real.norm_eq_abs, abs_zero]
    nlinarith [abs_nonneg (Q 0 0), abs_nonneg (Q 0 1), abs_nonneg (Q 1 1), b00.1]
  have H := hΦ u v hsize
  rw [← hQdef] at H
  have h00 := (H.norm_apply_bounds 0 0).1
  have h01 := (H.norm_apply_bounds 0 1).2
  have h10 := (H.norm_apply_bounds 1 0).2
  have h11 := (H.norm_apply_bounds 1 1).2
  rw [q10, abs_zero, zero_add] at h10
  have hw := norm_endCoord_le hΦ hη v
  have hη0 := H.nonneg
  rw [← endPoint_mul_stretch_pow hΦ hη m (i + q), endPoint,
    show Φ v * lower (endCoord Φ v) = Φ u * ((Φ u)⁻¹ * Φ v) * lower (endCoord Φ v) by group]
  generalize (Φ u)⁻¹ * Φ v = h at *
  generalize endCoord Φ v = w at *
  have a1 := norm_sub_norm_le (h 0 0) (-(h 0 1 * w))
  rw [norm_neg, sub_neg_eq_add, norm_mul] at a1
  have a2 := mul_le_mul (h01.trans (add_le_add b01 le_rfl)) hw (norm_nonneg _) (by linarith)
  have a3 := mul_le_mul (h11.trans (add_le_add b11 le_rfl)) hw (norm_nonneg _) (by linarith)
  have b00' := b00.2
  refine tip_mul_lower_mem_disc _ _ _ (norm_pos_iff.1 (by nlinarith)) ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, one_mul]
  nlinarith

/-- The end points are equivariant under an almost equivariant matrix. -/
theorem moebiusAtInfinity_endPoint {k : SL(2, ℝ)} {g : SL(2, ℂ)}
    (hk : ∀ n, SignNear ((Φ (k * n))⁻¹ * g * Φ n) 1 η) :
    moebiusAtInfinity g (endPoint Φ m) = endPoint Φ (k * m) := by
  refine eq_endPoint_of_frequently hΦ hη (k * m) (Eventually.of_forall fun i => ?_).frequently
  rw [← endPoint_mul_stretch_pow hΦ hη m i, endPoint, moebiusAtInfinity_tip, mul_assoc k]
  set n := m * stretch ^ i
  have e : g * (Φ n * lower (endCoord Φ n)) =
      Φ (k * n) * ((Φ (k * n))⁻¹ * g * Φ n) * lower (endCoord Φ n) := by group
  have hk' := hk n
  rw [← map_one complexify] at hk'
  revert e hk'
  generalize (Φ (k * n))⁻¹ * g * Φ n = h
  intro e hk'
  have h00 := (hk'.norm_apply_bounds 0 0).1
  have h01 := (hk'.norm_apply_bounds 0 1).2
  have h10 := (hk'.norm_apply_bounds 1 0).2
  have h11 := (hk'.norm_apply_bounds 1 1).2
  simp at h00 h01 h10 h11
  have hwn : ‖endCoord Φ n‖ ≤ η := norm_endCoord_le hΦ hη n
  have hη0 := hk'.nonneg
  have a1 := norm_sub_norm_le (h 0 0) (-(h 0 1 * endCoord Φ n))
  rw [norm_neg, sub_neg_eq_add, norm_mul] at a1
  have a2 := mul_le_mul h01 hwn (norm_nonneg _) hη0
  have a3 := mul_le_mul h11 hwn (norm_nonneg _) (by linarith)
  rw [e]
  refine tip_mul_lower_mem_disc _ _ _ (norm_pos_iff.1 (by nlinarith)) ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, one_mul]
  nlinarith

end SurfaceSubgroups.NearlyFuchsian

end
