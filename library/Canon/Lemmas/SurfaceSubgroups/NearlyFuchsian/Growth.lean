/-
How fast a nearly isometric frame map moves the base point of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.BoundaryCurve
import Mathlib.Topology.Order.IntermediateValue

/-!
# Growth of a nearly isometric frame map

Every frame of the hyperbolic plane is a rotation, a power of the model translation and a bounded
matrix.  In the coordinates of the end point of a ray the steps of a nearly isometric frame map
are upper triangular and expanding, so the images of far frames move the base point far, towards
the end point.
-/

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups Matrix.Norms.Frobenius

noncomputable section

namespace SurfaceSubgroups.NearlyFuchsian

/-- Some rotation makes the rows of a real matrix of determinant one orthogonal. -/
theorem exists_rotation_rows_orthogonal (m : SL(2, ℝ)) : ∃ θ : ℝ,
    (rotation θ * m) 0 0 * (rotation θ * m) 1 0 + (rotation θ * m) 0 1 * (rotation θ * m) 1 1 = 0 := by
  set f : ℝ → ℝ := fun θ =>
    (rotation θ * m) 0 0 * (rotation θ * m) 1 0 + (rotation θ * m) 0 1 * (rotation θ * m) 1 1
  have he : ∀ θ, f θ = (Real.cos θ * m 0 0 - Real.sin θ * m 1 0) *
      (Real.sin θ * m 0 0 + Real.cos θ * m 1 0) + (Real.cos θ * m 0 1 - Real.sin θ * m 1 1) *
      (Real.sin θ * m 0 1 + Real.cos θ * m 1 1) := by
    intro θ
    obtain ⟨r00, r01, r10, r11⟩ := rotation_apply θ
    simp only [f, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      r00, r01, r10, r11]
    ring
  have hc : Continuous f := by
    rw [funext he]
    fun_prop
  have hflip : f (Real.pi / 2) = -f 0 := by
    rw [he, he]; simp; ring
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc (a := 0) (b := Real.pi / 2) hc.continuousOn
    (show (0 : ℝ) ∈ Set.uIcc (f 0) (f (Real.pi / 2)) by
      rw [hflip, Set.mem_uIcc]; rcases le_total (f 0) 0 with h | h
      · exact Or.inl ⟨h, by linarith⟩
      · exact Or.inr ⟨by linarith, h⟩)
  exact ⟨θ, hθ⟩

/-- The Cartan decomposition up to a bounded factor. -/
theorem exists_cartan (m : SL(2, ℝ)) : ∃ (θ : ℝ) (N : ℕ) (u : SL(2, ℝ)),
    m = rotation θ * stretch ^ N * u ∧ size u ≤ 8 ∧ (4 : ℝ) ^ N ≤ size m := by
  obtain ⟨θ, hθ⟩ := exists_rotation_rows_orthogonal m
  set R : SL(2, ℝ) → ℝ := fun r => r 0 0 ^ 2 + r 0 1 ^ 2
  obtain ⟨φ, hφ1, hφ⟩ : ∃ φ, 1 ≤ R (rotation φ * m) ∧ (rotation φ * m) 0 0 * (rotation φ * m) 1 0 +
      (rotation φ * m) 0 1 * (rotation φ * m) 1 1 = 0 := by
    rcases le_or_gt 1 (R (rotation θ * m)) with h | h
    · exact ⟨θ, h, hθ⟩
    refine ⟨θ + Real.pi / 2, ?_, ?_⟩
    all_goals
      rw [add_comm θ, rotation_add, mul_assoc]
      revert hθ h
      generalize rotation θ * m = r
      intro hθ h
      obtain ⟨r00, r01, r10, r11⟩ := rotation_apply (Real.pi / 2)
      simp only [R, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        r00, r01, r10, r11, Real.sin_pi_div_two, Real.cos_pi_div_two] at *
      have hd := det_eq_one r
      have hL : (r 0 0 ^ 2 + r 0 1 ^ 2) * (r 1 0 ^ 2 + r 1 1 ^ 2) = 1 := by
        linear_combination (r 0 0 * r 1 0 + r 0 1 * r 1 1) * hθ +
          (r 0 0 * r 1 1 - r 0 1 * r 1 0 + 1) * hd
      nlinarith [sq_nonneg (r 1 0), sq_nonneg (r 1 1)]
  set r := rotation φ * m with hr
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near hφ1 (by norm_num : (1 : ℝ) < 16)
  refine ⟨-φ, N, (stretch ^ N)⁻¹ * r, ?_, ?_, ?_⟩
  · rw [hr, ← rotation_inv]; group
  · obtain ⟨s00, s01, s10, s11⟩ := stretch_pow_apply N
    have h4 : ((4 : ℝ) ^ N) ^ 2 = 16 ^ N := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hd := det_eq_one r
    have hL : R r * (r 1 0 ^ 2 + r 1 1 ^ 2) = 1 := by
      simp only [R]
      linear_combination (r 0 0 * r 1 0 + r 0 1 * r 1 1) * hφ +
        (r 0 0 * r 1 1 - r 0 1 * r 1 0 + 1) * hd
    refine (sq_le_sq₀ (size_nonneg _) (by norm_num)).1 ?_
    rw [size_sq]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, s00, s01, s10, s11, Real.norm_eq_abs, sq_abs, neg_zero, zero_mul,
      add_zero, zero_add, mul_pow, inv_pow, h4]
    have h16 : (0 : ℝ) < 16 ^ N := by positivity
    have hR : 0 < R r := lt_of_lt_of_le one_pos hφ1
    have h1 : r 1 0 ^ 2 + r 1 1 ^ 2 = (R r)⁻¹ := eq_inv_of_mul_eq_one_right hL
    rw [pow_succ] at hN2
    calc ((16 : ℝ) ^ N)⁻¹ * r 0 0 ^ 2 + ((16 : ℝ) ^ N)⁻¹ * r 0 1 ^ 2 + 16 ^ N * r 1 0 ^ 2 +
          16 ^ N * r 1 1 ^ 2 = R r / 16 ^ N + 16 ^ N * (r 1 0 ^ 2 + r 1 1 ^ 2) := by
          simp only [R]; ring
      _ ≤ 16 + 1 := add_le_add ((div_le_iff₀ h16).2 (by linarith)) (by
          rw [h1, ← div_eq_mul_inv]; exact (div_le_one hR).2 hN1)
      _ ≤ 8 ^ 2 := by norm_num
  · refine (sq_le_sq₀ (by positivity) (size_nonneg _)).1 ?_
    have e : size m ^ 2 = size r ^ 2 := by
      obtain ⟨r00, r01, r10, r11⟩ := rotation_apply φ
      simp only [hr, size_sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, r00, r01, r10, r11, Real.norm_eq_abs, sq_abs]
      linear_combination -(m 0 0 ^ 2 + m 0 1 ^ 2 + m 1 0 ^ 2 + m 1 1 ^ 2) *
        Real.cos_sq_add_sin_sq φ
    rw [e, size_sq, ← pow_mul, mul_comm, pow_mul]
    norm_num only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (r 1 0), sq_nonneg (r 1 1)]

theorem size_stretch_pow_le (N : ℕ) : size (stretch ^ N) ≤ 2 * 5 ^ N := by
  induction N with
  | zero => simpa using size_one_le.trans (by norm_num)
  | succ N ih =>
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact (size_mul_le _ _).trans (mul_le_mul ih size_stretch_le (size_nonneg _) (by positivity))

theorem size_lower_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : size (lower w) ≤ 3 / 2 := by
  refine (sq_le_sq₀ (size_nonneg _) (by norm_num)).1 ?_
  rw [size_sq]
  simp [lower]
  nlinarith [norm_nonneg w]

/-- The height of the image of the base point. -/
theorem t_smul_basePoint (g : SL(2, ℂ)) :
    (g • basePoint).t = (‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2)⁻¹ := by
  rw [smul_t, denom]
  simp [basePoint_z, basePoint_t, Complex.normSq_eq_norm_sq]

theorem t_smul_basePoint_ge (g : SL(2, ℂ)) : (size g ^ 2)⁻¹ ≤ (g • basePoint).t := by
  rw [t_smul_basePoint, size_sq]
  refine inv_anti₀ ?_ (by nlinarith [norm_nonneg (g 0 0), norm_nonneg (g 0 1)])
  have := det_eq_one g
  by_contra h
  have h1 : g 1 1 = 0 ∧ g 1 0 = 0 := by
    constructor <;> refine norm_eq_zero.1 ?_ <;>
      nlinarith [sq_nonneg ‖g 1 1‖, sq_nonneg ‖g 1 0‖, norm_nonneg (g 1 1), norm_nonneg (g 1 0)]
  simp [h1.1, h1.2] at this

theorem t_smul_basePoint_le (g : SL(2, ℂ)) : (g • basePoint).t ≤ size g ^ 2 := by
  have h := det_eq_one g
  have h1 : 1 ≤ ‖g 0 0‖ * ‖g 1 1‖ + ‖g 0 1‖ * ‖g 1 0‖ := by
    have := norm_sub_le (g 0 0 * g 1 1) (g 0 1 * g 1 0)
    rwa [h, norm_one, norm_mul, norm_mul] at this
  rw [t_smul_basePoint, size_sq]
  have hp : 0 < ‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 := by
    rcases eq_or_ne (g 1 1) 0 with h0 | h0
    · have : g 1 0 ≠ 0 := fun h0' => by simp [h0, h0'] at h
      positivity
    · positivity
  rw [inv_le_iff_one_le_mul₀ hp]
  nlinarith [sq_nonneg (‖g 0 0‖ * ‖g 1 0‖ - ‖g 0 1‖ * ‖g 1 1‖), sq_nonneg ‖g 1 0‖,
    sq_nonneg ‖g 1 1‖, mul_nonneg (add_nonneg (sq_nonneg ‖g 1 0‖) (sq_nonneg ‖g 1 1‖))
      (add_nonneg (sq_nonneg ‖g 1 0‖) (sq_nonneg ‖g 1 1‖))]

variable {η : ℝ} {Φ : SL(2, ℝ) → SL(2, ℂ)} (hΦ : IsNearlyFrameMap Φ η) (hη : η ≤ 1 / 1000)

include hΦ hη

theorem size_rel_le {m n : SL(2, ℝ)} (h : size (m⁻¹ * n) ≤ 10) :
    size ((Φ m)⁻¹ * Φ n) ≤ size (m⁻¹ * n) + 1 := by
  have := (hΦ m n h).size_le
  rw [size_complexify] at this
  linarith

theorem size_rel_stretch_pow_le (m : SL(2, ℝ)) (N : ℕ) :
    size ((Φ m)⁻¹ * Φ (m * stretch ^ N)) ≤ 2 * 6 ^ N := by
  induction N with
  | zero => simpa using size_one_le.trans (by norm_num)
  | succ N ih =>
    have e : (Φ m)⁻¹ * Φ (m * stretch ^ (N + 1)) =
        (Φ m)⁻¹ * Φ (m * stretch ^ N) * step Φ m N := by rw [step]; group
    have hs := (signNear_step hΦ m N).size_le
    rw [size_complexify] at hs
    rw [e, pow_succ, ← mul_assoc]
    exact (size_mul_le _ _).trans
      (mul_le_mul ih (by linarith [size_stretch_le]) (size_nonneg _) (by positivity))

/-- Frames at bounded distance go to frames at bounded distance. -/
theorem exists_size_rel_le (B : ℝ) : ∃ C, ∀ m n : SL(2, ℝ), size (m⁻¹ * n) ≤ B →
    size ((Φ m)⁻¹ * Φ n) ≤ C := by
  refine ⟨54 * B ^ 2, fun m n h => ?_⟩
  obtain ⟨θ, N, u, hmn, hu, hN⟩ := exists_cartan (m⁻¹ * n)
  have hn : n = m * rotation θ * stretch ^ N * u := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (rotation θ), ← hmn, mul_inv_cancel_left]
  have h1 : size ((Φ m)⁻¹ * Φ (m * rotation θ)) ≤ 3 := by
    refine (size_rel_le hΦ hη ?_).trans ?_ <;> rw [inv_mul_cancel_left] <;>
      linarith [size_rotation_le θ]
  have h2 := size_rel_stretch_pow_le hΦ hη (m * rotation θ) N
  have h3 : size ((Φ (m * rotation θ * stretch ^ N))⁻¹ * Φ n) ≤ 9 := by
    rw [hn]
    refine (size_rel_le hΦ hη ?_).trans ?_ <;> rw [inv_mul_cancel_left] <;> linarith
  have e : (Φ m)⁻¹ * Φ n = (Φ m)⁻¹ * Φ (m * rotation θ) *
      ((Φ (m * rotation θ))⁻¹ * Φ (m * rotation θ * stretch ^ N)) *
        ((Φ (m * rotation θ * stretch ^ N))⁻¹ * Φ n) := by group
  rw [e]
  refine (size_mul_le _ _).trans ((mul_le_mul ((size_mul_le _ _).trans (mul_le_mul h1 h2
    (size_nonneg _) (by norm_num))) h3 (size_nonneg _) (by positivity)).trans ?_)
  have h6 : (6 : ℝ) ^ N ≤ ((4 : ℝ) ^ N) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) N]

/-- The steps along a ray are upper triangular and expanding in the coordinates of its end. -/
theorem upper_steps (m : SL(2, ℝ)) (N : ℕ) :
    let T := (lower (endCoord Φ m))⁻¹ * ((Φ m)⁻¹ * Φ (m * stretch ^ N)) *
      lower (endCoord Φ (m * stretch ^ N))
    T 1 0 = 0 ∧ (39 / 10 : ℝ) ^ N ≤ ‖T 0 0‖ ∧ ‖T 0 1‖ ≤ η * ‖T 0 0‖ := by
  induction N with
  | zero =>
    have := (signNear_step hΦ m 0).nonneg
    simp [this]
  | succ N ih =>
    intro T
    set n := m * stretch ^ N with hn
    have hn' : m * stretch ^ (N + 1) = n * stretch := by rw [hn, pow_succ, mul_assoc]
    obtain ⟨hne, he⟩ := endCoord_eq hΦ hη n
    set a := endCoord Φ n
    set b := endCoord Φ (n * stretch)
    have hs : step Φ n 0 = (Φ n)⁻¹ * Φ (n * stretch) := by simp [step]
    set T₁ := (lower a)⁻¹ * step Φ n 0 * lower b
    set U := (lower (endCoord Φ m))⁻¹ * ((Φ m)⁻¹ * Φ n) * lower a
    have hT : T = U * T₁ := by
      simp only [T, U, T₁, hn', hs, a, b]; group
    obtain ⟨hU10, hU00, hU01⟩ := ih
    have hb : ‖b‖ ≤ η := norm_endCoord_le hΦ hη _
    obtain ⟨hlow, -⟩ := near_stretch_bounds (signNear_step hΦ n 0) hη
      (hb.trans (by linarith) : ‖b‖ ≤ 1)
    have hg01 := ((signNear_step hΦ n 0).norm_apply_bounds 0 1).2
    simp [stretch] at hg01
    have hd := det_eq_one (step Φ n 0)
    set g := step Φ n 0
    obtain ⟨e00, e10, e01, e11⟩ : T₁ 0 0 = g 0 0 + g 0 1 * b ∧ T₁ 1 0 = 0 ∧ T₁ 0 1 = g 0 1 ∧
        T₁ 1 1 = (g 0 0 + g 0 1 * b)⁻¹ := by
      have ha : g 1 0 + g 1 1 * b = a * (g 0 0 + g 0 1 * b) := by
        rw [he, diskCoord, div_mul_cancel₀ _ hne]
      obtain ⟨a00, a01, a10, a11⟩ := lower_apply a
      obtain ⟨b00, b01, b10, b11⟩ := lower_apply b
      simp only [T₁, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, a00, a01, a10, a11, b00, b01, b10, b11]
      simp
      refine ⟨by ring, by linear_combination ha, by ring, ?_⟩
      refine eq_inv_of_mul_eq_one_left ?_
      linear_combination hd + g 0 1 * ha
    have e00' : (U * T₁) 0 0 = U 0 0 * T₁ 0 0 ∧ (U * T₁) 1 0 = 0 ∧
        (U * T₁) 0 1 = U 0 0 * g 0 1 + U 0 1 * T₁ 1 1 := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, e10, e01]
      refine ⟨by ring, ?_, trivial⟩
      rw [hU10]; ring
    rw [hT, e00'.1, e00'.2.1, e00'.2.2, e11, e00, norm_mul]
    refine ⟨rfl, ?_, ?_⟩
    · rw [pow_succ]
      exact mul_le_mul hU00 (by linarith) (by norm_num) (norm_nonneg _)
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_inv]
      have h1 : ‖U 0 1‖ * ‖g 0 0 + g 0 1 * b‖⁻¹ ≤ η * ‖U 0 0‖ * 1 :=
        mul_le_mul hU01 (inv_le_one_of_one_le₀ (by linarith)) (by positivity)
          (le_trans (norm_nonneg _) hU01)
      nlinarith [norm_nonneg (U 0 0), norm_nonneg (g 0 1),
        mul_le_mul_of_nonneg_left hg01 (norm_nonneg (U 0 0)),
        mul_le_mul_of_nonneg_left hlow (le_trans (norm_nonneg _) hU01)]

/-- In the coordinates of the end of a ray, a bounded neighbour of a far frame of the ray is high
above the base point. -/
theorem height_ge {B : ℝ} (r : SL(2, ℝ)) (N : ℕ) {g : SL(2, ℂ)}
    (hg : size ((Φ (r * stretch ^ N))⁻¹ * g) ≤ B) :
    (15 : ℝ) ^ N / (2 * B) ^ 2 ≤
      ((Φ r * lower (endCoord Φ r))⁻¹ • (g • basePoint)).t := by
  set w := endCoord Φ (r * stretch ^ N)
  set T := (lower (endCoord Φ r))⁻¹ * ((Φ r)⁻¹ * Φ (r * stretch ^ N)) * lower w
  set b := (lower w)⁻¹ * ((Φ (r * stretch ^ N))⁻¹ * g)
  set q := b • basePoint
  have hpq : (Φ r * lower (endCoord Φ r))⁻¹ • (g • basePoint) = T • q := by
    rw [smul_smul, smul_smul]
    congr 1
    simp only [T, b]; group
  obtain ⟨hT10, hT00, -⟩ := upper_steps hΦ hη r N
  rw [hpq, smul_t]
  have hd : T 0 0 * T 1 1 = 1 := by
    have := det_eq_one T
    rwa [show T 1 0 = 0 from hT10, mul_zero, sub_zero] at this
  have hden : denom T q = (‖T 0 0‖ ^ 2)⁻¹ := by
    simp [denom, show T 1 0 = 0 from hT10, eq_inv_of_mul_eq_one_right hd,
      Complex.normSq_eq_norm_sq]
  have hB : 0 < B := lt_of_lt_of_le (lt_of_lt_of_le one_pos (one_le_size _)) hg
  have hq : ((2 * B) ^ 2)⁻¹ ≤ q.t := by
    refine le_trans (inv_anti₀ ?_ (pow_le_pow_left₀ (size_nonneg _) ?_ 2)) (t_smul_basePoint_ge _)
    · nlinarith [one_le_size b]
    · refine (size_mul_le _ _).trans (mul_le_mul ?_ hg (size_nonneg _) (by norm_num))
      rw [size_inv]
      refine (size_lower_le ?_).trans (by norm_num)
      exact (norm_endCoord_le hΦ hη _).trans (by linarith)
  have h15 : (15 : ℝ) ^ N ≤ ‖T 0 0‖ ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hT00 2)
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
  rw [hden, div_inv_eq_mul, mul_comm q.t, div_eq_mul_inv]
  exact mul_le_mul h15 hq (by positivity) (by positivity)

/-- Frames far from the identity send the base point far, towards an end point. -/
theorem exists_height_ge {B : ℝ} (n : SL(2, ℝ)) {g : SL(2, ℂ)}
    (hg : size ((Φ n)⁻¹ * g) ≤ B) : ∃ (θ : ℝ) (N : ℕ), size n ≤ 32 * 5 ^ N ∧
      (15 : ℝ) ^ N / (2 * (9 * B)) ^ 2 ≤
        ((Φ (rotation θ) * lower (endCoord Φ (rotation θ)))⁻¹ • (g • basePoint)).t := by
  obtain ⟨θ, N, u, hn, hu, -⟩ := exists_cartan n
  refine ⟨θ, N, ?_, height_ge hΦ hη _ N ?_⟩
  · rw [hn]
    refine (size_mul_le _ _).trans ((mul_le_mul ((size_mul_le _ _).trans (mul_le_mul
      (size_rotation_le θ) (size_stretch_pow_le N) (size_nonneg _) (by norm_num))) hu
      (size_nonneg _) (by positivity)).trans ?_)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 5) N]
  have e : (Φ (rotation θ * stretch ^ N))⁻¹ * g =
      ((Φ (rotation θ * stretch ^ N))⁻¹ * Φ n) * ((Φ n)⁻¹ * g) := by group
  have h3 : size ((Φ (rotation θ * stretch ^ N))⁻¹ * Φ n) ≤ 9 := by
    rw [hn]
    refine (size_rel_le hΦ hη ?_).trans ?_ <;> rw [inv_mul_cancel_left] <;> linarith
  rw [e]
  exact (size_mul_le _ _).trans (mul_le_mul h3 hg (size_nonneg _) (by norm_num))

end SurfaceSubgroups.NearlyFuchsian

end
