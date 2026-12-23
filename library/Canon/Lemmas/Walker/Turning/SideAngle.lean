/-
The angle of the line of one handle on the second side of a sweep.
-/
import Canon.Lemmas.Walker.Turning.Lines

/-!
# The angle of a line in one handle

On the torus of the characters of one handle, let an arc run from the line `y = -x` to a line on
which one of the two generators is central.  At each of its points a null line of the handle is
given, which depends continuously on the point.  Its matrix in the frame over all characters has a
continuous argument, `ComparisonTheorems.Walker.sideAngle`.

## Main definitions

* `ComparisonTheorems.Walker.sideAngle`: the argument.
* `ComparisonTheorems.Walker.IsSidePoint`: the points of the arcs, with their lines.

## Main results

* `ComparisonTheorems.Walker.continuous_sideAngle`
* `ComparisonTheorems.Walker.IsSidePoint.exp_sideAngle`
-/

open Complex Set
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

/-- A continuous argument, in turns, of the line `angleVector x y X Y` for `X ≥ 0 ≥ Y`, up to one
half. -/
def sideAngle (x y X Y : ℝ) : ℝ :=
  if |x| ≤ |y| + 1 / 4 then
    if |y| ≤ |x| + 1 / 4 then arg (X + Y * I) / π else 4 * |x| - 1 - arg (X + Y * I) / π
  else 1 - 4 * |x| - arg (X + Y * I) / π

/-- The points `(x, y)` with coordinates of different signs, and the lines at these points. -/
structure IsSidePoint (x y X Y : ℝ) : Prop where
  /-- The first logarithm is at most one half. -/
  fst_le_half : |x| ≤ 1 / 2
  /-- The second logarithm is at most one half. -/
  snd_le_half : |y| ≤ 1 / 2
  /-- The two logarithms have different signs. -/
  signs : x * y ≤ 0
  /-- The first component of the line is not negative. -/
  fst_nonneg : 0 ≤ X
  /-- The second component of the line is not positive. -/
  snd_nonpos : Y ≤ 0
  /-- One of the components is not zero. -/
  ne_zero : X ≠ 0 ∨ Y ≠ 0
  /-- The line is a null line. -/
  mul_sin : X * Real.sin (2 * π * y) = Y * Real.sin (2 * π * x)

/-- The argument of a complex number in the fourth quadrant. -/
lemma arg_eq_of_mul_sin {X Y φ : ℝ} (hX : 0 ≤ X) (hY : Y ≤ 0) (h : X ≠ 0 ∨ Y ≠ 0)
    (hφ : φ ∈ Icc (-(π / 2)) 0) (hφ' : X * Real.sin φ = Y * Real.cos φ) :
    arg (X + Y * I) = φ := by
  have hπ := Real.pi_pos
  have h1 : 0 ≤ Real.cos φ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ.1 (by linarith [hφ.2])
  have h2 : Real.sin φ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ.2 (by linarith [hφ.1])
  have h3 := Real.sin_sq_add_cos_sq φ
  have h4 : X = (X * Real.cos φ + Y * Real.sin φ) * Real.cos φ := by
    linear_combination (-X) * h3 + Real.sin φ * hφ'
  have h5 : Y = (X * Real.cos φ + Y * Real.sin φ) * Real.sin φ := by
    linear_combination (-Y) * h3 - Real.cos φ * hφ'
  have h6 : 0 < X * Real.cos φ + Y * Real.sin φ := by
    refine lt_of_le_of_ne (add_nonneg (mul_nonneg hX h1)
      (mul_nonneg_of_nonpos_of_nonpos hY h2)) fun h0 => ?_
    rw [← h0, zero_mul] at h4 h5
    exact h.elim (fun h => h h4) fun h => h h5
  rw [← arg_mul_cos_add_sin_mul_I h6 (θ := φ) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩,
    ← ofReal_cos, ← ofReal_sin]
  congr 1
  generalize X * Real.cos φ + Y * Real.sin φ = r at h4 h5
  rw [h4, h5]
  push_cast
  ring

/-- The line at the absolute values of the two logarithms. -/
lemma IsSidePoint.mul_sin_abs {x y X Y : ℝ} (h : IsSidePoint x y X Y) :
    X * Real.sin (2 * π * |y|) = -(Y * Real.sin (2 * π * |x|)) := by
  have h1 := h.mul_sin
  have h2 := h.signs
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_nonneg (nonneg_of_mul_nonpos_right h2 hx), abs_of_neg hx, mul_neg, Real.sin_neg, h1]
    ring
  · rcases abs_cases y with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> simp at h1 ⊢ <;> exact h1
  · rw [abs_of_nonpos (nonpos_of_mul_nonpos_right h2 hx), abs_of_pos hx, mul_neg, Real.sin_neg,
      ← h1]
    ring

/-- The line where the first logarithm is larger by one quarter. -/
lemma IsSidePoint.arg_eq {x y X Y : ℝ} (h : IsSidePoint x y X Y) (hxy : |x| = |y| + 1 / 4) :
    arg (X + Y * I) = π / 2 - 2 * π * |x| := by
  have hπ := Real.pi_pos
  have h1 := h.mul_sin_abs
  have h2 := h.fst_le_half
  have h3 := abs_nonneg y
  rw [show 2 * π * |y| = 2 * π * |x| - π / 2 by rw [hxy]; ring, Real.sin_sub_pi_div_two] at h1
  exact arg_eq_of_mul_sin h.fst_nonneg h.snd_nonpos h.ne_zero ⟨by nlinarith, by nlinarith⟩
    (by rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; linarith)

/-- The line where the second logarithm is larger by one quarter. -/
lemma IsSidePoint.arg_eq' {x y X Y : ℝ} (h : IsSidePoint x y X Y) (hxy : |y| = |x| + 1 / 4) :
    arg (X + Y * I) = 2 * π * |x| - π / 2 := by
  have hπ := Real.pi_pos
  have h1 := h.mul_sin_abs
  have h2 := h.snd_le_half
  have h3 := abs_nonneg x
  rw [show 2 * π * |y| = 2 * π * |x| + π / 2 by rw [hxy]; ring, Real.sin_add_pi_div_two] at h1
  exact arg_eq_of_mul_sin h.fst_nonneg h.snd_nonpos h.ne_zero ⟨by nlinarith, by nlinarith⟩
    (by rw [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]; linarith)

/-- The angle where the first logarithm is larger. -/
lemma IsSidePoint.sideAngle_eq {x y X Y : ℝ} (h : IsSidePoint x y X Y) (hxy : |y| + 1 / 4 ≤ |x|) :
    sideAngle x y X Y = 1 - 4 * |x| - arg (X + Y * I) / π := by
  rcases hxy.lt_or_eq with h1 | h1
  · rw [sideAngle, if_neg h1.not_ge]
  · rw [sideAngle, if_pos h1.ge, if_pos (by linarith), h.arg_eq h1.symm]
    field_simp
    ring

/-- The angle where the second logarithm is larger. -/
lemma IsSidePoint.sideAngle_eq' {x y X Y : ℝ} (h : IsSidePoint x y X Y) (hxy : |x| + 1 / 4 ≤ |y|) :
    sideAngle x y X Y = 4 * |x| - 1 - arg (X + Y * I) / π := by
  rw [sideAngle, if_pos (by linarith)]
  rcases hxy.lt_or_eq with h1 | h1
  · rw [if_neg h1.not_ge]
  · rw [if_pos h1.ge, h.arg_eq' h1.symm]
    field_simp
    ring

/-- The angle is continuous. -/
lemma continuous_sideAngle {S : Type*} [TopologicalSpace S] {x y X Y : S → ℝ} (hx : Continuous x)
    (hy : Continuous y) (hX : Continuous X) (hY : Continuous Y)
    (h : ∀ s, IsSidePoint (x s) (y s) (X s) (Y s)) :
    Continuous fun s => sideAngle (x s) (y s) (X s) (Y s) := by
  have h1 : Continuous fun s => arg (X s + Y s * I) := by
    refine continuous_iff_continuousAt.2 fun s => (continuousAt_arg ?_).comp (by fun_prop)
    rw [mem_slitPlane_iff]
    have h2 := (h s).ne_zero
    have h3 := (h s).fst_nonneg
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add]
    rcases h3.lt_or_eq with h4 | h4
    · exact .inl (by simpa using h4)
    · exact .inr (by simpa [← h4] using h2)
  refine Continuous.if_le (Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    fun s hs => ?_) (by fun_prop) (by fun_prop) (by fun_prop) fun s hs => ?_
  · rw [(h s).arg_eq' hs]
    field_simp
    ring
  · rw [if_pos (by linarith), (h s).arg_eq hs]
    field_simp
    ring

/-- The complex number `z / conj z`. -/
lemma div_conj_eq_exp {z : ℂ} (hz : z ≠ 0) : z / conj z = exp (2 * arg z * I) := by
  rw [div_eq_iff (by simpa using hz)]
  nth_rewrite 1 [← norm_mul_exp_arg_mul_I z]
  nth_rewrite 4 [← norm_mul_exp_arg_mul_I z]
  rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_I, conj_ofReal, mul_left_comm, ← exp_add]
  ring_nf

/-- The matrix of the line has the argument `sideAngle`. -/
lemma IsSidePoint.exp_sideAngle {x y X Y : ℝ} (h : IsSidePoint x y X Y) :
    exp (2 * π * (sideAngle x y X Y + 1 / 2 : ℝ) * I) =
      -(exp (-(8 * π * round (2 * (x + y)) * x) * I) *
        (((-1) ^ round (2 * (x + y)) * X + Y * I) /
          ((-1) ^ round (2 * (x + y)) * X - Y * I))) := by
  have hz : (X + Y * I : ℂ) ≠ 0 := fun h0 => by
    have h1 := congrArg re h0
    have h2 := congrArg im h0
    simp at h1 h2
    exact h.ne_zero.elim (fun h => h h1) fun h => h h2
  have h1 := div_conj_eq_exp hz
  rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, mul_neg, ← sub_eq_add_neg] at h1
  have h2 := abs_le.1 (abs_sub_round (2 * (x + y)))
  set k := round (2 * (x + y)) with hk
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- the sum of the logarithms is the difference of the absolute values, up to a sign
  have h3 : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * x = |x| ∧ σ * y = -|y| := by
    have h4 := h.signs
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact ⟨-1, .inr rfl, by rw [abs_of_neg hx]; ring,
        by rw [abs_of_nonneg (nonneg_of_mul_nonpos_right h4 hx)]; ring⟩
    · rcases le_total y 0 with hy | hy
      · exact ⟨1, .inl rfl, by simp, by rw [abs_of_nonpos hy]; ring⟩
      · exact ⟨-1, .inr rfl, by simp, by rw [abs_of_nonneg hy]; ring⟩
    · exact ⟨1, .inl rfl, by rw [abs_of_pos hx]; ring,
        by rw [abs_of_nonpos (nonpos_of_mul_nonpos_right h4 hx)]; ring⟩
  obtain ⟨σ, hσ, hσx, hσy⟩ := h3
  have h4 : σ * (x + y) = |x| - |y| := by rw [mul_add, hσx, hσy]; ring
  have h5 : k = 0 ∨ k = 1 ∨ k = -1 := by
    have h5 := h.fst_le_half
    have h6 := h.snd_le_half
    have h7 := abs_nonneg x
    have h8 := abs_nonneg y
    have h9 : |x + y| ≤ 1 / 2 := abs_le.2 (by
      rcases hσ with rfl | rfl <;> constructor <;> linarith)
    have h7 := abs_le.1 h9
    have h8 : (-2 : ℝ) < k := by linarith [h2.1, h2.2, h7.1]
    have h9 : (k : ℝ) < 2 := by linarith [h2.1, h2.2, h7.2]
    have h10 : -2 < k := by exact_mod_cast h8
    have h11 : k < 2 := by exact_mod_cast h9
    omega
  rcases h5 with h5 | h5
  · rw [h5] at h2 ⊢
    push_cast at h2
    have h6 : |x| ≤ |y| + 1 / 4 ∧ |y| ≤ |x| + 1 / 4 := by
      rcases hσ with rfl | rfl <;> constructor <;> linarith [h2.1, h2.2]
    rw [sideAngle, if_pos h6.1, if_pos h6.2, zpow_zero, one_mul, h1, Int.cast_zero, mul_zero,
      zero_mul, neg_zero, zero_mul, exp_zero, one_mul, ← exp_add_pi_mul_I]
    congr 1
    push_cast
    field_simp
  · have h6 : ∃ n : ℤ, sideAngle x y X Y = 1 + 2 * n - 4 * (k * x) - arg (X + Y * I) / π := by
      have h7 : |y| + 1 / 4 ≤ |x| ∧ k * x = |x| ∨ |x| + 1 / 4 ≤ |y| ∧ k * x = -|x| := by
        rcases h5 with h5 | h5 <;> rw [h5] at h2 ⊢ <;> push_cast at h2 ⊢ <;>
          rcases hσ with rfl | rfl
        · exact .inl ⟨by linarith [h2.1], hσx⟩
        · exact .inr ⟨by linarith [h2.1], by linarith⟩
        · exact .inr ⟨by linarith [h2.2], by linarith⟩
        · exact .inl ⟨by linarith [h2.2], hσx⟩
      rcases h7 with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · exact ⟨0, by rw [h.sideAngle_eq h7, h8]; push_cast; ring⟩
      · exact ⟨-1, by rw [h.sideAngle_eq' h7, h8]; push_cast; ring⟩
    obtain ⟨n, h6⟩ := h6
    have h7 : (-X + Y * I : ℂ) / (-X - Y * I) = exp (-(2 * arg (X + Y * I) * I)) := by
      rw [Complex.exp_neg, ← h1, inv_div, ← neg_div_neg_eq]
      ring_nf
    have h9 : (-1 : ℂ) ^ k = -1 := by rcases h5 with h5 | h5 <;> rw [h5] <;> simp
    rw [h6, h9, neg_one_mul, h7, ← exp_add, ← exp_add_pi_mul_I, exp_eq_exp_iff_exists_int]
    refine ⟨1 + 2 * n, ?_⟩
    push_cast
    field_simp
    ring

end ComparisonTheorems.Walker
