import Canon.Lemmas.SurfaceSubgroups.GoodPants.Frame

/-!
# Feet and traces as functions of one matrix

Fix the negated trace `e^R v` of the first cuff, `v` near `1`, and a frame diagonalising it. A
second matrix `b`, read in that frame and moved by `axisShift (R / 2)` on both sides, becomes a
matrix `X` with entries of size `e^(R / 2)`. The scaled negated traces of `b` and of the product
are linear in `X`, and the foot is the ratio of an entry of `X` to the off-diagonal entry.

## Main results

* `Hyperbolic.GoodPants.footCoord_recentre`: the dictionary with pairs and their frames.
* `Hyperbolic.GoodPants.norm_entry_le`: matrices with scaled traces near one and bounded foot
  coordinate have all entries of size `e^(R / 2)`.
* `Hyperbolic.GoodPants.norm_footCoord_sub_le`: the foot coordinate is Lipschitz under small
  two-sided translations, uniformly in `R`.
-/

open Complex Matrix MatrixGroups

noncomputable section

namespace Hyperbolic.GoodPants

/-- A matrix read in a frame of the first cuff, moved to where its entries are balanced. -/
def recentre (R : ℝ) (M : SL(2, ℂ)) : SL(2, ℂ) :=
  axisShift (R / 2) * M * axisShift (R / 2)

/-- The negated trace of `b`, divided by `e^R`, as a function of the recentred matrix. -/
def scaledTrace₂ (R : ℝ) (X : SL(2, ℂ)) : ℂ :=
  -(X.1 0 0 * (Real.exp (-(3 * R / 2)) : ℝ) + X.1 1 1 * (Real.exp (-(R / 2)) : ℝ))

/-- The negated trace of `a b`, divided by `e^R`, as a function of the recentred matrix, `l` being
the eigenvalue of the first cuff. -/
def scaledTrace₃ (R : ℝ) (l : ℂ) (X : SL(2, ℂ)) : ℂ :=
  X.1 0 0 * (l * (Real.exp (-(3 * R / 2)) : ℝ)) + X.1 1 1 * (l⁻¹ * (Real.exp (-(R / 2)) : ℝ))

/-- The exponential of the foot as a function of the recentred matrix. -/
def footCoord (R : ℝ) (v : ℂ) (X : SL(2, ℂ)) : ℂ :=
  X.1 0 1 / offDiag ((Real.exp R : ℝ) * v) ((Real.exp R : ℝ) * scaledTrace₂ R X)
    ((Real.exp R : ℝ) * scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X)

/-- The entries of a recentred matrix. -/
theorem coe_recentre (R : ℝ) (M : SL(2, ℂ)) :
    (recentre R M).1 = !![(Real.exp (R / 2) : ℝ) * M.1 0 0, M.1 0 1;
      M.1 1 0, (Real.exp (-(R / 2)) : ℝ) * M.1 1 1] := by
  have e0 : exp ((R : ℂ) / 4) * exp (-((R : ℂ) / 4)) = 1 := by rw [← Complex.exp_add]; simp
  have e1 : ((Real.exp (R / 2) : ℝ) : ℂ) = exp ((R : ℂ) / 4) * exp ((R : ℂ) / 4) := by
    rw [← Complex.exp_add, ofReal_exp]; push_cast; ring_nf
  have e2 : ((Real.exp (-(R / 2)) : ℝ) : ℂ) =
      exp (-((R : ℂ) / 4)) * exp (-((R : ℂ) / 4)) := by
    rw [← Complex.exp_add, ofReal_exp]; push_cast; ring_nf
  rw [e1, e2, recentre]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_axisShift, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, show (R : ℂ) / 2 / 2 = R / 4 by ring]
  · ring
  · linear_combination M.1 0 1 * e0
  · linear_combination M.1 1 0 * e0
  · ring

/-- For a frame of the first cuff, the functions of the recentred matrix are the scaled traces. -/
theorem scaledTrace_recentre {a b g : SL(2, ℂ)} {l : ℂ} (R : ℝ)
    (hg : (g⁻¹ * a * g).1 = !![-l, 0; 0, -l⁻¹]) :
    (Real.exp R : ℝ) * scaledTrace₂ R (recentre R (g⁻¹ * b * g)) = negTrace b ∧
      (Real.exp R : ℝ) * scaledTrace₃ R l (recentre R (g⁻¹ * b * g)) = negTrace (a * b) := by
  have h2 : negTrace (g⁻¹ * b * g) = negTrace b := negTrace_conj' g b
  have h3 : negTrace ((g⁻¹ * a * g) * (g⁻¹ * b * g)) = negTrace (a * b) := by
    rw [show (g⁻¹ * a * g) * (g⁻¹ * b * g) = g⁻¹ * (a * b) * g by group, negTrace_conj']
  rw [negTrace, SpecialLinearGroup.coe_mul (g⁻¹ * a * g), hg] at h3
  rw [negTrace] at h2
  have e1 : ((Real.exp R : ℝ) : ℂ) * (Real.exp (-(3 * R / 2)) : ℝ) * (Real.exp (R / 2) : ℝ) =
      1 := by
    rw [← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have e2 : ((Real.exp R : ℝ) : ℂ) * (Real.exp (-(R / 2)) : ℝ) * (Real.exp (-(R / 2)) : ℝ) =
      1 := by
    rw [← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  simp only [scaledTrace₂, scaledTrace₃, coe_recentre]
  generalize g⁻¹ * b * g = M at h2 h3 ⊢
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h3
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor
  · rw [← h2]
    linear_combination (-M.1 0 0) * e1 - M.1 1 1 * e2
  · rw [← h3]
    linear_combination (l * M.1 0 0) * e1 + l⁻¹ * M.1 1 1 * e2

/-- The foot coordinate of the recentred matrix is the exponential of the foot. -/
theorem footCoord_recentre {a b g : SL(2, ℂ)} (R : ℝ) {v f : ℂ}
    (hv : negTrace a = (Real.exp R : ℝ) * v)
    (hg : (g⁻¹ * a * g).1 = !![-eigen (negTrace a), 0; 0, -(eigen (negTrace a))⁻¹])
    (hgood : IsGood (negTrace a) (negTrace b) (negTrace (a * b)))
    (hf : IsFrame a b (g * axisShift f)) :
    footCoord R v (recentre R (g⁻¹ * b * g)) = exp f := by
  obtain ⟨e2, e3⟩ := scaledTrace_recentre (b := b) R hg
  rw [footCoord, ← hv, e2, e3, coe_recentre]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [hf.foot, mul_div_assoc, div_self hgood.offDiag_ne_zero, mul_one]

/-- The chosen square root has nonnegative real part. -/
theorem sqrt_re_nonneg (z : ℂ) : 0 ≤ z.sqrt.re := by
  rw [Complex.sqrt, cpow_inv_two_re]; positivity

/-- The square root of a number of positive real part keeps a definite real part. -/
theorem le_sqrt_re {z : ℂ} {c : ℝ} (h : c ^ 2 ≤ z.re) : c ≤ z.sqrt.re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  refine Real.le_sqrt_of_sq_le ?_
  have := re_le_norm z
  linarith

/-- The square root of a number near one is near one. -/
theorem norm_sqrt_sub_one_le (z : ℂ) : ‖z.sqrt - 1‖ ≤ ‖z - 1‖ := by
  have h1 : 1 ≤ ‖z.sqrt + 1‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re, one_re]
    linarith [sqrt_re_nonneg z]
  calc ‖z.sqrt - 1‖ ≤ ‖z.sqrt - 1‖ * ‖z.sqrt + 1‖ := le_mul_of_one_le_right (norm_nonneg _) h1
    _ = ‖z - 1‖ := by
        rw [← norm_mul]; congr 1; linear_combination sqrt_sq z

/-- For large `u` the root `eigen u` is `u` up to a relative error `2 / ‖u‖²`. -/
theorem norm_eigen_sub_le {u : ℂ} (hu : u ≠ 0) : ‖eigen u - u‖ ≤ 2 / ‖u‖ := by
  have h := norm_sqrt_sub_one_le (1 - 4 / u ^ 2)
  rw [sub_sub_cancel_left, norm_neg, norm_div, norm_pow,
    show ‖(4 : ℂ)‖ = 4 by norm_num] at h
  have e : eigen u - u = u * ((1 - 4 / u ^ 2).sqrt - 1) / 2 := by unfold eigen; ring
  rw [e, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  calc ‖u‖ * ‖Complex.sqrt (1 - 4 / u ^ 2) - (1 : ℂ)‖ / 2 ≤ ‖u‖ * (4 / ‖u‖ ^ 2) / 2 := by gcongr
    _ = 2 / ‖u‖ := by field_simp; ring

/-- The size of the root and of the difference of the roots, for `u` of size `e^R`. -/
theorem norm_eigen_bounds {R : ℝ} {v : ℂ} (hR : 10 ≤ R) (hv : ‖v - 1‖ ≤ 1 / 3) :
    (Real.exp R) / 2 ≤ ‖eigen ((Real.exp R : ℝ) * v)‖ ∧
      ‖eigen ((Real.exp R : ℝ) * v)‖ ≤ 2 * Real.exp R ∧
      ‖eigen ((Real.exp R : ℝ) * v) - (eigen ((Real.exp R : ℝ) * v))⁻¹‖ ≤ 2 * Real.exp R ∧
      (Real.exp R) / 2 ≤
        ‖eigen ((Real.exp R : ℝ) * v) - (eigen ((Real.exp R : ℝ) * v))⁻¹‖ := by
  have h11 : 11 ≤ Real.exp R := le_trans (by linarith) (Real.add_one_le_exp R)
  set u := ((Real.exp R : ℝ) : ℂ) * v with hu
  have hv1 : 2 / 3 ≤ ‖v‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - v)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have hv2 : ‖v‖ ≤ 4 / 3 := by
    have := norm_le_norm_add_norm_sub' v (1 : ℂ)
    rw [norm_one] at this
    linarith
  have hnu : ‖u‖ = Real.exp R * ‖v‖ := by
    rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos R).le]
  have hu1 : 2 / 3 * Real.exp R ≤ ‖u‖ := by rw [hnu]; nlinarith
  have hu2 : ‖u‖ ≤ 4 / 3 * Real.exp R := by rw [hnu]; nlinarith
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by linarith)
  have hd : ‖eigen u - u‖ ≤ 1 / 2 := (norm_eigen_sub_le hu0).trans (by
    rw [div_le_iff₀ (norm_pos_iff.2 hu0)]; linarith)
  have h1 := norm_sub_norm_le u (eigen u)
  rw [norm_sub_rev] at h1
  have h2 := norm_le_norm_add_norm_sub' (eigen u) u
  have hinv : ‖(eigen u)⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv]
    refine (inv_le_comm₀ (by linarith) (by norm_num)).2 ?_
    linarith
  have h3 := norm_sub_norm_le (eigen u) (eigen u)⁻¹
  have h4 := norm_sub_le (eigen u) (eigen u)⁻¹
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `markov` of three numbers of size `e^R` has real part at least `e^(3R) / 100`. -/
theorem markov_re_ge {R : ℝ} {v₁ v₂ v₃ : ℂ} (hR : 10 ≤ R) (h₁ : ‖v₁ - 1‖ ≤ 1 / 4)
    (h₂ : ‖v₂ - 1‖ ≤ 1 / 4) (h₃ : ‖v₃ - 1‖ ≤ 1 / 4) :
    Real.exp R ^ 3 / 100 ≤ (markov ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂)
      ((Real.exp R : ℝ) * v₃)).re := by
  have h11 : 11 ≤ Real.exp R := le_trans (by linarith) (Real.add_one_le_exp R)
  have hb : ∀ {v : ℂ}, ‖v - 1‖ ≤ 1 / 4 → |v.re - 1| ≤ 1 / 4 ∧ |v.im| ≤ 1 / 4 := fun {v} h =>
    ⟨by simpa using (abs_re_le_norm (v - 1)).trans h,
      by simpa using (abs_im_le_norm (v - 1)).trans h⟩
  obtain ⟨a1, b1⟩ := hb h₁
  obtain ⟨a2, b2⟩ := hb h₂
  obtain ⟨a3, b3⟩ := hb h₃
  rw [abs_le] at a1 a2 a3 b1 b2 b3
  have hnorm : ∀ {v : ℂ}, ‖v - 1‖ ≤ 1 / 4 → ‖v - 1‖ ≤ 1 / 4 ∧ ‖v‖ ≤ 5 / 4 := fun {v} h => by
    refine ⟨h, (norm_le_norm_add_norm_sub' v (1 : ℂ)).trans ?_⟩
    rw [norm_one]; linarith
  have hprod : 1 / 25 ≤ (v₁ * v₂ * v₃).re := by
    have e : v₁ * v₂ * v₃ - 1 = (v₁ - 1) * (v₂ * v₃) + (v₂ - 1) * v₃ + (v₃ - 1) := by ring
    have : ‖v₁ * v₂ * v₃ - 1‖ ≤ 1 / 4 * (5 / 4 * (5 / 4)) + 1 / 4 * (5 / 4) + 1 / 4 := by
      rw [e]
      refine (norm_add₃_le).trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      gcongr
      · exact (hnorm h₂).2
      · exact (hnorm h₃).2
      · exact (hnorm h₃).2
    have h' := (abs_re_le_norm (v₁ * v₂ * v₃ - 1)).trans this
    rw [abs_le, sub_re, one_re] at h'
    linarith
  have hsq : ∀ {v : ℂ}, -(1 / 4 : ℝ) ≤ v.im → v.im ≤ 1 / 4 → 3 / 4 ≤ v.re → 0 ≤ (v ^ 2).re :=
    fun {v} x y z => by rw [sq, mul_re]; nlinarith
  have s1 := hsq b1.1 b1.2 (by linarith)
  have s2 := hsq b2.1 b2.2 (by linarith)
  have s3 := hsq b3.1 b3.2 (by linarith)
  have e : (markov ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂) ((Real.exp R : ℝ) * v₃)).re =
      Real.exp R ^ 2 * ((v₁ ^ 2).re + (v₂ ^ 2).re + (v₃ ^ 2).re) +
        Real.exp R ^ 3 * (v₁ * v₂ * v₃).re - 4 := by
    have e' : markov ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂) ((Real.exp R : ℝ) * v₃) =
        ((Real.exp R ^ 2 : ℝ) : ℂ) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) +
          ((Real.exp R ^ 3 : ℝ) : ℂ) * (v₁ * v₂ * v₃) - 4 := by
      unfold markov; push_cast; ring
    rw [e', sub_re, add_re, re_ofReal_mul, re_ofReal_mul, add_re, add_re]
    norm_num
  rw [e]
  have h3 : (1000 : ℝ) ≤ Real.exp R ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
    h11 3)
  nlinarith [mul_nonneg (sq_nonneg (Real.exp R)) (add_nonneg (add_nonneg s1 s2) s3)]

/-- The off-diagonal entry has size `e^(R / 2)` for traces of size `e^R`. -/
theorem norm_offDiag_bounds {R : ℝ} {v₁ v₂ v₃ : ℂ} (hR : 10 ≤ R) (h₁ : ‖v₁ - 1‖ ≤ 1 / 4)
    (h₂ : ‖v₂ - 1‖ ≤ 1 / 4) (h₃ : ‖v₃ - 1‖ ≤ 1 / 4) :
    Real.exp (R / 2) / 20 ≤ ‖offDiag ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂)
        ((Real.exp R : ℝ) * v₃)‖ ∧
      ‖offDiag ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂) ((Real.exp R : ℝ) * v₃)‖ ≤
        6 * Real.exp (R / 2) := by
  have h11 : 11 ≤ Real.exp R := le_trans (by linarith) (Real.add_one_le_exp R)
  obtain ⟨-, -, dhi, dlo⟩ := norm_eigen_bounds hR (h₁.trans (by norm_num))
  have hN : Real.exp (R / 2) ^ 2 = Real.exp R := by rw [← Real.exp_nat_mul]; ring_nf
  have hNp := Real.exp_pos (R / 2)
  set N := Real.exp (R / 2)
  set K := markov ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂) ((Real.exp R : ℝ) * v₃) with hK
  set d := eigen ((Real.exp R : ℝ) * v₁) - (eigen ((Real.exp R : ℝ) * v₁))⁻¹
  have hlo : N ^ 3 / 10 ≤ ‖K.sqrt‖ := by
    refine le_trans (le_sqrt_re ?_) (re_le_norm _)
    rw [div_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hN]
    exact le_trans (le_of_eq (by norm_num)) (markov_re_ge hR h₁ h₂ h₃)
  have hb : ∀ {v : ℂ}, ‖v - 1‖ ≤ 1 / 4 → ‖((Real.exp R : ℝ) : ℂ) * v‖ ≤ 5 / 4 * Real.exp R :=
    fun {v} h => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos R).le, mul_comm]
      gcongr
      refine (norm_le_norm_add_norm_sub' v (1 : ℂ)).trans ?_
      rw [norm_one]; linarith
  have hhi : ‖K.sqrt‖ ≤ 3 * N ^ 3 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [← norm_pow, sqrt_sq, mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hN]
    have q1 := hb h₁
    have q2 := hb h₂
    have q3 := hb h₃
    calc ‖K‖ ≤ (5 / 4 * Real.exp R) ^ 2 + (5 / 4 * Real.exp R) ^ 2 + (5 / 4 * Real.exp R) ^ 2 +
          (5 / 4 * Real.exp R) * (5 / 4 * Real.exp R) * (5 / 4 * Real.exp R) + 4 := by
          rw [hK, markov]
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add₃_le).trans ?_) ?_)) (by norm_num))
          · rw [norm_pow, norm_pow, norm_pow]
            gcongr
          · rw [norm_mul, norm_mul]
            gcongr
      _ ≤ 3 ^ 2 * Real.exp R ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) h11 3]
  have hdp : 0 < ‖d‖ := by linarith
  rw [offDiag, norm_div, norm_neg, ← hK]
  constructor
  · rw [le_div_iff₀ hdp]
    calc N / 20 * ‖d‖ ≤ N / 20 * (2 * Real.exp R) := by gcongr
      _ = N ^ 3 / 10 := by rw [← hN]; ring
      _ ≤ ‖K.sqrt‖ := hlo
  · rw [div_le_iff₀ hdp]
    calc ‖K.sqrt‖ ≤ 3 * N ^ 3 := hhi
      _ = 6 * N * (Real.exp R / 2) := by rw [← hN]; ring
      _ ≤ 6 * N * ‖d‖ := by gcongr

/-- The off-diagonal entry is Lipschitz in the last two scaled traces. -/
theorem norm_offDiag_sub_le {R : ℝ} {v₁ v₂ v₃ v₂' v₃' : ℂ} (hR : 10 ≤ R)
    (h₁ : ‖v₁ - 1‖ ≤ 1 / 4) (h₂ : ‖v₂ - 1‖ ≤ 1 / 4) (h₃ : ‖v₃ - 1‖ ≤ 1 / 4)
    (h₂' : ‖v₂' - 1‖ ≤ 1 / 4) (h₃' : ‖v₃' - 1‖ ≤ 1 / 4) :
    ‖offDiag ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂) ((Real.exp R : ℝ) * v₃) -
        offDiag ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂') ((Real.exp R : ℝ) * v₃')‖ ≤
      30 * Real.exp (R / 2) * (‖v₂ - v₂'‖ + ‖v₃ - v₃'‖) := by
  have h11 : 11 ≤ Real.exp R := le_trans (by linarith) (Real.add_one_le_exp R)
  obtain ⟨-, -, -, dlo⟩ := norm_eigen_bounds hR (h₁.trans (by norm_num))
  have hN : Real.exp (R / 2) ^ 2 = Real.exp R := by rw [← Real.exp_nat_mul]; ring_nf
  have hNp := Real.exp_pos (R / 2)
  set N := Real.exp (R / 2)
  set d := eigen ((Real.exp R : ℝ) * v₁) - (eigen ((Real.exp R : ℝ) * v₁))⁻¹ with hd
  set K := markov ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂) ((Real.exp R : ℝ) * v₃) with hK
  set K' := markov ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * v₂') ((Real.exp R : ℝ) * v₃')
    with hK'
  have hlo : ∀ {w₂ w₃ : ℂ}, ‖w₂ - 1‖ ≤ 1 / 4 → ‖w₃ - 1‖ ≤ 1 / 4 → N ^ 3 / 10 ≤
      (markov ((Real.exp R : ℝ) * v₁) ((Real.exp R : ℝ) * w₂)
        ((Real.exp R : ℝ) * w₃)).sqrt.re := fun {w₂ w₃} a b => by
    refine le_sqrt_re ?_
    rw [div_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hN]
    exact le_trans (le_of_eq (by norm_num)) (markov_re_ge hR h₁ a b)
  have hsum : N ^ 3 / 5 ≤ ‖K.sqrt + K'.sqrt‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re]
    linarith [hlo h₂ h₃, hlo h₂' h₃']
  have hbd : ∀ {v : ℂ}, ‖v - 1‖ ≤ 1 / 4 → ‖v‖ ≤ 5 / 4 := fun {v} h => by
    refine (norm_le_norm_add_norm_sub' v (1 : ℂ)).trans ?_
    rw [norm_one]; linarith
  have hdiff : ‖K - K'‖ ≤ 3 * Real.exp R ^ 3 * (‖v₂ - v₂'‖ + ‖v₃ - v₃'‖) := by
    have e : K - K' = ((Real.exp R : ℝ) : ℂ) ^ 2 * ((v₂ - v₂') * (v₂ + v₂') +
        (v₃ - v₃') * (v₃ + v₃')) + ((Real.exp R : ℝ) : ℂ) ^ 3 * (v₁ * ((v₂ - v₂') * v₃ +
          v₂' * (v₃ - v₃'))) := by
      rw [hK, hK', markov, markov]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos R).le]
    have a1 : ‖(v₂ - v₂') * (v₂ + v₂') + (v₃ - v₃') * (v₃ + v₃')‖ ≤
        5 / 2 * (‖v₂ - v₂'‖ + ‖v₃ - v₃'‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, mul_add]
      have := (norm_add_le v₂ v₂').trans (add_le_add (hbd h₂) (hbd h₂'))
      have := (norm_add_le v₃ v₃').trans (add_le_add (hbd h₃) (hbd h₃'))
      nlinarith [norm_nonneg (v₂ - v₂'), norm_nonneg (v₃ - v₃')]
    have a2 : ‖(v₂ - v₂') * v₃ + v₂' * (v₃ - v₃')‖ ≤ 5 / 4 * (‖v₂ - v₂'‖ + ‖v₃ - v₃'‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, mul_add]
      nlinarith [hbd h₃, hbd h₂', norm_nonneg (v₂ - v₂'), norm_nonneg (v₃ - v₃')]
    set D := ‖v₂ - v₂'‖ + ‖v₃ - v₃'‖
    have hD : 0 ≤ D := by positivity
    calc Real.exp R ^ 2 * ‖(v₂ - v₂') * (v₂ + v₂') + (v₃ - v₃') * (v₃ + v₃')‖ +
          Real.exp R ^ 3 * (‖v₁‖ * ‖(v₂ - v₂') * v₃ + v₂' * (v₃ - v₃')‖)
        ≤ Real.exp R ^ 2 * (5 / 2 * D) + Real.exp R ^ 3 * (5 / 4 * (5 / 4 * D)) := by
          gcongr
          exact hbd h₁
      _ ≤ 3 * Real.exp R ^ 3 * D := by
          nlinarith [mul_le_mul_of_nonneg_left h11 (mul_nonneg hD (sq_nonneg (Real.exp R)))]
  have hsq : ‖K.sqrt - K'.sqrt‖ * ‖K.sqrt + K'.sqrt‖ = ‖K - K'‖ := by
    rw [← norm_mul]; congr 1; linear_combination sqrt_sq K - sqrt_sq K'
  have hmain : ‖K.sqrt - K'.sqrt‖ ≤ 15 * N ^ 3 * (‖v₂ - v₂'‖ + ‖v₃ - v₃'‖) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < N ^ 3 / 5 by positivity)
    calc ‖K.sqrt - K'.sqrt‖ * (N ^ 3 / 5) ≤ ‖K - K'‖ := by rw [← hsq]; gcongr
      _ ≤ _ := by
          refine hdiff.trans (le_of_eq ?_)
          rw [← hN]; ring
  rw [offDiag, offDiag, ← hK, ← hK', ← hd, ← sub_div, neg_sub_neg, norm_div, norm_sub_rev,
    div_le_iff₀ (by linarith)]
  refine hmain.trans ?_
  calc 15 * N ^ 3 * (‖v₂ - v₂'‖ + ‖v₃ - v₃'‖)
      = 30 * N * (‖v₂ - v₂'‖ + ‖v₃ - v₃'‖) * (Real.exp R / 2) := by rw [← hN]; ring
    _ ≤ _ := by gcongr

/-- The foot coordinate is Lipschitz in the matrix, all entries being of size `e^(R / 2)`. -/
theorem norm_footCoord_sub_le {R δ : ℝ} {v : ℂ} {X Y : SL(2, ℂ)} (hR : 10 ≤ R)
    (hv : ‖v - 1‖ ≤ 1 / 4) (hY : ‖Y.1 0 1‖ ≤ δ * Real.exp (R / 2))
    (h₂ : ‖scaledTrace₂ R X - 1‖ ≤ 1 / 4)
    (h₃ : ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X - 1‖ ≤ 1 / 4)
    (h₂' : ‖scaledTrace₂ R Y - 1‖ ≤ 1 / 4)
    (h₃' : ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) Y - 1‖ ≤ 1 / 4) :
    ‖footCoord R v X - footCoord R v Y‖ ≤ 20 / Real.exp (R / 2) * ‖X.1 0 1 - Y.1 0 1‖ +
      12000 * δ * (‖scaledTrace₂ R X - scaledTrace₂ R Y‖ +
        ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X -
          scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) Y‖) := by
  obtain ⟨qlo, -⟩ := norm_offDiag_bounds hR hv h₂ h₃
  obtain ⟨qlo', -⟩ := norm_offDiag_bounds hR hv h₂' h₃'
  have hq := norm_offDiag_sub_le hR hv h₂ h₃ h₂' h₃'
  unfold footCoord
  set q := offDiag ((Real.exp R : ℝ) * v) ((Real.exp R : ℝ) * scaledTrace₂ R X)
    ((Real.exp R : ℝ) * scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X)
  set q' := offDiag ((Real.exp R : ℝ) * v) ((Real.exp R : ℝ) * scaledTrace₂ R Y)
    ((Real.exp R : ℝ) * scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) Y)
  set D := ‖scaledTrace₂ R X - scaledTrace₂ R Y‖ +
    ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X -
      scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) Y‖
  have hNp := Real.exp_pos (R / 2)
  set N := Real.exp (R / 2)
  have hqp : 0 < ‖q‖ := by linarith
  have hqp' : 0 < ‖q'‖ := by linarith
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hY) hNp
  have e : X.1 0 1 / q - Y.1 0 1 / q' = (X.1 0 1 - Y.1 0 1) / q + Y.1 0 1 * (q' - q) / (q * q') := by
    have := norm_pos_iff.1 hqp
    have := norm_pos_iff.1 hqp'
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, div_le_iff₀ hqp]
    calc ‖X.1 0 1 - Y.1 0 1‖ = 20 / N * ‖X.1 0 1 - Y.1 0 1‖ * (N / 20) := by field_simp
      _ ≤ _ := by gcongr
  · rw [norm_div, norm_mul, norm_mul, div_le_iff₀ (mul_pos hqp hqp'), norm_sub_rev]
    calc ‖Y.1 0 1‖ * ‖q - q'‖ ≤ δ * N * (30 * N * D) := by gcongr
      _ = 12000 * δ * D * (N / 20 * (N / 20)) := by ring
      _ ≤ _ := by gcongr

/-- Scaled traces near one and a bounded, nondegenerate foot coordinate force every entry to have
size `e^(R / 2)`, the lower right one exactly so. -/
theorem norm_entry_le {R : ℝ} {v : ℂ} {X : SL(2, ℂ)} (hR : 10 ≤ R) (hv : ‖v - 1‖ ≤ 1 / 4)
    (h₂ : ‖scaledTrace₂ R X - 1‖ ≤ 1 / 4)
    (h₃ : ‖scaledTrace₃ R (eigen ((Real.exp R : ℝ) * v)) X - 1‖ ≤ 1 / 4)
    (hlo : 1 / 10 ≤ ‖footCoord R v X‖) (hhi : ‖footCoord R v X‖ ≤ 10) :
    (∀ i j, ‖X.1 i j‖ ≤ 4000 * Real.exp (R / 2)) ∧ Real.exp (R / 2) / 4 ≤ ‖X.1 1 1‖ := by
  obtain ⟨qlo, qhi⟩ := norm_offDiag_bounds hR hv h₂ h₃
  obtain ⟨llo, lhi, -, dlo⟩ := norm_eigen_bounds hR (hv.trans (by norm_num))
  have h11 : 11 ≤ Real.exp R := le_trans (by linarith) (Real.add_one_le_exp R)
  have hN : Real.exp (R / 2) ^ 2 = Real.exp R := by rw [← Real.exp_nat_mul]; ring_nf
  have hN3 : Real.exp (-(3 * R / 2)) = (Real.exp (R / 2) ^ 3)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
  have hN1 : Real.exp (-(R / 2)) = (Real.exp (R / 2))⁻¹ := by rw [← Real.exp_neg]
  have hNp := Real.exp_pos (R / 2)
  set N := Real.exp (R / 2)
  set l := eigen ((Real.exp R : ℝ) * v)
  have hl : l ≠ 0 := norm_pos_iff.1 (by linarith)
  have hNc : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hNp.ne'
  set t₂ := scaledTrace₂ R X with ht₂
  set t₃ := scaledTrace₃ R l X with ht₃
  rw [scaledTrace₂, hN3, hN1] at ht₂
  rw [scaledTrace₃, hN3, hN1] at ht₃
  push_cast at ht₂ ht₃
  have hb : ∀ {z : ℂ}, ‖z - 1‖ ≤ 1 / 4 → ‖z‖ ≤ 5 / 4 ∧ 3 / 4 ≤ ‖z‖ := fun {z} h => by
    have p := norm_le_norm_add_norm_sub' z (1 : ℂ)
    have p' := norm_sub_norm_le (1 : ℂ) (1 - z)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at p'
    rw [norm_one] at p
    exact ⟨by linarith, by linarith⟩
  have e00 : (l - l⁻¹) * X.1 0 0 = (t₃ + l⁻¹ * t₂) * (N : ℂ) ^ 3 := by
    rw [ht₂, ht₃]; field_simp; ring
  have e11 : X.1 1 1 = -(t₂ * N) - X.1 0 0 / (N : ℂ) ^ 2 := by
    rw [ht₂]; field_simp; ring
  have hlinv : ‖l⁻¹‖ ≤ 1 / 5 := by
    rw [norm_inv]
    refine (inv_le_comm₀ (by linarith) (by norm_num)).2 ?_
    linarith
  have hX00 : ‖X.1 0 0‖ ≤ 3 * N := by
    have h1 : ‖l - l⁻¹‖ * ‖X.1 0 0‖ ≤ 3 / 2 * N ^ 3 := by
      rw [← norm_mul, e00, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hNp.le]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [(hb h₂).1, (hb h₃).1, norm_nonneg t₂, norm_nonneg l⁻¹]
    refine le_of_mul_le_mul_left ?_ (show 0 < Real.exp R / 2 by linarith)
    calc Real.exp R / 2 * ‖X.1 0 0‖ ≤ ‖l - l⁻¹‖ * ‖X.1 0 0‖ := by gcongr
      _ ≤ 3 / 2 * N ^ 3 := h1
      _ = Real.exp R / 2 * (3 * N) := by rw [← hN]; ring
  have hsmall : ‖X.1 0 0 / (N : ℂ) ^ 2‖ ≤ N / 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hNp.le,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hX11 : ‖X.1 1 1‖ ≤ 2 * N ∧ N / 4 ≤ ‖X.1 1 1‖ := by
    have hn : ‖t₂ * (N : ℂ)‖ = ‖t₂‖ * N := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hNp.le]
    rw [e11]
    constructor
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, hn]
      nlinarith [(hb h₂).1]
    · refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_neg, hn]
      nlinarith [(hb h₂).2]
  rw [footCoord, norm_div] at hlo hhi
  rw [le_div_iff₀ (by linarith)] at hlo
  rw [div_le_iff₀ (by linarith)] at hhi
  have hX01 : N / 200 ≤ ‖X.1 0 1‖ ∧ ‖X.1 0 1‖ ≤ 60 * N := ⟨by linarith, by linarith⟩
  have hX10 : ‖X.1 1 0‖ ≤ 4000 * N := by
    have hdet : X.1 0 1 * X.1 1 0 = X.1 0 0 * X.1 1 1 - 1 := by
      have := X.2; rw [det_fin_two] at this; linear_combination -this
    refine le_of_mul_le_mul_left ?_ (show 0 < N / 200 by linarith)
    calc N / 200 * ‖X.1 1 0‖ ≤ ‖X.1 0 1‖ * ‖X.1 1 0‖ := by gcongr; exact hX01.1
      _ = ‖X.1 0 0 * X.1 1 1 - 1‖ := by rw [← norm_mul, hdet]
      _ ≤ 3 * N * (2 * N) + 1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_one]
          gcongr
          exact hX11.1
      _ ≤ N / 200 * (4000 * N) := by nlinarith
  refine ⟨fun i j => ?_, hX11.2⟩
  fin_cases i <;> fin_cases j <;> simp <;> linarith [hX11.1, hX01.2]

end Hyperbolic.GoodPants
