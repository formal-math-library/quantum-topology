/-
The integrand of the one-variable state integral on the translates by the lattice of its poles.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantDeformed
import Canon.Lemmas.StatementNotions.HolomorphicBlocks.Contour

/-!
# The integrand on a lattice

The poles of the integrand `Φ_a(x)² exp (-πix² + 2π(la + m/a)x)` are the points of a quarter of a
lattice.  On the translates of a point by this quarter the integrand is a product of a summand of
the deformed series of the figure-eight knot at `q = exp (2πia²)` and one at `exp (-2πi/a²)`.

## Main results

* `HolomorphicBlocks.integrand_lattice`: the integrand on the translates of a point.
-/

noncomputable section

open Complex FigureEightDescendant

open scoped Real

namespace HolomorphicBlocks

/-- The theta function `(z; t)_∞ (t / z; t)_∞`. -/
def theta (t z : ℂ) : ℂ := qProd t z * qProd t (t / z)

/-- Translating the two factors of the theta function in opposite directions. -/
theorem qProd_mul_qProd {t z : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hz : z ≠ 0) (n : ℕ) :
    qProd t (z / t ^ n) * qProd t (t ^ (n + 1) / z) * t ^ (n * (n + 1) / 2) =
      (-z) ^ n * theta t z := by
  induction n with
  | zero => simp [theta]
  | succ n ih =>
    have h1 := qProd_eq_mul ht (z / t ^ (n + 1))
    have h2 := qProd_eq_mul ht (t ^ (n + 1) / z)
    have e1 : z / t ^ (n + 1) * t = z / t ^ n := by field_simp; ring
    have e2 : t ^ (n + 1) / z * t = t ^ (n + 1 + 1) / z := by ring
    have e3 : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
        Nat.add_mul_div_left _ _ two_pos]
    have e4 : (1 - z / t ^ (n + 1)) * t ^ (n + 1) = -z * (1 - t ^ (n + 1) / z) := by
      field_simp
      ring
    rw [e1] at h1
    rw [h2, e2] at ih
    rw [h1, e3, pow_succ (-z), pow_add]
    linear_combination -z * ih + qProd t (z / t ^ n) * qProd t (t ^ (n + 1 + 1) / z) *
      t ^ (n * (n + 1) / 2) * e4

/-- The tails of the deformed series as values of the infinite product. -/
theorem deformedTail_eq (q : ℂ) (n : ℕ) (ε : ℂ) :
    deformedTail q n ε = qProd q (q ^ (n + 1) * exp (2 * ε)) :=
  tprod_congr fun j => by ring

variable {a : ℂ}

/-- The numerator on the translates. -/
theorem numer_lattice (ha : a ≠ 0) (t : ℂ) (i j : ℕ) :
    numer a (I / 2 * (a + a⁻¹) + t + i * (a * I) + j * (a⁻¹ * I)) =
      deformedTail (exp (2 * π * I * a ^ 2)) i (π * a * t) := by
  rw [deformedTail_eq, numer, ← exp_nat_mul, ← exp_add]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨j + 1, ?_⟩
  push_cast
  field_simp
  ring

/-- The denominator on the translates. -/
theorem denom_lattice (ha : a ≠ 0) (t : ℂ) (i j : ℕ) :
    denom a (I / 2 * (a + a⁻¹) + t + i * (a * I) + j * (a⁻¹ * I)) =
      qProd (exp (-2 * π * I * a⁻¹ ^ 2))
        (exp (2 * π * a⁻¹ * t) / exp (-2 * π * I * a⁻¹ ^ 2) ^ j) := by
  rw [denom, ← exp_nat_mul, ← exp_sub]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨i, ?_⟩
  push_cast
  field_simp
  ring

/-- The exponential factor on the translates. -/
theorem exp_lattice (ha : a ≠ 0) (l m : ℤ) (t : ℂ) {i j k k' : ℕ} (hk : 2 * k = i * (i + 1))
    (hk' : 2 * k' = j * (j + 1)) {x : ℂ}
    (hx : x = I / 2 * (a + a⁻¹) + t + i * (a * I) + j * (a⁻¹ * I)) :
    exp (-π * I * x ^ 2 + 2 * π * (l * a + m * a⁻¹) * x) =
      exp (π * I * (a + a⁻¹) ^ 2 / 4 + π * I * (l * a + m * a⁻¹) * (a + a⁻¹)) *
        exp (-π * I * t ^ 2 + π * (a + a⁻¹) * t) *
          ((-1) ^ i * exp (2 * π * I * a ^ 2) ^ ((k : ℤ) + l * i) *
            exp (π * a * t * (2 * l + 2 * i))) *
          ((-1) ^ j * exp (-2 * π * I * a⁻¹ ^ 2) ^ (-(k' : ℤ) + -m * j) *
            exp (π * a⁻¹ * t * (2 * m + 2 * j))) := by
  have hk1 : 2 * (k : ℂ) = i * (i + 1) := by exact_mod_cast hk
  have hk2 : 2 * (k' : ℂ) = j * (j + 1) := by exact_mod_cast hk'
  simp only [← exp_pi_mul_I, ← exp_nat_mul, ← exp_int_mul, ← exp_add]
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨i * j + m * i + l * j, ?_⟩
  subst hx
  push_cast
  linear_combination -(π * I * a ^ 2) * hk1 - π * I * a⁻¹ ^ 2 * hk2 +
    π * I * (i + j + 2 * i * j + 2 * (i * m + j * l)) * mul_inv_cancel₀ ha -
    (π * I * (a ^ 2 * (1 / 4 + i + i ^ 2) + a⁻¹ ^ 2 * (1 / 4 + j + j ^ 2)) +
      π * I * a * a⁻¹ * (1 / 2 + i + j + 2 * i * j) + π * a * t * (1 + 2 * i) +
        π * a⁻¹ * t * (1 + 2 * j)) * I_sq

/-- The factor which the translates have in common. -/
def weight (a : ℂ) (l m : ℤ) (t : ℂ) : ℂ :=
  exp (π * I * (a + a⁻¹) ^ 2 / 4 + π * I * (l * a + m * a⁻¹) * (a + a⁻¹)) *
    (deformedTail (exp (2 * π * I * a ^ 2)) 0 0 *
      deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 0) ^ 2 *
    exp (-π * I * t ^ 2 + π * (a + a⁻¹) * t) /
      theta (exp (-2 * π * I * a⁻¹ ^ 2)) (exp (2 * π * a⁻¹ * t)) ^ 2

/-- **The integrand on the translates** of a point by the lattice of the poles. -/
theorem integrand_lattice (ha : 0 < a.re) (him : 0 < a.im) (l m : ℤ) {t : ℂ}
    (ht : theta (exp (-2 * π * I * a⁻¹ ^ 2)) (exp (2 * π * a⁻¹ * t)) ≠ 0) (i j : ℕ) :
    integrand a (l * a + m * a⁻¹) (I / 2 * (a + a⁻¹) + t + i * (a * I) + j * (a⁻¹ * I)) =
      weight a l m t * (deformedTerm (exp (2 * π * I * a ^ 2)) l i (π * a * t) *
        deformedTerm (exp (-2 * π * I * a⁻¹ ^ 2)) (-m) j (-(π * a⁻¹ * t))) := by
  have h0 : a ≠ 0 := fun h => by simp [h] at ha
  obtain ⟨hq, hq'⟩ := norm_nome_lt ha him
  have hk (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  rw [integrand, numer_lattice h0, denom_lattice h0, exp_lattice h0 l m t (hk i) (hk j) rfl, weight]
  have hD := deformedTail_zero_ne_zero hq 0
  have hD' := deformedTail_zero_ne_zero hq' 0
  set q := exp (2 * π * I * a ^ 2)
  set q' := exp (-2 * π * I * a⁻¹ ^ 2) with hq'def
  set T := exp (2 * π * a⁻¹ * t) with hT
  have hq0 : q' ≠ 0 := exp_ne_zero _
  have hT0 : T ≠ 0 := exp_ne_zero _
  have hB := qProd_mul_qProd hq0 hq' hT0 j
  have hV : deformedTail q' j (-(π * a⁻¹ * t)) = qProd q' (q' ^ (j + 1) / T) := by
    rw [deformedTail_eq, div_eq_mul_inv, hT, ← exp_neg]
    ring_nf
  have hB0 : qProd q' (T / q' ^ j) ≠ 0 := fun h => by
    rw [h, zero_mul, zero_mul] at hB
    exact (mul_ne_zero (pow_ne_zero j (neg_ne_zero.2 hT0)) ht) hB.symm
  have e1 : exp (π * a⁻¹ * t * (2 * m + 2 * j)) =
      exp (-(π * a⁻¹ * t) * (2 * (-m : ℤ) + 2 * j)) * T ^ (2 * j) := by
    rw [hT, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  have e2 : q' ^ (((j * (j + 1) / 2 : ℕ) : ℤ) + -m * j) =
      q' ^ (-((j * (j + 1) / 2 : ℕ) : ℤ) + -m * j) * (q' ^ (j * (j + 1) / 2)) ^ 2 := by
    rw [← pow_mul, ← zpow_natCast q' (j * (j + 1) / 2 * 2), ← zpow_add₀ hq0]
    congr 1
    push_cast
    ring
  rw [deformedTerm, deformedTerm, hV, e1, e2]
  obtain ⟨u, hu⟩ : ∃ u, deformedTail q i (π * a * t) = u * deformedTail q 0 0 :=
    ⟨_, (div_mul_cancel₀ _ hD).symm⟩
  obtain ⟨w, hw⟩ : ∃ w, qProd q' (q' ^ (j + 1) / T) = w * deformedTail q' 0 0 :=
    ⟨_, (div_mul_cancel₀ _ hD').symm⟩
  have key : T ^ (2 * j) / qProd q' (T / q' ^ j) ^ 2 =
      (w * deformedTail q' 0 0 * q' ^ (j * (j + 1) / 2)) ^ 2 / theta q' T ^ 2 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hB0) (pow_ne_zero 2 ht), ← hw, ← mul_pow,
      mul_comm _ (qProd q' (T / q' ^ j)), ← mul_assoc, hB, mul_pow, ← pow_mul, mul_comm j 2,
      pow_mul (-T), neg_sq, ← pow_mul]
  rw [hu, hw, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD', div_pow]
  linear_combination (exp (π * I * (a + a⁻¹) ^ 2 / 4 + π * I * (l * a + m * a⁻¹) * (a + a⁻¹)) *
    exp (-π * I * t ^ 2 + π * (a + a⁻¹) * t) * (u * deformedTail q 0 0) ^ 2 *
    ((-1) ^ i * q ^ (((i * (i + 1) / 2 : ℕ) : ℤ) + l * i) * exp (π * a * t * (2 * l + 2 * i))) *
    ((-1) ^ j * q' ^ (-((j * (j + 1) / 2 : ℕ) : ℤ) + -m * j) *
      exp (-(π * a⁻¹ * t) * (2 * (-m : ℤ) + 2 * j)))) * key

end HolomorphicBlocks

end
