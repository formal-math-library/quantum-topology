/-
The linearised equations at a large multiple of a pair of sections without zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Laplacian
import Canon.Lemmas.SeibergWitten.SpinorFlow.Core
import Canon.Lemmas.SeibergWitten.VortexLine.LinearEstimate

/-!
# Pairs of sections without zeros on the plane

At a large multiple `t` of a pair `(α, β)` of holomorphic sections without common zeros the
linearised equations on the plane have no kernel, and they bound `t` times a field together with
its derivatives. Two sums of squares are, up to the equations, the imaginary parts of derivatives of
functions with compact support, so their integrals are bounded.

## Main results

* `SeibergWitten.PlaneVortex.IsHolomorphicPair.exists_le_pair`: the estimate.
-/

open Complex MeasureTheory StableMappingClass.Moduli SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

section Point

variable {A s t p : ℝ} {a b x₀ x₁ y₀ y₁ w δ l X X' Y Y' P₀ P₁ P₂ P₃ : ℂ}

/-- The equations at one point for the values `x₀`, `x₁`, `y₀`, `y₁` and the derivatives `X`, `X'`,
`Y`, `Y'` of a field. -/
private structure IsPoint (s t : ℝ) (a b x₀ x₁ y₀ y₁ X X' Y Y' P₀ P₁ P₂ P₃ : ℂ) : Prop where
  e0 : Y = I * s * t * (conj a * y₁ + b * conj x₁) - P₀
  e1 : Y' = -(I * s * t * (a * y₀ - b * conj x₀)) - P₁
  e2 : X = P₂ - I * s * t * (conj a * x₁ - b * conj y₁)
  e3 : X' = P₃ + I * s * t * (a * x₀ + b * conj y₀)

private theorem norm_sq_eq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * conj z := (mul_conj' z).symm

/-- The first sum of squares. -/
private theorem IsPoint.first (h : IsPoint s t a b x₀ x₁ y₀ y₁ X X' Y Y' P₀ P₁ P₂ P₃) :
    I * ((conj a * conj Y - conj b * X) * y₁ + (conj a * conj y₀ - conj b * x₀) * Y') =
      ((s * t * ((‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖y₁‖ ^ 2 +
        ‖conj a * conj y₀ - conj b * x₀‖ ^ 2) : ℝ) : ℂ) -
        I * ((conj a * conj P₀ + conj b * P₂) * y₁ +
          (conj a * conj y₀ - conj b * x₀) * P₁) := by
  rw [h.e0, h.e1, h.e2]
  push_cast
  simp only [norm_sq_eq, map_sub, map_add, map_mul, conj_I, conj_ofReal, conj_conj]
  linear_combination (-(s * t * (a * conj a + b * conj b) * y₁ * conj y₁) -
    s * t * (conj a * conj y₀ - conj b * x₀) * (a * y₀ - b * conj x₀) : ℂ) * I_mul_I

/-- The second sum of squares. -/
private theorem IsPoint.second (h : IsPoint s t a b x₀ x₁ y₀ y₁ X X' Y Y' P₀ P₁ P₂ P₃)
    (hl : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * l = a * x₀ + b * conj y₀) :
    I * (δ * conj x₁ + l * conj X') =
      ((s * t * ((‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖l‖ ^ 2 + ‖x₁‖ ^ 2) : ℝ) : ℂ) +
        I * ((δ + I * s * t * x₁) * conj x₁ + l * conj P₃) := by
  rw [h.e3, ← hl]
  generalize ‖a‖ ^ 2 + ‖b‖ ^ 2 = n
  push_cast
  simp only [norm_sq_eq, map_add, map_mul, conj_I, conj_ofReal]
  linear_combination (-(s * t * (n * l * conj l + x₁ * conj x₁)) : ℂ) * I_mul_I

/-- The derivative in the second sum of squares. -/
private theorem IsPoint.third (h : IsPoint s t a b x₀ x₁ y₀ y₁ X X' Y Y' P₀ P₁ P₂ P₃)
    (hδ : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) ^ 2 * δ = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) *
      (a * X + b * conj Y) - (conj a * conj y₀ - conj b * x₀) * w) :
    ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) ^ 2 * (δ + I * s * t * x₁) = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) *
      (a * P₂ - b * conj P₀) - (conj a * conj y₀ - conj b * x₀) * w := by
  rw [mul_add, hδ, h.e0, h.e2]
  push_cast
  simp only [norm_sq_eq, map_sub, map_add, map_mul, conj_I, conj_ofReal, conj_conj]
  ring

/-- Division by a number which is bounded below. -/
private theorem norm_le_of_mul {n c₁ c₂ : ℝ} {z : ℂ} (hn0 : 0 < n) (hn : 1 ≤ A * n)
    (hc₂ : 0 ≤ c₂) (h : ‖(n : ℂ) * z‖ ≤ n * c₁ + c₂) : ‖z‖ ≤ c₁ + A * c₂ := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hn0.le] at h
  refine le_of_mul_le_mul_left (h.trans ?_) hn0
  nlinarith [mul_le_mul_of_nonneg_right hn hc₂]

private theorem add_le_of_eq_sub {n v u E R r : ℝ} (hA : 1 ≤ A) (ht : 0 ≤ t) (hs : 1 ≤ A * s)
    (hn : 1 ≤ A * n) (hE : E = s * t * (n * v ^ 2 + u ^ 2) - R) (hR : R ≤ r) :
    (t * u) ^ 2 + (t * v) ^ 2 ≤ A ^ 2 * t * E + A ^ 2 * t * r := by
  have h1 : v ^ 2 + u ^ 2 ≤ A * n * v ^ 2 + A * u ^ 2 :=
    add_le_add (le_mul_of_one_le_left (sq_nonneg v) hn) (le_mul_of_one_le_left (sq_nonneg u) hA)
  have h2 : A * n * v ^ 2 + A * u ^ 2 ≤ A * s * (A * n * v ^ 2 + A * u ^ 2) :=
    le_mul_of_one_le_left (le_trans (by positivity) h1) hs
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_left hR (show 0 ≤ A ^ 2 * t by positivity)
  rw [hE]
  linarith

/-- Two coupled quadratic inequalities. -/
private theorem sq_add_sq_le {B U V L Q p D D' : ℝ}
    (h1 : U ^ 2 + V ^ 2 ≤ D + B * p * (U + V))
    (h2 : L ^ 2 + Q ^ 2 ≤ D' + B * (p + U) * (L + Q)) :
    U ^ 2 + V ^ 2 + L ^ 2 + Q ^ 2 ≤
      2 * D' + 2 * (1 + 4 * B ^ 2) * D + (4 * B ^ 2 + 2 * B ^ 2 * (1 + 4 * B ^ 2)) * p ^ 2 := by
  have h3 : U ^ 2 + V ^ 2 ≤ 2 * D + 2 * B ^ 2 * p ^ 2 := by
    nlinarith [sq_nonneg (U - B * p), sq_nonneg (V - B * p)]
  have h4 : L ^ 2 + Q ^ 2 ≤ 2 * D' + 4 * B ^ 2 * (p ^ 2 + U ^ 2) := by
    nlinarith [sq_nonneg (L - B * (p + U)), sq_nonneg (Q - B * (p + U)), sq_nonneg (B * (p - U))]
  have h5 : 4 * B ^ 2 * U ^ 2 ≤ 4 * B ^ 2 * (2 * D + 2 * B ^ 2 * p ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg V]) (by positivity)
  linarith

/-- The inequalities of one point together. -/
private theorem sum_sq_le {u v l x r r' E E' : ℝ} (hA : 1 ≤ A) (ht : 1 ≤ t) (hp : 0 ≤ p)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l) (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h6 : r ≤ A ^ 2 * (l + u)) (h7 : r' ≤ A ^ 2 * (l + u))
    (h8 : (t * u) ^ 2 + (t * v) ^ 2 ≤ E + A ^ 2 * t * (2 * A * p * v + u * p))
    (h9 : (t * x) ^ 2 + (t * l) ^ 2 ≤ E' + A ^ 2 * t * (2 * A ^ 3 * (p + u) * x + l * p)) :
    t ^ 2 * (r ^ 2 + x ^ 2 + r' ^ 2 + v ^ 2) ≤ (1 + 4 * A ^ 4) * (2 * E' +
      2 * (1 + 4 * (2 * A ^ 5) ^ 2) * E +
        (4 * (2 * A ^ 5) ^ 2 + 2 * (2 * A ^ 5) ^ 2 * (1 + 4 * (2 * A ^ 5) ^ 2)) * p ^ 2) := by
  have h10 : A ^ 2 ≤ 2 * A ^ 5 := by
    have := pow_le_pow_right₀ hA (show 2 ≤ 5 by norm_num)
    have : 0 < A ^ 5 := by positivity
    linarith
  have h11 : 2 * A ^ 3 ≤ 2 * A ^ 5 := by
    have := pow_le_pow_right₀ hA (show 3 ≤ 5 by norm_num)
    linarith
  have h12 : A ^ 2 * t * (2 * A * p * v + u * p) ≤ 2 * A ^ 5 * p * (t * u + t * v) := by
    have h13 := mul_le_mul_of_nonneg_right h10 (show 0 ≤ p * (t * u) by positivity)
    have h14 := mul_le_mul_of_nonneg_right h11 (show 0 ≤ p * (t * v) by positivity)
    linarith
  have h13 : A ^ 2 * t * (2 * A ^ 3 * (p + u) * x + l * p) ≤
      2 * A ^ 5 * (p + t * u) * (t * l + t * x) := by
    have h14 := mul_le_mul_of_nonneg_right h10 (show 0 ≤ p * (t * l) by positivity)
    have h15 := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2 * A ^ 5 * (u * (t * x)) by positivity)
    have h16 : 0 ≤ 2 * A ^ 5 * (t * u * (t * l)) := by positivity
    linarith
  have h14 := sq_add_sq_le (h8.trans (add_le_add_right h12 _))
    ((add_comm _ _).trans_le (h9.trans (add_le_add_right h13 _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h14 (by positivity))
  have h15 {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ A ^ 2 * (l + u)) :
      t ^ 2 * r ^ 2 ≤ 2 * A ^ 4 * ((t * l) ^ 2 + (t * u) ^ 2) := by
    have h16 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) (sq_nonneg t)
    have h17 := mul_le_mul_of_nonneg_left (add_sq_le (a := l) (b := u))
      (show 0 ≤ A ^ 4 * t ^ 2 by positivity)
    linarith
  have h16 := h15 hr h6
  have h17 := h15 hr' h7
  have h18 : 0 ≤ 4 * A ^ 4 * ((t * v) ^ 2 + (t * x) ^ 2) + ((t * u) ^ 2 + (t * l) ^ 2) := by
    positivity
  linarith

/-- The equations bound the values, up to the two sums of squares. -/
private theorem IsPoint.sq_le (h : IsPoint s t a b x₀ x₁ y₀ y₁ X X' Y Y' P₀ P₁ P₂ P₃) (hA : 1 ≤ A)
    (ht : 1 ≤ t) (hs : 1 ≤ A * s) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hn : 1 ≤ A * (‖a‖ ^ 2 + ‖b‖ ^ 2))
    (hw : ‖w‖ ≤ A) (hl : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * l = a * x₀ + b * conj y₀)
    (hδ : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) ^ 2 * δ = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) *
      (a * X + b * conj Y) - (conj a * conj y₀ - conj b * x₀) * w) (h0 : ‖P₀‖ ≤ p) (h1 : ‖P₁‖ ≤ p)
    (h2 : ‖P₂‖ ≤ p) (h3 : ‖P₃‖ ≤ p) :
    t ^ 2 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖y₀‖ ^ 2 + ‖y₁‖ ^ 2) ≤ (1 + 4 * A ^ 4) *
      (2 * (A ^ 2 * t * (I * (δ * conj x₁ + l * conj X')).re) + 2 * (1 + 4 * (2 * A ^ 5) ^ 2) *
        (A ^ 2 * t * (I * ((conj a * conj Y - conj b * X) * y₁ +
          (conj a * conj y₀ - conj b * x₀) * Y')).re) +
            (4 * (2 * A ^ 5) ^ 2 + 2 * (2 * A ^ 5) ^ 2 * (1 + 4 * (2 * A ^ 5) ^ 2)) * p ^ 2) := by
  have hp : 0 ≤ p := (norm_nonneg _).trans h0
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have e1 := congrArg re h.first
  have e2 := congrArg re (h.second (δ := δ) hl)
  have e3 := h.third hδ
  have e4 : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * (x₀ - conj a * l) =
      -(b * (conj a * conj y₀ - conj b * x₀)) := by
    rw [mul_sub, mul_left_comm _ (conj a), hl]
    push_cast
    rw [norm_sq_eq, norm_sq_eq]
    ring
  have e5 : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * (conj y₀ - conj b * l) =
      a * (conj a * conj y₀ - conj b * x₀) := by
    rw [mul_sub, mul_left_comm _ (conj b), hl]
    push_cast
    rw [norm_sq_eq, norm_sq_eq]
    ring
  set u := conj a * conj y₀ - conj b * x₀
  set n := ‖a‖ ^ 2 + ‖b‖ ^ 2
  have hn0 : 0 < n := pos_of_mul_pos_right (zero_lt_one.trans_le hn) hA0.le
  have hre (z : ℂ) : |(I * z).re| ≤ ‖z‖ := (abs_re_le_norm _).trans_eq (by simp)
  have hadd {c d P Q : ℂ} (hc : ‖c‖ ≤ A) (hd : ‖d‖ ≤ A) (hP : ‖P‖ ≤ p) (hQ : ‖Q‖ ≤ p) :
      ‖c * P + d * Q‖ ≤ 2 * A * p := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    linarith [mul_le_mul hc hP (norm_nonneg _) hA0.le, mul_le_mul hd hQ (norm_nonneg _) hA0.le]
  have h4 : ‖δ + I * s * t * x₁‖ ≤ 2 * A ^ 3 * (p + ‖u‖) := by
    have h5 := norm_le_of_mul (z := n * (δ + I * s * t * x₁)) (c₁ := 2 * A * p) (c₂ := A * ‖u‖)
      hn0 hn (by positivity) (by
        rw [← mul_assoc, ← sq, e3]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_real, Real.norm_of_nonneg hn0.le, sub_eq_add_neg, ← neg_mul]
          exact mul_le_mul_of_nonneg_left (hadd ha (by rwa [norm_neg]) h2 (by rwa [norm_conj]))
            hn0.le
        · rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hw (norm_nonneg u))
    have h6 := norm_le_of_mul (c₁ := 0) (c₂ := 2 * A * p + A * (A * ‖u‖)) hn0 hn (by positivity)
      (h5.trans_eq (by rw [mul_zero, zero_add]))
    refine h6.trans ?_
    have h7 : A ^ 2 * p ≤ A ^ 3 * p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by norm_num)) hp
    have h8 : 0 ≤ A ^ 3 * ‖u‖ := by positivity
    linarith
  have h5 {v c z : ℂ} (hv : ‖v‖ ≤ A) (hc : ‖c‖ ≤ A) (h : ‖(n : ℂ) * (z - v * l)‖ = ‖c * u‖) :
      ‖z‖ ≤ A ^ 2 * (‖l‖ + ‖u‖) := by
    have h6 := norm_le_of_mul (z := z - v * l) (c₁ := 0) (c₂ := A * ‖u‖) hn0 hn (by positivity) (by
      rw [h, norm_mul, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg u))
    have h7 := norm_le_norm_sub_add z (v * l)
    rw [norm_mul] at h7
    have h8 := mul_le_mul_of_nonneg_right hv (norm_nonneg l)
    have h9 := mul_le_mul_of_nonneg_right (le_self_pow₀ hA two_ne_zero) (norm_nonneg l)
    linarith
  have h6 : ‖x₀‖ ≤ A ^ 2 * (‖l‖ + ‖u‖) :=
    h5 (v := conj a) (by rwa [norm_conj]) hb (by rw [e4, norm_neg])
  have h7 : ‖y₀‖ ≤ A ^ 2 * (‖l‖ + ‖u‖) := by
    rw [← norm_conj]
    exact h5 (v := conj b) (by rwa [norm_conj]) ha (by rw [e5])
  rw [sub_re, ofReal_re] at e1
  rw [add_re, ofReal_re] at e2
  have h8 := add_le_of_eq_sub (r := 2 * A * p * ‖y₁‖ + ‖u‖ * p) hA (zero_le_one.trans ht) hs hn
    e1 (by
      refine (le_abs_self _).trans ((hre _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hadd (by rwa [norm_conj]) (by rwa [norm_conj])
          (by rwa [norm_conj]) h2) (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg u))
  have h9 := add_le_of_eq_sub (r := 2 * A ^ 3 * (p + ‖u‖) * ‖x₁‖ + ‖l‖ * p) hA
    (zero_le_one.trans ht) hs hn (e2.trans (sub_neg_eq_add _ _).symm) (by
      refine (neg_le_abs _).trans ((hre _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
      · rw [norm_mul, norm_conj]
        exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      · rw [norm_mul, norm_conj]
        exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  exact sum_sq_le hA ht hp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) h6 h7 h8 h9

/-- The equations bound the derivatives which occur in them. -/
private theorem IsPoint.deriv_le (h : IsPoint s t a b x₀ x₁ y₀ y₁ X X' Y Y' P₀ P₁ P₂ P₃)
    (hA : 1 ≤ A) (ht : 1 ≤ t) (hs : 0 ≤ s) (hs' : s ≤ A) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A)
    (h0 : ‖P₀‖ ≤ p) (h1 : ‖P₁‖ ≤ p) (h2 : ‖P₂‖ ≤ p) (h3 : ‖P₃‖ ≤ p) :
    ‖X‖ ^ 2 + ‖Y‖ ^ 2 + 2 * ‖X'‖ ^ 2 + 2 * ‖Y'‖ ^ 2 + 4 * A * (‖x₁‖ ^ 2 + ‖y₁‖ ^ 2) ≤
      16 * A ^ 4 * (t ^ 2 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖y₀‖ ^ 2 + ‖y₁‖ ^ 2)) + 12 * p ^ 2 := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hp : 0 ≤ p := (norm_nonneg _).trans h0
  have key {c d u v P Z : ℂ} (hc : ‖c‖ ≤ A) (hd : ‖d‖ ≤ A) (hP : ‖P‖ ≤ p)
      (hZ : Z = P - I * s * t * (c * u + d * v)) :
      ‖Z‖ ^ 2 ≤ 4 * A ^ 4 * (t ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) + 2 * p ^ 2 := by
    have h4 : ‖Z‖ ≤ p + A ^ 2 * (t * (‖u‖ + ‖v‖)) := by
      rw [hZ]
      refine (norm_sub_le _ _).trans (add_le_add hP ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real,
        Real.norm_of_nonneg hs, Real.norm_of_nonneg (zero_le_one.trans ht)]
      have h5 : ‖c * u + d * v‖ ≤ A * (‖u‖ + ‖v‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
      calc s * t * ‖c * u + d * v‖ ≤ A * t * (A * (‖u‖ + ‖v‖)) := by gcongr
        _ = _ := by ring
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h6 := add_sq_le (a := p) (b := A ^ 2 * (t * (‖u‖ + ‖v‖)))
    have h7 := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖u‖) (b := ‖v‖))
      (show 0 ≤ 2 * A ^ 4 * t ^ 2 by positivity)
    linarith
  have k0 := key (c := -conj a) (d := -b) (u := y₁) (v := conj x₁) (P := -P₀) (Z := Y)
    (by rwa [norm_neg, norm_conj]) (by rwa [norm_neg]) (by rwa [norm_neg]) (by rw [h.e0]; ring)
  have k1 := key (c := a) (d := -b) (u := y₀) (v := conj x₀) (P := -P₁) (Z := Y')
    ha (by rwa [norm_neg]) (by rwa [norm_neg]) (by rw [h.e1]; ring)
  have k2 := key (c := conj a) (d := -b) (u := x₁) (v := conj y₁) (P := P₂) (Z := X)
    (by rwa [norm_conj]) (by rwa [norm_neg]) h2 (by rw [h.e2]; ring)
  have k3 := key (c := -a) (d := -b) (u := x₀) (v := conj y₀) (P := P₃) (Z := X')
    (by rwa [norm_neg]) (by rwa [norm_neg]) h3 (by rw [h.e3]; ring)
  rw [norm_conj] at k0 k1 k2 k3
  have h4 : A ≤ A ^ 4 * t ^ 2 := (le_self_pow₀ hA four_ne_zero).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2 by positivity)
  have h6 : 0 ≤ A ^ 4 * t ^ 2 * (‖x₁‖ ^ 2 + ‖y₁‖ ^ 2) := by positivity
  linarith

end Point

section Wirtinger

variable {q α β ξ η θ l : ℂ → ℂ} {z : ℂ}

private theorem differentiableAt_conj (hη : DifferentiableAt ℝ η z) :
    DifferentiableAt ℝ (fun w => conj (η w)) z :=
  conjCLE.differentiableAt.comp z hη

private theorem wirtinger_fun_sub (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z) :
    wirtinger (fun w => ξ w - η w) z = wirtinger ξ z - wirtinger η z := by
  simp only [wirtinger, fderiv_fun_sub hξ hη, sub_apply]
  ring

/-- The derivative of the first product. -/
theorem wirtinger_first (hα : DifferentiableAt ℝ α z) (hβ : DifferentiableAt ℝ β z)
    (hα0 : dbar q α z = 0) (hβ0 : dbar q β z = 0) (hξ : DifferentiableAt ℝ ξ z)
    (hη : DifferentiableAt ℝ η z) (hθ : DifferentiableAt ℝ θ z) :
    2 * wirtinger (fun w => (conj (α w) * conj (η w) - conj (β w) * ξ w) * θ w) z =
      (conj (α z) * conj (2 * wirtingerBar η z) - conj (β z) * (2 * wirtinger ξ z)) * θ z +
        (conj (α z) * conj (η z) - conj (β z) * ξ z) * del q θ z := by
  have hα' := differentiableAt_conj hα
  have hβ' := differentiableAt_conj hβ
  have hη' := differentiableAt_conj hη
  have h1 := congrArg conj (sub_eq_zero.1 hα0)
  have h2 := congrArg conj (sub_eq_zero.1 hβ0)
  have h3 := hα'.fun_mul hη'
  have h4 := hβ'.fun_mul hξ
  rw [(wirtinger_mul (h3.fun_sub h4) hθ).1, wirtinger_fun_sub h3 h4, (wirtinger_mul hα' hη').1,
    (wirtinger_mul hβ' hξ).1, (wirtinger_conj hα).1, (wirtinger_conj hβ).1, (wirtinger_conj hη).1,
    del]
  simp only [map_mul, conj_I, Complex.conj_ofNat] at h1 h2 ⊢
  linear_combination conj (η z) * θ z * h1 - ξ z * θ z * h2

/-- The derivative of the quotient in the second product. -/
private theorem del_second (hα : DifferentiableAt ℝ α z) (hβ : DifferentiableAt ℝ β z)
    (hα0 : dbar q α z = 0) (hβ0 : dbar q β z = 0) (hξ : DifferentiableAt ℝ ξ z)
    (hη : DifferentiableAt ℝ η z) (hl : DifferentiableAt ℝ l z)
    (h : ∀ w, (α w * conj (α w) + β w * conj (β w)) * l w = α w * ξ w + β w * conj (η w)) :
    (α z * conj (α z) + β z * conj (β z)) ^ 2 * del q l z =
      (α z * conj (α z) + β z * conj (β z)) *
        (α z * (2 * wirtinger ξ z) + β z * conj (2 * wirtingerBar η z)) -
      (conj (α z) * conj (η z) - conj (β z) * ξ z) * (β z * del q α z - α z * del q β z) := by
  have hη' := differentiableAt_conj hη
  have h3 := hα.fun_mul (differentiableAt_conj hα)
  have h4 := hβ.fun_mul (differentiableAt_conj hβ)
  have h5 := (del_mul (q := q) (h3.fun_add h4) hl).1
  have h6 : (fun w => (α w * conj (α w) + β w * conj (β w)) * l w) =
      fun w => ξ w * α w + conj (η w) * β w := funext fun w => (h w).trans (by ring)
  rw [h6, del_add (hξ.fun_mul hα) (hη'.fun_mul hβ), (del_mul hξ hα).1, (del_mul hη' hβ).1,
    (wirtinger_add h3 h4).1, mul_add, (wirtinger_mul_conj (q := q) hα hα).1,
    (wirtinger_mul_conj (q := q) hβ hβ).1, hα0, hβ0, (wirtinger_conj hη).1] at h5
  simp only [map_mul, map_zero, Complex.conj_ofNat] at h5 ⊢
  linear_combination -(α z * conj (α z) + β z * conj (β z)) * h5 -
    (conj (α z) * del q α z + conj (β z) * del q β z) * h z

end Wirtinger

variable {κ : ℝ} {q α β : ℂ → ℂ}

/-- The integrable functions whose integral is zero. -/
private def nullFunctions : Submodule ℝ (ℂ → ℝ) where
  carrier := {f | Integrable f volume ∧ ∫ z, f z = 0}
  zero_mem' := ⟨integrable_zero _ _ _, by simp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, by simp [integral_add hf.1 hg.1, hf.2, hg.2]⟩
  smul_mem' c f hf := ⟨hf.1.smul c, by simp [integral_const_mul, hf.2]⟩

private theorem wirtinger_mem {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    (fun z => (I * (2 * wirtinger F z)).re) ∈ nullFunctions := by
  have h1 : Integrable fun z => I * (2 * wirtinger F z) :=
    (((contDiff_wirtinger hF).1.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hc).1).const_mul 2).const_mul I
  refine ⟨reCLM.integrable_comp h1, (reCLM.integral_comp_comm h1).trans ?_⟩
  rw [integral_const_mul, integral_const_mul,
    (integral_wirtinger_eq_zero (hF.of_le (by simp)) hc).1]
  simp

private theorem norm_sq_del_mem {η : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) : (fun z => ‖del q η z‖ ^ 2 -
      (‖dbar q η z‖ ^ 2 + 4 * (wirtinger q z).im * ‖η z‖ ^ 2)) ∈ nullFunctions := by
  have hd := contDiff_dbar hq hη
  have h1 : Integrable fun z => ‖del q η z‖ ^ 2 :=
    (hd.2.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (.intro hc.isCompact fun z hz => by simp [dbar_of_notMem_tsupport (q := q) hz])
  have h2 : Integrable fun z => ‖dbar q η z‖ ^ 2 + 4 * (wirtinger q z).im * ‖η z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport ((hd.1.continuous.norm.pow 2).add
      ((continuous_const.mul (continuous_im.comp (contDiff_wirtinger hq).1.continuous)).mul
        (hη.continuous.norm.pow 2)))
      (.intro hc.isCompact fun z hz => by simp [dbar_of_notMem_tsupport (q := q) hz])
  exact ⟨h1.sub h2, by rw [integral_sub h1 h2, integral_norm_sq_del hq hη hc, sub_self]⟩

/-- A number which bounds all the data of a pair. -/
private theorem IsHolomorphicPair.exists_const (h : IsHolomorphicPair q α β) {s : ℝ} (hs : 0 < s) :
    ∃ A : ℝ, 1 ≤ A ∧ s ≤ A ∧ 1 ≤ A * s ∧ ∀ z, ‖α z‖ ≤ A ∧ ‖β z‖ ≤ A ∧
      1 ≤ A * (‖α z‖ ^ 2 + ‖β z‖ ^ 2) ∧ ‖β z * del q α z - α z * del q β z‖ ≤ A ∧
        |(wirtinger q z).im| ≤ A := by
  obtain ⟨m, hm, hm'⟩ := h.exists_le
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have h1 : 0 < m⁻¹ := inv_pos.2 hm
  have h2 : 0 < s⁻¹ := inv_pos.2 hs
  have h3 : 0 ≤ C := (norm_nonneg _).trans (hC 0).1
  refine ⟨1 + C + s + m⁻¹ + s⁻¹, by linarith, by linarith, ?_, fun z => ?_⟩
  · calc 1 = s⁻¹ * s := (inv_mul_cancel₀ hs.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hs.le
  · obtain ⟨-, h4, h5, h6, h7⟩ := hC z
    refine ⟨by linarith, by linarith, ?_, by linarith, by linarith⟩
    calc 1 = m⁻¹ * m := (inv_mul_cancel₀ hm.ne').symm
      _ ≤ _ := mul_le_mul (by linarith) (hm' z) hm.le (by linarith)

/-- The equations of a field at one point. -/
private theorem exists_isPoint (κ t : ℝ) (q α β : ℂ → ℂ) (x y : ℂ → EuclideanSpace ℂ (Fin 2))
    (z : ℂ) : ∃ P₀ P₁ P₂ P₃ : ℂ, IsPoint √(2 * κ) t (α z) (β z) (x z 0) (x z 1) (y z 0) (y z 1)
      (2 * wirtinger (fun w => x w 0) z) (dbar q (fun w => x w 1) z)
      (2 * wirtingerBar (fun w => y w 0) z) (del q (fun w => y w 1) z) P₀ P₁ P₂ P₃ ∧
      ∃ p, ‖P₀‖ ≤ p ∧ ‖P₁‖ ≤ p ∧ ‖P₂‖ ≤ p ∧ ‖P₃‖ ≤ p ∧ p ^ 2 =
        ‖adjointLinearised κ q (fun w => t * α w) y z +
            bracketFirst κ (x z) !₂[0, t * β z]‖ ^ 2 +
          ‖linearised κ q (fun w => t * α w) x z - (√(2 * κ) : ℂ) •
            !₂[I * (t * β z) * conj (y z 1), I * (t * β z) * conj (y z 0)]‖ ^ 2 := by
  let U := adjointLinearised κ q (fun w => t * α w) y z + bracketFirst κ (x z) !₂[0, t * β z]
  let V := linearised κ q (fun w => t * α w) x z - (√(2 * κ) : ℂ) •
    !₂[I * (t * β z) * conj (y z 1), I * (t * β z) * conj (y z 0)]
  have hU (i : Fin 2) : ‖U i‖ ≤ √(‖U‖ ^ 2 + ‖V‖ ^ 2) :=
    (PiLp.norm_apply_le U i).trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ‖V‖)))
  have hV (i : Fin 2) : ‖V i‖ ≤ √(‖U‖ ^ 2 + ‖V‖ ^ 2) :=
    (PiLp.norm_apply_le V i).trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ‖U‖)))
  refine ⟨U 0, U 1, V 0, V 1, ?_, _, hU 0, hU 1, hV 0, hV 1, Real.sq_sqrt (by positivity)⟩
  constructor <;> simp [U, V, adjointLinearised, linearised, bracketFirst] <;> ring

/-- The equations bound the values of a field, up to a function whose integral is zero. -/
private theorem IsHolomorphicPair.exists_null (h : IsHolomorphicPair q α β) (hκ : 0 < κ) :
    ∃ K, 0 < K ∧ ∀ (t : ℝ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ t → ContDiff ℝ ∞ x →
      ContDiff ℝ ∞ y → HasCompactSupport x → HasCompactSupport y → ∃ e ∈ nullFunctions, ∀ z,
        t ^ 2 * (‖x z 0‖ ^ 2 + ‖x z 1‖ ^ 2 + ‖y z 0‖ ^ 2 + ‖y z 1‖ ^ 2) ≤
          K * (‖adjointLinearised κ q (fun w => t * α w) y z +
            bracketFirst κ (x z) !₂[0, t * β z]‖ ^ 2 +
          ‖linearised κ q (fun w => t * α w) x z - (√(2 * κ) : ℂ) •
            !₂[I * (t * β z) * conj (y z 1), I * (t * β z) * conj (y z 0)]‖ ^ 2) + e z := by
  obtain ⟨A, hA, -, hAs, h1⟩ := h.exists_const (show 0 < √(2 * κ) by positivity)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  refine ⟨(1 + 4 * A ^ 4) * (4 * (2 * A ^ 5) ^ 2 + 2 * (2 * A ^ 5) ^ 2 *
    (1 + 4 * (2 * A ^ 5) ^ 2)), by positivity, fun t x y ht hx hy hcx hcy => ?_⟩
  have hx' := contDiff_apply hx
  have hy' := contDiff_apply hy
  have hc {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun w => conj (f w) :=
    conjCLE.contDiff.comp hf
  have hα := h.contDiff_fst
  have hβ := h.contDiff_snd
  have hn (z : ℂ) : ((‖α z‖ ^ 2 + ‖β z‖ ^ 2 : ℝ) : ℂ) = α z * conj (α z) + β z * conj (β z) := by
    push_cast
    rw [norm_sq_eq, norm_sq_eq]
  have hn0 (z : ℂ) : α z * conj (α z) + β z * conj (β z) ≠ 0 := by
    rw [← hn, ofReal_ne_zero]
    exact (pos_of_mul_pos_right (zero_lt_one.trans_le (h1 z).2.2.1) hA0.le).ne'
  let l : ℂ → ℂ := fun z => (α z * x z 0 + β z * conj (y z 0)) *
    (α z * conj (α z) + β z * conj (β z))⁻¹
  have hl : ContDiff ℝ ∞ l := ((hα.mul (hx' 0)).add (hβ.mul (hc (hy' 0)))).mul
    (((hα.mul (hc hα)).add (hβ.mul (hc hβ))).inv hn0)
  have hl' (z : ℂ) : (α z * conj (α z) + β z * conj (β z)) * l z =
      α z * x z 0 + β z * conj (y z 0) := by rw [mul_comm, inv_mul_cancel_right₀ (hn0 z)]
  have m1 := wirtinger_mem ((((hc hα).mul (hc (hy' 0))).sub ((hc hβ).mul (hx' 0))).mul (hy' 1))
    (hasCompactSupport_apply hcy 1).mul_left
  have m2 := wirtinger_mem (hl.mul (hc (hx' 1)))
    ((hasCompactSupport_apply hcx 1).comp_left (map_zero conj)).mul_left
  refine ⟨_, nullFunctions.smul_mem (1 + 4 * A ^ 4) (nullFunctions.add_mem
    (nullFunctions.smul_mem (2 * (A ^ 2 * t)) m2)
    (nullFunctions.smul_mem (2 * (1 + 4 * (2 * A ^ 5) ^ 2) * (A ^ 2 * t)) m1)), fun z => ?_⟩
  have d {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : DifferentiableAt ℝ f z :=
    hf.differentiable (by simp) z
  obtain ⟨ha, hb, hn1, hw, -⟩ := h1 z
  obtain ⟨P₀, P₁, P₂, P₃, h2, p, hP₀, hP₁, hP₂, hP₃, hp⟩ := exists_isPoint κ t q α β x y z
  have h3 := h2.sq_le (w := β z * del q α z - α z * del q β z) (δ := del q l z) (l := l z)
    hA ht hAs ha hb hn1 hw (by rw [hn, hl']) (by
      rw [hn]
      exact del_second (d hα) (d hβ) (h.dbar_fst z) (h.dbar_snd z) (d (hx' 0)) (d (hy' 0)) (d hl)
        hl') hP₀ hP₁ hP₂ hP₃
  rw [← (wirtinger_mul_conj (d hl) (d (hx' 1))).1, ← wirtinger_first (d hα) (d hβ) (h.dbar_fst z)
    (h.dbar_snd z) (d (hx' 0)) (d (hy' 0)) (d (hy' 1))] at h3
  rw [← hp]
  refine h3.trans_eq ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem integrable_pair (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    {x y : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hcx : HasCompactSupport x) (hcy : HasCompactSupport y) :
    Integrable fun z => ‖adjointLinearised κ q α y z + bracketFirst κ (x z) !₂[0, β z]‖ ^ 2 +
      ‖linearised κ q α x z - (√(2 * κ) : ℂ) •
        !₂[I * β z * conj (y z 1), I * β z * conj (y z 0)]‖ ^ 2 := by
  have hc {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun w => conj (f w) :=
    conjCLE.contDiff.comp hf
  have hx' := contDiff_apply hx
  have hy' := contDiff_apply hy
  have h1 : ContDiff ℝ ∞ fun z => bracketFirst κ (x z) !₂[0, β z] :=
    .const_smul (√(2 * κ) : ℂ) (contDiff_pair ((contDiff_const.mul (hc (hx' 1))).mul hβ)
      (((contDiff_const.mul (hc (hx' 0))).mul hβ).sub
        ((contDiff_const (c := I * 0)).mul (hx' 1))))
  have h2 : ContDiff ℝ ∞ fun z => (√(2 * κ) : ℂ) •
      !₂[I * β z * conj (y z 1), I * β z * conj (y z 0)] :=
    .const_smul (√(2 * κ) : ℂ) (contDiff_pair ((contDiff_const.mul hβ).mul (hc (hy' 1)))
      ((contDiff_const.mul hβ).mul (hc (hy' 0))))
  refine Continuous.integrable_of_hasCompactSupport
    ((((contDiff_adjointLinearised hq hα hy).add h1).continuous.norm.pow 2).add
      (((contDiff_linearised hq hα hx).sub h2).continuous.norm.pow 2))
    (.intro (hcx.isCompact.union hcy.isCompact) fun z hz => ?_)
  rw [Set.mem_union, not_or] at hz
  rw [(linearised_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 hz.1)).1,
    (linearised_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 hz.2)).2,
    image_eq_zero_of_notMem_tsupport hz.1, image_eq_zero_of_notMem_tsupport hz.2]
  simp [bracketFirst]

/-- **The linearised equations at large multiples of a pair without zeros are bounded below.** -/
theorem IsHolomorphicPair.exists_le_pair (h : IsHolomorphicPair q α β) (hκ : 0 < κ) :
    ∃ c, 0 < c ∧ ∀ (t : ℝ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ t → ContDiff ℝ ∞ x →
      ContDiff ℝ ∞ y → HasCompactSupport x → HasCompactSupport y →
      c * ∫ z, (t ^ 2 * (‖x z‖ ^ 2 + ‖y z‖ ^ 2) + ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2 +
          ‖del q (fun w => x w 1) z‖ ^ 2 + ‖dbar q (fun w => x w 1) z‖ ^ 2 +
          ‖fderiv ℝ (fun w => y w 0) z‖ ^ 2 + ‖del q (fun w => y w 1) z‖ ^ 2 +
          ‖dbar q (fun w => y w 1) z‖ ^ 2) ≤
        ∫ z, (‖adjointLinearised κ q (fun w => t * α w) y z +
            bracketFirst κ (x z) !₂[0, t * β z]‖ ^ 2 +
          ‖linearised κ q (fun w => t * α w) x z - (√(2 * κ) : ℂ) •
            !₂[I * (t * β z) * conj (y z 1), I * (t * β z) * conj (y z 0)]‖ ^ 2) := by
  have hs : 0 < √(2 * κ) := by positivity
  obtain ⟨A, hA, hsA, -, h1⟩ := h.exists_const hs
  obtain ⟨K, hK, h2⟩ := h.exists_null hκ
  have hK' : 0 < (1 + 16 * A ^ 4) * K + 12 := by positivity
  refine ⟨((1 + 16 * A ^ 4) * K + 12)⁻¹, inv_pos.2 hK', fun t x y ht hx hy hcx hcy => ?_⟩
  rw [inv_mul_le_iff₀ hK']
  obtain ⟨e, he, h3⟩ := h2 t x y ht hx hy hcx hcy
  have hq := h.contDiff_connection
  have n1 := norm_sq_del_mem (contDiff_const (c := 0)) (contDiff_apply hx 0)
    (hasCompactSupport_apply hcx 0)
  have n2 := norm_sq_del_mem (contDiff_const (c := 0)) (contDiff_apply hy 0)
    (hasCompactSupport_apply hcy 0)
  have n3 := norm_sq_del_mem hq (contDiff_apply hx 1) (hasCompactSupport_apply hcx 1)
  have n4 := norm_sq_del_mem hq (contDiff_apply hy 1) (hasCompactSupport_apply hcy 1)
  have n5 := nullFunctions.add_mem (nullFunctions.smul_mem (1 + 16 * A ^ 4) he)
    (nullFunctions.add_mem (nullFunctions.smul_mem 2⁻¹ (nullFunctions.sub_mem n2 n1))
      (nullFunctions.sub_mem n3 n4))
  have hi := integrable_pair (κ := κ) hq ((contDiff_const (c := (t : ℂ))).mul h.contDiff_fst)
    ((contDiff_const (c := (t : ℂ))).mul h.contDiff_snd) hx hy hcx hcy
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
    ((hi.const_mul ((1 + 16 * A ^ 4) * K + 12)).add n5.1) (ae_of_all _ fun z => ?_)).trans_eq ?_
  · have h4 := mul_le_mul_of_nonneg_left (h3 z) (show 0 ≤ 1 + 16 * A ^ 4 by positivity)
    obtain ⟨ha, hb, -, -, hq'⟩ := h1 z
    obtain ⟨P₀, P₁, P₂, P₃, h5, p, hP₀, hP₁, hP₂, hP₃, hp⟩ := exists_isPoint κ t q α β x y z
    have h6 := h5.deriv_le hA ht hs.le hsA ha hb hP₀ hP₁ hP₂ hP₃
    have h7 := norm_fderiv_sq_le (fun w => x w 0) z
    have h8 := norm_fderiv_sq_le (fun w => y w 0) z
    have h9 := mul_le_mul_of_nonneg_right (abs_le.1 hq').2 (sq_nonneg ‖x z 1‖)
    have h10 := mul_le_mul_of_nonneg_right (abs_le.1 hq').1 (sq_nonneg ‖y z 1‖)
    have h11 : wirtinger (fun _ => (0 : ℂ)) z = 0 := by simp [wirtinger]
    rw [← hp] at h4
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, EuclideanSpace.norm_sq_eq
      (x z), EuclideanSpace.norm_sq_eq (y z), Fin.sum_univ_two, h11, ← hp]
    simp only [del, dbar, map_zero, mul_zero, zero_mul, sub_zero, zero_im, add_zero, norm_mul,
      mul_pow, Complex.norm_ofNat] at h6 ⊢
    linarith
  · rw [integral_add' (hi.const_mul _) n5.1, n5.2, add_zero, integral_const_mul]

end SeibergWitten.PlaneVortex
