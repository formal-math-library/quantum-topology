/-
One-forms relative to a moving curve are positive near the curve and far from it: the algebra.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinGuide
import Canon.Lemmas.Topology.StarGauge

/-!
# Positive one-forms

A one-form on the product of the time and a strip of lines is positive if its derivative is positive
on the complex lines of the field. Near the curve this follows from a bound for a quadratic form.
Far from the curve the derivative has a magnetic part near the field, and an electric part that is
large along the field.

## Main results

* `SeibergWitten.HeegaardPlug.isPositiveForm_of_near`: near the curve.
* `SeibergWitten.HeegaardPlug.isPositiveForm_of_far`: far from the curve.
-/

open Complex Set
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A positive quadratic function is bounded below by a multiple of the square of the norm. -/
private theorem exists_mul_norm_sq_le {q : ℂ × ℝ → ℝ} (hq : Continuous q)
    (h2 : ∀ (t : ℝ) v, q (t • v) = t ^ 2 * q v) (h0 : ∀ v ≠ 0, 0 < q v) :
    ∃ m > 0, ∀ v, m * ‖v‖ ^ 2 ≤ q v := by
  obtain ⟨c, hc, h⟩ := StarGauge.exists_pos_mul_norm_le (g := fun v => √(q v)) hq.sqrt
    (fun t v ht => by rw [h2, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht])
      fun v hv => Real.sqrt_pos.2 (h0 v hv)
  refine ⟨c ^ 2, by positivity, fun v => ?_⟩
  rw [← mul_pow]
  refine (Real.le_sqrt (by positivity) ?_).1 (h v)
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using (h2 0 0).ge
  · exact (h0 v hv).le

/-- The square of a length is positive. -/
private theorem turnSq_pos {ν : ℂ} (hν : 0 < ν.im) {u : ℂ × ℝ} (hu : u ≠ 0) : 0 < turnSq ν u := by
  rw [turnSq_eq hν.ne']
  rcases ne_or_eq u.2 0 with h1 | h1
  · positivity
  rcases ne_or_eq u.1.im 0 with h2 | h2
  · positivity
  have h3 : u.1.re ≠ 0 := fun h3 => hu (Prod.ext (Complex.ext h3 h2) h1)
  rw [h1, h2, mul_zero, sub_zero]
  positivity

/-- A one-form is positive near the curve, by `mul_sq_fieldTurn_le`. -/
theorem isPositiveForm_of_near {σ k : ℝ} {ν b : ℂ} {V : ℂ × ℝ} {f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ}
    {x : ℝ × ℂ × ℝ} (hσ : σ ≠ 0) (hν : 0 < ν.im) (hk : 0 ≤ k)
    (hV : V.2 + (conj V.1 * quarterTurn ν b).im ≠ 0)
    (h : ∀ c ∈ Icc (-1 : ℝ) 1, ∀ v : ℂ × ℝ, let w := fieldTurn σ ν V v
      (k * w.1 ^ 2 + turnSq ν (v.1 - v.2 * b, 0)) / 16 ≤
        timeFormDeriv f x (0, v) w + c * w.1 * timeForm f x (0, v)) :
    IsPositiveForm σ (k / 32) ν V f x := by
  have h0 (a : ℂ) (t : ℝ) : 0 ≤ turnSq ν (a, t) := by
    rw [turnSq_eq hν.ne']
    positivity
  rcases hk.eq_or_lt with rfl | hk
  · refine ⟨1, one_pos, fun c hc v => ?_⟩
    have h1 := h c hc v
    simp only [zero_mul, zero_add, zero_div] at h1 ⊢
    exact (div_nonneg (h0 _ _) (by norm_num)).trans h1
  let q (v : ℂ × ℝ) : ℝ := k * (fieldTurn σ ν V v).1 ^ 2 / 2 + turnSq ν (v.1 - v.2 * b, 0)
  have hq (t : ℝ) (v : ℂ × ℝ) : q (t • v) = t ^ 2 * q v := by
    have h1 : ((t • v).1 - (t • v).2 * b, (0 : ℝ)) = t • (v.1 - v.2 * b, (0 : ℝ)) := by
      simp [mul_sub, mul_assoc]
    have h2 : (fieldTurn σ ν V (t • v)).1 = t * (fieldTurn σ ν V v).1 := by
      simp [fieldTurn, quarterTurn]
      ring
    simp only [q, h1, turnSq_smul, h2]
    ring
  obtain ⟨m, hm, h1⟩ := exists_mul_norm_sq_le (q := q)
    (by simp only [q, fieldTurn, turnSq, quarterTurn]; fun_prop) hq fun v hv => by
      refine (add_nonneg (by positivity) (h0 _ _)).lt_of_ne' fun h1 => hv ?_
      obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (h0 _ _)).1 h1
      have h4 : v.1 = v.2 * b := by
        by_contra h4
        exact (turnSq_pos hν (u := (v.1 - v.2 * b, 0)) fun h5 =>
          h4 (sub_eq_zero.1 (congrArg Prod.fst h5))).ne' h3
      have h5 : (fieldTurn σ ν V v).1 = σ * v.2 * (V.2 + (conj V.1 * quarterTurn ν b).im) := by
        simp [fieldTurn, quarterTurn, h4]
        ring
      have h6 : (fieldTurn σ ν V v).1 = 0 := by simpa [hk.ne'] using h2
      have h7 : v.2 = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 (h5.symm.trans h6)).resolve_right hV)).resolve_left hσ
      exact Prod.ext (by rw [h4, h7]; simp) h7
  refine ⟨2 * m / k, by positivity, fun c hc v => ?_⟩
  intro w
  have h2 : m * ‖v‖ ^ 2 ≤ k * w.1 ^ 2 / 2 + turnSq ν (v.1 - v.2 * b, 0) := h1 v
  refine le_trans ?_ (h c hc v)
  rw [show k / 32 * (w.1 ^ 2 + 2 * m / k * ‖v‖ ^ 2) = k / 32 * w.1 ^ 2 + m * ‖v‖ ^ 2 / 16 by
    field_simp
    ring]
  linarith

/-- The derivative of a one-form, by its magnetic part `W` and its electric part `ε`. -/
private theorem timeFormDeriv_eq (f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ) (x w : ℝ × ℂ × ℝ) (v : ℂ × ℝ) :
    let f' := fderiv ℝ f x
    let W : ℂ × ℝ := (⟨(f' (0, I, 0)).1.2, (f' (0, 0, 1)).1.1 - (f' (0, 1, 0)).1.2⟩,
      1 - (f' (0, I, 0)).1.1)
    let ε (v : ℂ × ℝ) : ℝ := (f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 - (f' (0, v)).2
    timeFormDeriv f x (0, v) w = W.2 * (conj v.1 * w.2.1).im - v.2 * (conj W.1 * w.2.1).im +
      w.2.2 * (conj W.1 * v.1).im - w.1 * ε v := by
  intro f' W ε
  have hf (u : ℝ × ℂ × ℝ) : f' u = u.1 • f' (1, 0) + u.2.1.re • f' (0, 1, 0) +
      u.2.1.im • f' (0, I, 0) + u.2.2 • f' (0, 0, 1) := by
    simp only [← map_smul, ← map_add]
    congr 1
    refine Prod.ext (by simp) (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp
  have h1 : timeFormDeriv f x (0, v) w = (conj v.1 * w.2.1).im +
      ((f' (0, v)).1.1 * w.2.1.re - (f' w).1.1 * v.1.re) +
      ((f' (0, v)).1.2 * w.2.2 - (f' w).1.2 * v.2) + ((f' (0, v)).2 * w.1 - (f' w).2 * 0) := rfl
  simp only [h1, hf (0, v), hf w, ε, W]
  simp
  ring

/-- The scalar product of the length `turnSq`. -/
private def turnInner (ν : ℂ) (a b : ℂ × ℝ) : ℝ := (conj a.1 * quarterTurn ν b.1).im + a.2 * b.2

/-- The scalar product in coordinates in which it is diagonal. -/
private theorem turnInner_eq {ν : ℂ} (hν : ν.im ≠ 0) (a b : ℂ × ℝ) : turnInner ν a b =
    ν.im * (a.1.re - ν.re / ν.im * a.1.im) * (b.1.re - ν.re / ν.im * b.1.im) +
      a.1.im * b.1.im / ν.im + a.2 * b.2 := by
  simp [turnInner, quarterTurn]
  field_simp
  ring

/-- The scalar product of a vector with itself. -/
private theorem turnInner_self {ν : ℂ} (hν : ν.im ≠ 0) (a : ℂ × ℝ) :
    turnInner ν a a = turnSq ν a := by
  rw [turnInner_eq hν, turnSq_eq hν]
  ring

/-- The scalar product is linear in the second vector. -/
private theorem turnInner_smul_sub {ν : ℂ} (hν : ν.im ≠ 0) (a b c : ℂ × ℝ) (s t : ℝ) :
    turnInner ν a (s • b - t • c) = s * turnInner ν a b - t * turnInner ν a c := by
  simp only [turnInner_eq hν, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub, Prod.smul_snd, sub_re,
    sub_im, smul_re, smul_im, smul_eq_mul]
  ring

/-- The length of a combination of two vectors. -/
private theorem turnSq_smul_sub {ν : ℂ} (hν : ν.im ≠ 0) (a b : ℂ × ℝ) (s t : ℝ) :
    turnSq ν (s • a - t • b) =
      s ^ 2 * turnSq ν a - 2 * s * t * turnInner ν a b + t ^ 2 * turnSq ν b := by
  simp only [turnInner_eq hν, turnSq_eq hν, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub,
    Prod.smul_snd, sub_re, sub_im, smul_re, smul_im, smul_eq_mul]
  ring

/-- The triple product of `W`, `v` and the vector product of `V` and `v`. -/
private theorem triple_eq {σ : ℝ} {ν : ℂ} (hν : ν.im ≠ 0) (W V v : ℂ × ℝ) :
    let w := fieldTurn σ ν V v
    W.2 * (conj v.1 * w.2.1).im - v.2 * (conj W.1 * w.2.1).im + w.2.2 * (conj W.1 * v.1).im =
      turnSq ν v * turnInner ν W V - turnInner ν V v * turnInner ν W v := by
  simp only [turnInner_eq hν, turnSq_eq hν, fieldTurn, quarterTurn]
  simp
  field_simp
  ring

/-- The inequality of Cauchy and Schwarz. -/
private theorem turnInner_sq_le {ν : ℂ} (hν : 0 < ν.im) (a b : ℂ × ℝ) :
    turnInner ν a b ^ 2 ≤ turnSq ν a * turnSq ν b := by
  rw [turnInner_eq hν.ne', turnSq_eq hν.ne', turnSq_eq hν.ne', ← sub_nonneg]
  generalize a.1.re - ν.re / ν.im * a.1.im = p
  generalize b.1.re - ν.re / ν.im * b.1.im = q
  have h1 : (ν.im * p ^ 2 + a.1.im ^ 2 / ν.im + a.2 ^ 2) * (ν.im * q ^ 2 + b.1.im ^ 2 / ν.im +
      b.2 ^ 2) - (ν.im * p * q + a.1.im * b.1.im / ν.im + a.2 * b.2) ^ 2 =
      (p * b.1.im - q * a.1.im) ^ 2 + ν.im * (p * b.2 - q * a.2) ^ 2 +
        (a.1.im * b.2 - b.1.im * a.2) ^ 2 / ν.im := by
    field_simp
    ring
  rw [h1]
  positivity

/-- The bound for the derivative of the one-form, in terms of the part of a vector along the field
and the length `X` of the other part. -/
private theorem mul_le_far {n δ L k m a X g : ℝ} (hn1 : -(1 / 16) ≤ n - 1) (hn2 : n - 1 ≤ 1 / 16)
    (hk : (L + δ) ^ 2 ≤ k) (hm : 0 < m) (ha : m * a ≤ X ^ 2 + g ^ 2 / n) :
    k / 16 * (g ^ 2 + 4 * m / (1 + k) * a) ≤
      n * X ^ 2 - (1 / 8 * X ^ 2 + |g| * (δ * X)) + (g ^ 2 / n * k - |g| * (L * X)) := by
  have hn : 0 < n := by linarith
  have hk0 : 0 ≤ k := (sq_nonneg _).trans hk
  have h1 : k / (1 + k) ≤ 1 ∧ k / (1 + k) ≤ k := by
    rw [div_le_one (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> nlinarith
  have h2 : m * a ≤ X ^ 2 + 16 / 15 * g ^ 2 := by
    refine ha.trans (add_le_add_right ?_ _)
    rw [div_le_iff₀ hn]
    nlinarith [sq_nonneg g]
  have h3 : k / 16 * (4 * m / (1 + k) * a) = k / (1 + k) * (m * a) / 4 := by
    field_simp
    ring
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ k / (1 + k) by positivity)
  have h5 := mul_le_mul_of_nonneg_right h1.1 (sq_nonneg X)
  have h6 := mul_le_mul_of_nonneg_right h1.2 (sq_nonneg g)
  have h0 := mul_nonneg hk0 (sq_nonneg g)
  have h7 : 16 / 17 * (k * g ^ 2) ≤ g ^ 2 / n * k := by
    rw [div_mul_eq_mul_div (g ^ 2), le_div_iff₀ hn]
    nlinarith
  have h8 := mul_le_mul_of_nonneg_right hk (sq_nonneg g)
  have h9 := two_mul_le_add_sq X ((L + δ) * |g|)
  have h11 := mul_le_mul_of_nonneg_right (show 15 / 16 ≤ n by linarith) (sq_nonneg X)
  rw [mul_pow, sq_abs] at h9
  rw [mul_add, h3]
  linarith [sq_nonneg X]

/-- A one-form is positive if the magnetic part `W` of its derivative is near the field, and the
electric part `ε` is large along the field. -/
theorem isPositiveForm_of_far {σ k δ L : ℝ} {ν : ℂ} {V : ℂ × ℝ} {f : ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ}
    {x : ℝ × ℂ × ℝ} (hσ : σ ^ 2 = 1) (hν : 0 < ν.im) (hV : |turnSq ν V - 1| ≤ 1 / 16)
    (hδ : 0 ≤ δ) :
    let f' := fderiv ℝ f x
    let W : ℂ × ℝ := (⟨(f' (0, I, 0)).1.2, (f' (0, 0, 1)).1.1 - (f' (0, 1, 0)).1.2⟩,
      1 - (f' (0, I, 0)).1.1)
    let ε (v : ℂ × ℝ) : ℝ := (f' (1, 0)).1.1 * v.1.re + (f' (1, 0)).1.2 * v.2 - (f' (0, v)).2
    turnSq ν (W - V) ≤ δ ^ 2 →
      |(conj V.1 * quarterTurn ν (W - V).1).im + V.2 * (W - V).2| ≤ 1 / 8 →
      (∀ c ∈ Icc (-1 : ℝ) 1, k ≤ -σ * (ε V - c * timeForm f x (0, V)) ∧
        ∀ v : ℂ × ℝ, (conj V.1 * quarterTurn ν v.1).im + V.2 * v.2 = 0 →
          |ε v - c * timeForm f x (0, v)| ≤ L * √(turnSq ν v)) → (L + δ) ^ 2 ≤ k →
      IsPositiveForm σ (k / 16) ν V f x := by
  intro f' W ε hW hWV h hk
  obtain ⟨m, hm, hm'⟩ := exists_mul_norm_sq_le (q := turnSq ν)
    (by unfold turnSq quarterTurn; fun_prop) (turnSq_smul ν) fun v hv => turnSq_pos hν hv
  have hk0 : 0 ≤ k := (sq_nonneg _).trans hk
  refine ⟨4 * m / (1 + k), by positivity, fun c hc v => ?_⟩
  intro w
  obtain ⟨h1, h2⟩ := h c hc
  obtain ⟨hn1, hn2⟩ := abs_le.1 hV
  have hν0 := hν.ne'
  set n := turnSq ν V
  set g := turnInner ν V v with hg
  have hn : 0 < n := by linarith
  have hw : w.1 = σ * g := rfl
  -- the part of `v` orthogonal to `V`
  let v' : ℂ × ℝ := (1 : ℝ) • v - (g / n) • V
  have h3 : turnInner ν V v' = 0 := by
    rw [turnInner_smul_sub hν0, turnInner_self hν0, one_mul, div_mul_cancel₀ _ hn.ne', sub_self]
  have h4 : turnSq ν v = turnSq ν v' + g ^ 2 / n := by
    rw [turnSq_smul_sub hν0, show turnInner ν v V = g from ?_]
    · field_simp
      ring
    · rw [hg, turnInner_eq hν0, turnInner_eq hν0]
      ring
  have h5 : ε v - c * timeForm f x (0, v) =
      g / n * (ε V - c * timeForm f x (0, V)) + (ε v' - c * timeForm f x (0, v')) := by
    have h5 : f' (0, v') = f' (0, v) - (g / n) • f' (0, V) := by
      rw [← map_smul, ← map_sub]
      simp [v']
    simp only [ε, timeForm, h5, v']
    simp
    ring
  -- the magnetic part
  let z : ℂ × ℝ := turnSq ν v • V - g • v
  have h6 : timeFormDeriv f x (0, v) w =
      turnSq ν v * n - g ^ 2 + turnInner ν (W - V) z - w.1 * ε v := by
    have h7 (u : ℂ × ℝ) : turnInner ν W u = turnInner ν V u + turnInner ν (W - V) u := by
      simp only [turnInner_eq hν0, Prod.fst_sub, Prod.snd_sub, sub_re, sub_im]
      ring
    refine (timeFormDeriv_eq f x w v).trans ?_
    rw [show _ = _ from triple_eq (σ := σ) hν0 W V v, turnInner_smul_sub hν0, h7, h7,
      turnInner_self hν0]
    ring
  set X := √(turnSq ν v') with hX
  have h7 : turnSq ν v' = X ^ 2 := by
    rw [hX, Real.sq_sqrt]
    rw [turnSq_eq hν0]
    positivity
  have h8 : |turnInner ν (W - V) z| ≤ 1 / 8 * X ^ 2 + |g| * (δ * X) := by
    have h9 : z = X ^ 2 • V - g • v' := by
      simp only [z]
      rw [h4, h7, add_smul, smul_sub, one_smul, smul_smul, show g * (g / n) = g ^ 2 / n by ring]
      abel
    have h10 : turnInner ν (W - V) V = turnInner ν V (W - V) := by
      rw [turnInner_eq hν0, turnInner_eq hν0]
      ring
    have h11 : |turnInner ν (W - V) v'| ≤ δ * X :=
      abs_le_of_sq_le_sq ((turnInner_sq_le hν _ _).trans (by rw [h7, mul_pow]; gcongr))
        (mul_nonneg hδ (Real.sqrt_nonneg _))
    rw [h9, turnInner_smul_sub hν0, h10]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_sq, mul_comm]
      exact mul_le_mul_of_nonneg_right hWV (sq_nonneg X)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h11 (abs_nonneg g)
  -- the electric part
  have h9 : g ^ 2 / n * k - |g| * (L * X) ≤ -(w.1 * (ε v - c * timeForm f x (0, v))) := by
    have h10 := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg g) hn.le)
    have h11 : |σ * g * (ε v' - c * timeForm f x (0, v'))| ≤ |g| * (L * X) := by
      rw [abs_mul, abs_mul, ← Real.sqrt_sq_eq_abs σ, hσ, Real.sqrt_one, one_mul]
      exact mul_le_mul_of_nonneg_left (h2 v' h3) (abs_nonneg g)
    rw [hw, h5]
    have h12 := (abs_le.1 h11).2
    have h13 : g ^ 2 / n = g * (g / n) := by ring
    rw [h13] at h10 ⊢
    linarith
  have h10 := mul_le_far hn1 hn2 hk hm ((hm' v).trans_eq (h4.trans (by rw [h7])))
  have h11 : turnSq ν v * n - g ^ 2 = n * X ^ 2 := by
    rw [h4, h7, add_mul, div_mul_cancel₀ _ hn.ne', mul_comm]
    ring
  have h12 : w.1 ^ 2 = g ^ 2 := by rw [hw, mul_pow, hσ, one_mul]
  have h13 := (abs_le.1 h8).1
  rw [h6, h11, h12]
  linarith

end SeibergWitten.HeegaardPlug
