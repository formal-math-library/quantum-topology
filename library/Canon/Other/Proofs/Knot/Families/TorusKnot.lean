import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Torus knots and links

The standard torus in `ℝ³` has core circle of radius two in the horizontal plane and tube radius
one. The link `torusLink p q` runs `p` times along the core and `q` times round it.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The point of the standard torus with longitude angle `θ` and meridian angle `φ`. The minus
sign makes a positive turn of the meridian link the core positively. -/
def torusPoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + Real.cos φ) * Real.cos θ, (2 + Real.cos φ) * Real.sin θ, -Real.sin φ]

lemma contDiff_torusPoint_line (a b c e : ℝ) :
    ContDiff ℝ ∞ fun t => torusPoint (a * t + b) (c * t + e) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [torusPoint] <;> fun_prop

lemma deriv_torusPoint_line_ne_zero {a c : ℝ} (h : a ≠ 0 ∨ c ≠ 0) (b e t : ℝ) :
    deriv (fun t => torusPoint (a * t + b) (c * t + e)) t ≠ 0 := by
  intro h0
  have hd := ((contDiff_torusPoint_line a b c e).differentiable (by simp) t).hasDerivAt
  rw [h0] at hd
  have hj : ∀ j : Fin 3, HasDerivAt (fun u => torusPoint (a * u + b) (c * u + e) j) 0 t :=
    fun j => by simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
  have hθ : HasDerivAt (fun u : ℝ => a * u + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hφ : HasDerivAt (fun u : ℝ => c * u + e) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const e
  have e0 := (hj 0).unique
    (by simpa [torusPoint] using (hφ.cos.const_add 2).fun_mul hθ.cos)
  have e1 := (hj 1).unique
    (by simpa [torusPoint] using (hφ.cos.const_add 2).fun_mul hθ.sin)
  have e2 := (hj 2).unique (by simpa [torusPoint] using hφ.sin.fun_neg)
  have hr : 0 < 2 + Real.cos (c * t + e) := by linarith [Real.neg_one_le_cos (c * t + e)]
  have sθ := Real.sin_sq_add_cos_sq (a * t + b)
  have sφ := Real.sin_sq_add_cos_sq (c * t + e)
  have f0 : c * Real.sin (c * t + e) = 0 := by
    linear_combination (Real.cos (a * t + b)) * e0 + (Real.sin (a * t + b)) * e1
      - (c * Real.sin (c * t + e)) * sθ
  have f1 : a = 0 := by
    have : (2 + Real.cos (c * t + e)) * a = 0 := by
      linear_combination (Real.sin (a * t + b)) * e0 - (Real.cos (a * t + b)) * e1
        - (a * (2 + Real.cos (c * t + e))) * sθ
    simpa [hr.ne'] using this
  have f2 : c = 0 := by
    linear_combination (Real.sin (c * t + e)) * f0 + (Real.cos (c * t + e)) * e2 - c * sφ
  exact h.elim (· f1) (· f2)

lemma torusPoint_eq_iff {θ φ θ' φ' : ℝ} :
    torusPoint θ φ = torusPoint θ' φ' ↔
      (θ : Real.Angle) = θ' ∧ (φ : Real.Angle) = φ' := by
  constructor
  · intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [torusPoint] at h0 h1 h2
    have hr : 0 < 2 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
    have hr' : 0 < 2 + Real.cos φ' := by linarith [Real.neg_one_le_cos φ']
    have hcos : Real.cos φ = Real.cos φ' := by
      have : (2 + Real.cos φ) ^ 2 = (2 + Real.cos φ') ^ 2 := by
        have s := Real.sin_sq_add_cos_sq θ
        have s' := Real.sin_sq_add_cos_sq θ'
        have q0 := congrArg (· ^ 2) h0
        have q1 := congrArg (· ^ 2) h1
        simp only [mul_pow] at q0 q1
        linear_combination q0 + q1 - (2 + Real.cos φ) ^ 2 * s + (2 + Real.cos φ') ^ 2 * s'
      nlinarith
    refine ⟨Real.Angle.cos_sin_inj ?_ ?_, Real.Angle.cos_sin_inj hcos h2⟩
    · rw [← hcos] at h0; exact mul_left_cancel₀ hr.ne' h0
    · rw [← hcos] at h1; exact mul_left_cancel₀ hr.ne' h1
  · rintro ⟨h, h'⟩
    have hc := congrArg Real.Angle.cos h
    have hs := congrArg Real.Angle.sin h
    have hc' := congrArg Real.Angle.cos h'
    have hs' := congrArg Real.Angle.sin h'
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hc hs hc' hs'
    simp [torusPoint, hc, hs, hc', hs']

namespace Link

/-- For `k`, the `k`-th of the `gcd p q` parallel curves of slope `(p, q)` on the standard torus;
its parameter runs once round it as `t` increases by one. -/
def torusCurve (p q : ℤ) (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let d : ℕ := Int.gcd p q
  let a : ℝ := ((p / d : ℤ) : ℝ)
  let b : ℝ := ((q / d : ℤ) : ℝ)
  let s : ℝ := k / (d * (a ^ 2 + b ^ 2))
  torusPoint (2 * Real.pi * a * t + -(2 * Real.pi * b * s))
    (2 * Real.pi * b * t + 2 * Real.pi * a * s)

lemma bezout_div_gcd {p q : ℤ} (hd : Int.gcd p q ≠ 0) :
    ∃ x y : ℤ, x * (p / Int.gcd p q) + y * (q / Int.gcd p q) = 1 := by
  refine ⟨Int.gcdA p q, Int.gcdB p q, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd) ?_⟩
  have hb := Int.gcd_eq_gcd_ab p q
  have hp := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
  have hq := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
  linear_combination Int.gcdA p q * hp + Int.gcdB p q * hq - hb

lemma div_gcd_ne_zero {p q : ℤ} (hd : Int.gcd p q ≠ 0) :
    (((p / Int.gcd p q : ℤ) : ℝ) ≠ 0 ∨ ((q / Int.gcd p q : ℤ) : ℝ) ≠ 0) := by
  obtain ⟨x, y, hxy⟩ := bezout_div_gcd hd
  by_contra h
  push Not at h
  simp [Int.cast_eq_zero.mp h.1, Int.cast_eq_zero.mp h.2] at hxy

lemma torusCurve_periodic (p q : ℤ) (k : ℕ) : Function.Periodic (torusCurve p q k) 1 := by
  intro t
  refine torusPoint_eq_iff.2 ⟨?_, ?_⟩
  · exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨p / Int.gcd p q, by ring⟩
  · exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨q / Int.gcd p q, by ring⟩

lemma torusCurve_eq_imp {p q : ℤ} {i j : ℕ} (hi : i < Int.gcd p q) (hj : j < Int.gcd p q)
    {s t : ℝ} (h : torusCurve p q i s = torusCurve p q j t) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  have hd : Int.gcd p q ≠ 0 := Nat.ne_zero_of_lt hi
  obtain ⟨x, y, hxy⟩ := bezout_div_gcd hd
  obtain ⟨hθ, hφ⟩ := torusPoint_eq_iff.1 h
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hθ
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hφ
  have hne := div_gcd_ne_zero hd
  set d := Int.gcd p q with hdd
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hxyR : (x : ℝ) * ((p / (d : ℤ) : ℤ) : ℝ) + y * ((q / (d : ℤ) : ℤ) : ℝ) = 1 := by
    exact_mod_cast hxy
  set a : ℝ := ((p / (d : ℤ) : ℤ) : ℝ) with ha
  set b : ℝ := ((q / (d : ℤ) : ℤ) : ℝ) with hb
  have hN : 0 < a ^ 2 + b ^ 2 := by
    rcases hne with ha0 | hb0
    · have := pow_two_pos_of_ne_zero ha0; positivity
    · have := pow_two_pos_of_ne_zero hb0; positivity
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have em : a * (s - t) - b * ((i : ℝ) / (d * (a ^ 2 + b ^ 2)) - j / (d * (a ^ 2 + b ^ 2)))
      = m := by
    apply mul_left_cancel₀ hπ; linear_combination hm
  have en : b * (s - t) + a * ((i : ℝ) / (d * (a ^ 2 + b ^ 2)) - j / (d * (a ^ 2 + b ^ 2)))
      = n := by
    apply mul_left_cancel₀ hπ; linear_combination hn
  have hz : ((i : ℤ) - j : ℤ) = (d : ℤ) * (n * (p / (d : ℤ)) - m * (q / (d : ℤ))) := by
    have : ((i : ℝ) - j) = d * (n * a - m * b) := by
      rw [← em, ← en]; field_simp; ring
    rw [ha, hb] at this
    exact_mod_cast this
  have hij : i = j := by
    have hlt : |((i : ℤ) - j)| < (d : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    rw [hz, abs_mul, Nat.abs_cast] at hlt
    have : |n * (p / (d : ℤ)) - m * (q / (d : ℤ))| < 1 :=
      (mul_lt_iff_lt_one_right (by omega)).1 hlt
    have hzero := Int.abs_lt_one_iff.1 this
    rw [hzero, mul_zero] at hz
    omega
  subst hij
  refine ⟨rfl, -(x * m + y * n), ?_⟩
  push_cast
  rw [← em, ← en]
  linear_combination (s - t) * hxyR

/-- The torus link of type `(p, q)`: `gcd p q` parallel curves on the standard torus which
together wind `p` times along the core and `q` times round it, oriented in the direction `(p, q)`.

-/
def torusLink (p q : ℤ) : Link where
  numComponents := Int.gcd p q
  curve k := torusCurve p q k
  smooth k := contDiff_torusPoint_line _ _ _ _
  periodic k := torusCurve_periodic p q k
  deriv_ne_zero k t := by
    refine deriv_torusPoint_line_ne_zero ?_ _ _ t
    simpa [Real.pi_ne_zero] using div_gcd_ne_zero (Nat.ne_zero_of_lt k.isLt)
  eq_imp i j s t h :=
    ⟨Fin.ext (torusCurve_eq_imp i.isLt j.isLt h).1, (torusCurve_eq_imp i.isLt j.isLt h).2⟩

/-- A torus knot: a knot that is isotopic, up to direction, to a curve of coprime type `(p, q)` on
the standard torus. The unknot is of type `(1, 0)` and so is a torus knot.
-/
def IsTorusKnot (L : Link) : Prop :=
  ∃ p q : ℤ, IsCoprime p q ∧ L.IsIsotopicUnoriented (torusLink p q)

end Link

/-- The torus knot of type `(p, q)` for coprime `p` and `q`.

-/
def torusKnot (p q : ℤ) (h : IsCoprime p q) : Knot :=
  ⟨Link.torusLink p q, Int.isCoprime_iff_gcd_eq_one.1 h⟩

end Canon
