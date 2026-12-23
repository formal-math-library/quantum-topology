/-
The Kirby colour of the weight modules of the unrolled quantum group of `sl(2)`: circles coloured
by the modules `V_γ` around a strand, and their sums weighted by the modified dimensions.
-/
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple
import Canon.Lemmas.CGP.Scalars
import Canon.CGP.ModifiedDim
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The Kirby colour of the unrolled quantum group of `sl(2)`

At `q = exp (π i / r)`, `r ≥ 2`, let `r' = r` for odd `r` and `r' = r / 2` for even `r`, let
`V_γ` be the module of dimension `r` and highest weight `γ + r - 1`, and let
`d(γ) = CGP.modifiedDim r γ`.  For `γ` not an integer the *Kirby colour* of the degree of `V_γ`
is the formal sum `∑_{l < r'} d(γ + 2 l) V_(γ + 2 l)`.  This file proves the two identities that
make the weight modules a relative modular category: the Kirby colour drawn as a circle around
`V_α ⊗ (V_β)^*`, `β = α + 2 k`, acts as zero for `0 < |k| < r'`, and for `β = α` as
`r² r' / d(α)` times the evaluation on the other side followed by the coevaluation.

The proof is by computation.

* A circle coloured `V_γ` around a strand acts on a vector `w` of weight `λ` of any weight
  module as `∑_{n < r} a_n(γ, λ) F ^ n E ^ n w` (`encircle_typicalModule_apply`), with explicit
  coefficients `a_n(γ, λ) = hopfCoeff r γ λ n`.
* For `n ≤ r - 2` and an integer `λ` the sum of `d(γ + 2 l) a_n(γ + 2 l, λ)` over a full period
  `l < r` vanishes: after a shift of the inner summation index it is a sum of
  `{γ + 2 l} p(q ^ (γ + 2 l) + q ^ (-(γ + 2 l)))` for a polynomial `p` of degree at most
  `r - 2`, and such sums vanish (`CGP.sum_qBrace_mul_eval`).  For even `r` and even `λ` the
  summand has period `r / 2` in `l`.
* `d(γ) a_(r-1)(γ, λ) = {1} ^ (2 (r - 1)) q ^ (γ λ)`, so the Kirby colour acts on vectors of
  weight `2 s` as a multiple of `F ^ (r - 1) E ^ (r - 1)`, the multiple being
  `r' {1} ^ (2 (r - 1))` for `s = 0` and `0` when `r'` does not divide `s`
  (`sum_modifiedDim_smul_encircle_apply`).
* The vector `v_0 ⊗ v_0^*` generates `V_α ⊗ (V_β)^*` and has weight `α - β`, so a morphism out of
  `V_α ⊗ (V_β)^*` is determined by its value on it
  (`typicalModule_tensor_rightDual_hom_ext`), and `F ^ (r - 1) E ^ (r - 1) (v_0 ⊗ v_0^*)` is an
  explicit multiple of the coevaluation element for `α = β`
  (`hom_eq_smul_twistedEvaluation_comp_coevaluation`).

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.sum_modifiedDim_smul_encircle`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.sum_modifiedDim_smul_encircle_eq_zero`: the two Kirby
  colour identities.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace CGP

open Complex

/-! ### Sums of powers of `q` -/

/-- `q ^ x = 1` exactly when `x` is an integer multiple of `2 r`. -/
theorem QPow.eq_one_iff {r : ℕ} (hr : r ≠ 0) (x : ℂ) : qPow r x = 1 ↔ ∃ n : ℤ, x = n * (2 * r) := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold qPow
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : (Real.pi : ℂ) * I * x = (Real.pi : ℂ) * I * (n * (2 * r)) := by
      rw [div_eq_iff hr'] at hn
      rw [hn]
      ring
    exact mul_left_cancel₀ (mul_ne_zero hpi Complex.I_ne_zero) h1
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    field_simp

/-- The sum of the powers `q ^ (2 l t)`, `l < r`, vanishes when the integer `t` is not a
multiple of `r`. -/
theorem sum_qPow_two_mul_mul {r : ℕ} (hr : r ≠ 0) {t : ℤ} (ht : ¬ (r : ℤ) ∣ t) :
    ∑ l ∈ Finset.range r, qPow r (2 * l * t) = 0 := by
  have hw : qPow r (2 * t) ≠ 1 := by
    rw [Ne, QPow.eq_one_iff hr]
    rintro ⟨n, hn⟩
    apply ht
    refine ⟨n, ?_⟩
    have h2 : ((t : ℤ) : ℂ) = ((r * n : ℤ) : ℂ) := by
      push_cast
      have h3 : (2 : ℂ) * t = 2 * (r * n) := by rw [hn]; ring
      exact mul_left_cancel₀ two_ne_zero h3
    exact_mod_cast h2
  have h1 : ∀ l ∈ Finset.range r, qPow r (2 * l * t) = qPow r (2 * t) ^ l := by
    intro l _
    rw [← QPow.natCast_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl h1]
  have h := geom_sum_mul (qPow r (2 * t)) r
  have e : qPow r (2 * t) ^ r = 1 := by
    rw [← QPow.natCast_mul, QPow.eq_one_iff hr]
    exact ⟨t, by ring⟩
  rw [e, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hw)

/-- For an integer `s` and a natural number `e` with `|s| + e < r` the sum over `l < r` of
`(z_l ^ s - z_l ^ (-s)) (z_l + z_l⁻¹) ^ e`, `z_l = q ^ (γ + 2 l)`, vanishes. -/
theorem sum_qPow_sub_mul_pow {r : ℕ} (hr : r ≠ 0) (γ : ℂ) (e : ℕ) (s : ℤ)
    (h : s.natAbs + e < r) :
    ∑ l ∈ Finset.range r, (qPow r (s * (γ + 2 * l)) - qPow r (-(s * (γ + 2 * l)))) *
      (qPow r (γ + 2 * l) + qPow r (-(γ + 2 * l))) ^ e = 0 := by
  induction e generalizing s with
  | zero =>
    simp only [pow_zero, mul_one]
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    have hdvd : ∀ t : ℤ, t.natAbs = s.natAbs → ¬ (r : ℤ) ∣ t := by
      intro t ht hd
      have h1 := Int.natAbs_dvd_natAbs.mpr hd
      rw [Int.natAbs_natCast, ht] at h1
      have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hs) h1
      omega
    rw [Finset.sum_sub_distrib]
    have e1 : ∀ l ∈ Finset.range r, qPow r (s * (γ + 2 * l)) =
        qPow r (s * γ) * qPow r (2 * l * s) := by
      intro l _
      rw [← QPow.add]
      congr 1
      ring
    have e2 : ∀ l ∈ Finset.range r, qPow r (-(s * (γ + 2 * l))) =
        qPow r (-(s * γ)) * qPow r (2 * l * (-s : ℤ)) := by
      intro l _
      rw [← QPow.add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_qPow_two_mul_mul hr (hdvd s rfl), sum_qPow_two_mul_mul hr (hdvd (-s) (Int.natAbs_neg s)),
      mul_zero, mul_zero, sub_zero]
  | succ e ih =>
    have h1 := ih (s + 1) (by omega)
    have h2 := ih (s - 1) (by omega)
    have key : ∀ l ∈ Finset.range r,
        (qPow r (s * (γ + 2 * l)) - qPow r (-(s * (γ + 2 * l)))) *
          (qPow r (γ + 2 * l) + qPow r (-(γ + 2 * l))) ^ (e + 1) =
        (qPow r ((s + 1 : ℤ) * (γ + 2 * l)) - qPow r (-((s + 1 : ℤ) * (γ + 2 * l)))) *
            (qPow r (γ + 2 * l) + qPow r (-(γ + 2 * l))) ^ e +
          (qPow r ((s - 1 : ℤ) * (γ + 2 * l)) - qPow r (-((s - 1 : ℤ) * (γ + 2 * l)))) *
            (qPow r (γ + 2 * l) + qPow r (-(γ + 2 * l))) ^ e := by
      intro l _
      have a1 : qPow r ((s + 1 : ℤ) * (γ + 2 * l)) =
          qPow r (s * (γ + 2 * l)) * qPow r (γ + 2 * l) := by
        rw [← QPow.add]; congr 1; push_cast; ring
      have a2 : qPow r (-((s + 1 : ℤ) * (γ + 2 * l))) =
          qPow r (-(s * (γ + 2 * l))) * qPow r (-(γ + 2 * l)) := by
        rw [← QPow.add]; congr 1; push_cast; ring
      have a3 : qPow r ((s - 1 : ℤ) * (γ + 2 * l)) =
          qPow r (s * (γ + 2 * l)) * qPow r (-(γ + 2 * l)) := by
        rw [← QPow.add]; congr 1; push_cast; ring
      have a4 : qPow r (-((s - 1 : ℤ) * (γ + 2 * l))) =
          qPow r (-(s * (γ + 2 * l))) * qPow r (γ + 2 * l) := by
        rw [← QPow.add]; congr 1; push_cast; ring
      rw [a1, a2, a3, a4, pow_succ]
      ring
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, h1, h2, add_zero]

/-- For a polynomial `p` of degree at most `r - 2` the sum over `l < r` of
`{γ + 2 l} p (q ^ (γ + 2 l) + q ^ (-(γ + 2 l)))` vanishes. -/
theorem sum_qBrace_mul_eval {r : ℕ} (hr : r ≠ 0) (γ : ℂ) (p : Polynomial ℂ)
    (hp : p.natDegree + 2 ≤ r) :
    ∑ l ∈ Finset.range r, qBrace r (γ + 2 * l) *
      p.eval (qPow r (γ + 2 * l) + qPow r (-(γ + 2 * l))) = 0 := by
  simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h := sum_qPow_sub_mul_pow hr γ i 1 (by simp; omega)
  have e : ∀ l ∈ Finset.range r, qBrace r (γ + 2 * l) *
      (p.coeff i * (qPow r (γ + 2 * l) + qPow r (-(γ + 2 * l))) ^ i) =
      p.coeff i * ((qPow r (((1 : ℤ) : ℂ) * (γ + 2 * l)) -
        qPow r (-(((1 : ℤ) : ℂ) * (γ + 2 * l)))) *
        (qPow r (γ + 2 * l) + qPow r (-(γ + 2 * l))) ^ i) := by
    intro l _
    unfold qBrace
    rw [Int.cast_one, one_mul]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, h, mul_zero]

/-- A sum over a full period of a periodic function does not change under a shift. -/
theorem sum_range_add_eq_of_periodic {r : ℕ} (f : ℕ → ℂ) (hf : ∀ j, f (j + r) = f j) (l : ℕ) :
    ∑ j ∈ Finset.range r, f (j + l) = ∑ j ∈ Finset.range r, f j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun j => f (j + l)) r
    have h2 := Finset.sum_range_succ' (fun j => f (j + l)) r
    simp only [zero_add] at h2
    have h3 : ∀ j ∈ Finset.range r, f (j + 1 + l) = f (j + (l + 1)) := by
      intro j _
      congr 1
      ring
    rw [Finset.sum_congr rfl h3] at h2
    have h4 : f (r + l) = f l := by rw [add_comm, hf]
    rw [h4] at h1
    exact add_right_cancel (h2.symm.trans h1)

/-- `{x - r} = - {x}` for `r ≥ 1`. -/
theorem qBrace_sub_cast_self {r : ℕ} (hr : r ≠ 0) (x : ℂ) : qBrace r (x - r) = -qBrace r x := by
  have h := qBrace_add_cast_self (x - r) hr
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

/-- The key vanishing behind the Kirby colour: for `n ≤ r - 2` and an integer `y`,
`∑_{l < r} {γ + 2 l} ∑_{j < r} q ^ ((γ + 2 l + r - 1 - 2 j) y) ∏_{i < n} {j + i + 1}
{γ + 2 l + r - (j + i + 1)} = 0`. -/
theorem sum_qBrace_mul_sum_qPow_mul_prod {r : ℕ} (hr : r ≠ 0) (γ : ℂ) {n : ℕ} (hn : n + 2 ≤ r)
    (y : ℤ) :
    ∑ l ∈ Finset.range r, qBrace r (γ + 2 * l) *
      ∑ j ∈ Finset.range r, qPow r ((γ + 2 * l + r - 1 - 2 * j) * y) *
        ∏ i ∈ Finset.range n, (qBrace r ((j + i + 1 : ℕ) : ℂ) *
          qBrace r (γ + 2 * l + r - ((j + i + 1 : ℕ) : ℂ))) = 0 := by
  -- the inner summand is periodic in `j`
  have hper : ∀ (l j : ℕ), qPow r ((γ + 2 * l + r - 1 - 2 * ((j + r : ℕ) : ℂ)) * y) *
        ∏ i ∈ Finset.range n, (qBrace r ((j + r + i + 1 : ℕ) : ℂ) *
          qBrace r (γ + 2 * l + r - ((j + r + i + 1 : ℕ) : ℂ))) =
      qPow r ((γ + 2 * l + r - 1 - 2 * (j : ℂ)) * y) *
        ∏ i ∈ Finset.range n, (qBrace r ((j + i + 1 : ℕ) : ℂ) *
          qBrace r (γ + 2 * l + r - ((j + i + 1 : ℕ) : ℂ))) := by
    intro l j
    have e1 : qPow r ((γ + 2 * l + r - 1 - 2 * ((j + r : ℕ) : ℂ)) * y) =
        qPow r ((γ + 2 * l + r - 1 - 2 * (j : ℂ)) * y) := by
      have h1 : qPow r (((-y : ℤ) : ℂ) * (2 * r)) = 1 := (QPow.eq_one_iff hr _).mpr ⟨-y, rfl⟩
      rw [show (γ + 2 * l + r - 1 - 2 * ((j + r : ℕ) : ℂ)) * y =
        (γ + 2 * l + r - 1 - 2 * (j : ℂ)) * y + ((-y : ℤ) : ℂ) * (2 * r) by push_cast; ring,
        QPow.add, h1, mul_one]
    rw [e1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e2 : qBrace r ((j + r + i + 1 : ℕ) : ℂ) = -qBrace r ((j + i + 1 : ℕ) : ℂ) := by
      rw [← qBrace_add_cast_self _ hr]
      congr 1
      push_cast
      ring
    have e3 : qBrace r (γ + 2 * l + r - ((j + r + i + 1 : ℕ) : ℂ)) =
        -qBrace r (γ + 2 * l + r - ((j + i + 1 : ℕ) : ℂ)) := by
      rw [← qBrace_sub_cast_self hr]
      congr 1
      push_cast
      ring
    rw [e2, e3, neg_mul_neg]
  -- shift `j` by `l`
  have hshift : ∀ l ∈ Finset.range r, qBrace r (γ + 2 * l) *
      ∑ j ∈ Finset.range r, qPow r ((γ + 2 * l + r - 1 - 2 * j) * y) *
        ∏ i ∈ Finset.range n, (qBrace r ((j + i + 1 : ℕ) : ℂ) *
          qBrace r (γ + 2 * l + r - ((j + i + 1 : ℕ) : ℂ))) =
      ∑ j ∈ Finset.range r, qPow r ((γ + r - 1 - 2 * j) * y) * (-1) ^ n *
        (qBrace r (γ + 2 * l) * (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C
          (qPow r (2 * j - γ + 2 * (i + 1)) + qPow r (-(2 * j - γ + 2 * (i + 1)))))).eval
            (qPow r (γ + 2 * l) + qPow r (-(γ + 2 * l)))) := by
    intro l _
    rw [← sum_range_add_eq_of_periodic (fun j => qPow r ((γ + 2 * l + r - 1 - 2 * (j : ℂ)) * y) *
        ∏ i ∈ Finset.range n, (qBrace r ((j + i + 1 : ℕ) : ℂ) *
          qBrace r (γ + 2 * l + r - ((j + i + 1 : ℕ) : ℂ)))) (hper l) l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : qPow r ((γ + 2 * l + r - 1 - 2 * ((j + l : ℕ) : ℂ)) * y) =
        qPow r ((γ + r - 1 - 2 * (j : ℂ)) * y) := by
      congr 1
      push_cast
      ring
    have e2 : ∀ i ∈ Finset.range n, qBrace r ((j + l + i + 1 : ℕ) : ℂ) *
        qBrace r (γ + 2 * l + r - ((j + l + i + 1 : ℕ) : ℂ)) =
        -(Polynomial.X - Polynomial.C
          (qPow r (2 * j - γ + 2 * (i + 1)) + qPow r (-(2 * j - γ + 2 * (i + 1))))).eval
            (qPow r (γ + 2 * l) + qPow r (-(γ + 2 * l))) := by
      intro i _
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have h1 : qBrace r (γ + 2 * l + r - ((j + l + i + 1 : ℕ) : ℂ)) =
          -qBrace r (γ + 2 * l - ((j + l + i + 1 : ℕ) : ℂ)) := by
        rw [← qBrace_add_cast_self _ hr]
        congr 1
        ring
      rw [h1]
      unfold qBrace
      have a1 : qPow r ((j + l + i + 1 : ℕ) : ℂ) * qPow r (γ + 2 * l - ((j + l + i + 1 : ℕ) : ℂ)) =
          qPow r (γ + 2 * l) := by
        rw [← QPow.add]; congr 1; ring
      have a2 : qPow r ((j + l + i + 1 : ℕ) : ℂ) *
          qPow r (-(γ + 2 * l - ((j + l + i + 1 : ℕ) : ℂ))) =
          qPow r (2 * j - γ + 2 * (i + 1)) := by
        rw [← QPow.add]; congr 1; push_cast; ring
      have a3 : qPow r (-((j + l + i + 1 : ℕ) : ℂ)) *
          qPow r (γ + 2 * l - ((j + l + i + 1 : ℕ) : ℂ)) =
          qPow r (-(2 * j - γ + 2 * (i + 1))) := by
        rw [← QPow.add]; congr 1; push_cast; ring
      have a4 : qPow r (-((j + l + i + 1 : ℕ) : ℂ)) *
          qPow r (-(γ + 2 * l - ((j + l + i + 1 : ℕ) : ℂ))) =
          qPow r (-(γ + 2 * l)) := by
        rw [← QPow.add]; congr 1; ring
      linear_combination -a1 + a2 + a3 - a4
    rw [e1, Finset.prod_congr rfl e2, Finset.prod_neg, Finset.card_range, Polynomial.eval_prod]
    ring
  rw [Finset.sum_congr rfl hshift, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, sum_qBrace_mul_eval hr γ _ (by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
    exact hn), mul_zero]

end CGP

namespace QuantumGroup

namespace UnrolledSl2

/-! ### Powers of the generators on the modules `V_γ` -/

section HighestWeight

variable {r N : ℕ} {lam : ℂ}

/-- The components of `F ^ n w` in a highest weight representation: `(F ^ n w)_i = w_(i-n)`. -/
theorem highestWeightRep_F_pow_apply (h : hwCoeff r lam N = 0) (n : ℕ) (w : Fin N → ℂ)
    (i : Fin N) :
    ((highestWeightRep r N lam h).ρ F ^ n) w i =
      if n ≤ (i : ℕ) then w ⟨i - n, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0 := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    by_cases h1 : n + 1 ≤ (i : ℕ)
    · rw [if_pos h1, if_pos (by omega), highestWeightRep_F_apply,
        if_pos (show 0 < (i : ℕ) - n by omega)]
      congr 1
    · rw [if_neg h1]
      by_cases h2 : n ≤ (i : ℕ)
      · rw [if_pos h2, highestWeightRep_F_apply, if_neg (show ¬ 0 < (i : ℕ) - n by omega)]
      · rw [if_neg h2]

/-- The components of `E ^ m w` in a highest weight representation:
`(E ^ m w)_i = c_(i+1) ⋯ c_(i+m) w_(i+m)`. -/
theorem highestWeightRep_E_pow_apply (h : hwCoeff r lam N = 0) (m : ℕ) (w : Fin N → ℂ)
    (i : Fin N) :
    ((highestWeightRep r N lam h).ρ E ^ m) w i =
      if hm : (i : ℕ) + m < N then
        (∏ t ∈ Finset.range m, hwCoeff r lam ((i : ℕ) + t + 1)) * w ⟨i + m, hm⟩ else 0 := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    by_cases h1 : (i : ℕ) + (m + 1) < N
    · rw [dif_pos h1, dif_pos (by omega), highestWeightRep_E_apply,
        dif_pos (show (i : ℕ) + m + 1 < N by omega), Finset.prod_range_succ]
      have e : (⟨(i : ℕ) + m + 1, by omega⟩ : Fin N) = ⟨i + (m + 1), h1⟩ := rfl
      rw [e]
      ring
    · rw [dif_neg h1]
      by_cases h2 : (i : ℕ) + m < N
      · rw [dif_pos h2, highestWeightRep_E_apply,
          dif_neg (show ¬ (i : ℕ) + m + 1 < N by omega), mul_zero]
      · rw [dif_neg h2]

/-- The components of `K⁻¹ ^ a w` in a highest weight representation. -/
theorem highestWeightRep_Kinv_pow_apply (h : hwCoeff r lam N = 0) (a : ℕ) (w : Fin N → ℂ)
    (i : Fin N) :
    ((highestWeightRep r N lam h).ρ Kinv ^ a) w i =
      CGP.qPow r (-((lam - 2 * (i : ℕ)) * a)) * w i := by
  induction a with
  | zero => simp [CGP.QPow.zero]
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, highestWeightRep_Kinv_apply, ih, ← mul_assoc,
      ← CGP.QPow.add]
    congr 2
    push_cast
    ring

/-- In the module `V_γ` of dimension `r`, the `j`-th coordinate of `K ^ (-a) E ^ m F ^ n v_j` is
`q ^ (-(γ + r - 1 - 2 j) a) c_(j+1) ⋯ c_(j+n)` for `m = n` and vanishes otherwise. -/
theorem typicalModule_Kinv_pow_E_pow_F_pow_single_apply (γ : ℂ) (j : Fin r) (a m n : ℕ) :
    (((typicalModule r γ).obj.ρ Kinv ^ a) (((typicalModule r γ).obj.ρ E ^ m)
        (((typicalModule r γ).obj.ρ F ^ n) (Pi.single j 1)))) j =
      if m = n then CGP.qPow r (-((γ + r - 1 - 2 * (j : ℕ)) * a)) *
        ∏ t ∈ Finset.range n, hwCoeff r (γ + r - 1) ((j : ℕ) + t + 1) else 0 := by
  have hc := hwCoeff_cast_self r (γ + r - 1)
  change ((highestWeightRep r r (γ + r - 1) hc).ρ Kinv ^ a)
    (((highestWeightRep r r (γ + r - 1) hc).ρ E ^ m)
      (((highestWeightRep r r (γ + r - 1) hc).ρ F ^ n) (Pi.single j 1))) j = _
  rw [highestWeightRep_Kinv_pow_apply, highestWeightRep_E_pow_apply]
  have hj := j.2
  by_cases h1 : (j : ℕ) + m < r
  · rw [dif_pos h1, highestWeightRep_F_pow_apply]
    by_cases h2 : m = n
    · subst h2
      rw [if_pos rfl, if_pos (show m ≤ (j : ℕ) + m by omega)]
      have e : (⟨(j : ℕ) + m - m, by omega⟩ : Fin r) = j := by
        apply Fin.ext
        show (j : ℕ) + m - m = j
        omega
      rw [e, Pi.single_eq_same, mul_one]
    · rw [if_neg h2]
      by_cases h3 : n ≤ (j : ℕ) + m
      · rw [if_pos h3]
        have hne : (⟨(j : ℕ) + m - n, by omega⟩ : Fin r) ≠ j := by
          intro h4
          have h5 : (j : ℕ) + m - n = j := congrArg Fin.val h4
          omega
        rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero]
      · rw [if_neg h3, mul_zero, mul_zero]
  · rw [dif_neg h1, mul_zero]
    by_cases h2 : m = n
    · subst h2
      rw [if_pos rfl]
      have hmem : r - 1 - (j : ℕ) ∈ Finset.range m := by
        rw [Finset.mem_range]
        omega
      have e : (j : ℕ) + (r - 1 - (j : ℕ)) + 1 = r := by omega
      rw [Finset.prod_eq_zero hmem (by rw [e]; exact hc), mul_zero]
    · rw [if_neg h2]

end HighestWeight

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-! ### A circle around a strand -/

/-- The coefficient of `F ^ n E ^ n` in the action of a circle coloured `V_γ` around a strand, on
a vector of weight `lam` of the strand:
`({1} ^ (2 n) / {n}!)² q ^ (n (n - 1)) q ^ (-n (lam + 2 n))
∑_{j < r} q ^ ((γ + r - 1 - 2 j) (lam + n + 1 - r)) c_(j+1) ⋯ c_(j+n)`,
where `c_i = {i}{γ + r - i} / {1}²`. -/
noncomputable def hopfCoeff (r : ℕ) (γ lam : ℂ) (n : ℕ) : ℂ :=
  rCoeff r n ^ 2 * CGP.qPow r (-(n * (lam + 2 * n))) *
    ∑ j ∈ Finset.range r, CGP.qPow r ((γ + r - 1 - 2 * j) * (lam + n + 1 - r)) *
      ∏ t ∈ Finset.range n, hwCoeff r (γ + r - 1) (j + t + 1)

/-- A circle coloured `V_γ` around a strand coloured by a weight module `W` acts on a vector `w`
of weight `lam` of `W` as `∑_{n < r} a_n F ^ n E ^ n w`, with the coefficients
`a_n = hopfCoeff r γ lam n`.  Here `θ` is any natural automorphism of the identity functor whose
components are inverse to the ribbon operator. -/
theorem encircle_typicalModule_apply (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (γ : ℂ) (W : WeightModuleB r) {lam : ℂ} {w : W.obj.V} (hw : W.obj.ρ H w = lam • w) :
    (ModifiedTrace.rightPartialTrace θ (typicalModule r γ)
      ((β_ W (typicalModule r γ)).hom ≫
        (β_ (typicalModule r γ) W).hom)).hom.1 w =
      ∑ n ∈ Finset.range r, hopfCoeff r γ lam n • (W.obj.ρ F ^ n) ((W.obj.ρ E ^ n) w) := by
  have hc := hwCoeff_cast_self r (γ + r - 1)
  have hcoord : ∀ j : Fin r, (Pi.basisFun ℂ (Fin r)).coord j = LinearMap.proj j := by
    intro j
    refine LinearMap.ext fun v => ?_
    rw [Module.Basis.coord_apply, Pi.basisFun_repr, LinearMap.proj_apply]
  have key : ∀ j : Fin r, TensorProduct.rid ℂ W.obj.V
      (TensorProduct.map LinearMap.id
        ((Pi.basisFun ℂ (Fin r)).coord j ∘ₗ ((typicalModule r γ).obj.ρ Kinv ^ (r - 1)))
        (((β_ W (typicalModule r γ)).hom ≫ (β_ (typicalModule r γ) W).hom).hom.1
          (w ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin r)) j))) =
      ∑ n ∈ Finset.range r, (rCoeff r n ^ 2 * CGP.qPow r (-(n * (lam + 2 * n))) *
        (CGP.qPow r ((γ + r - 1 - 2 * (j : ℕ)) * (lam + n + 1 - r)) *
          ∏ t ∈ Finset.range n, hwCoeff r (γ + r - 1) ((j : ℕ) + t + 1))) •
        (W.obj.ρ F ^ n) ((W.obj.ρ E ^ n) w) := by
    intro j
    have hv : (typicalModule r γ).obj.ρ H (Pi.single j 1) =
        (γ + r - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) := highestWeightRep_H_single hc j
    have h1 : ((β_ W (typicalModule r γ)).hom ≫ (β_ (typicalModule r γ) W).hom).hom.1
          (w ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin r)) j) =
        (β_ (typicalModule r γ) W).hom.hom.1
          ((β_ W (typicalModule r γ)).hom.hom.1 (w ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ))) := by
      rw [Pi.basisFun_apply]
      rfl
    rw [h1, braiding_apply_tmul hw hv, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_smul, braiding_apply_tmul (H_apply_F_pow hv n) (H_apply_E_pow hw n), map_smul,
      map_smul, map_sum, map_sum, Finset.sum_eq_single n]
    · rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, hcoord, LinearMap.proj_apply,
        typicalModule_Kinv_pow_E_pow_F_pow_single_apply, if_pos rfl, smul_smul, smul_smul]
      congr 1
      have hr1 : ((r - 1 : ℕ) : ℂ) = r - 1 := by
        rw [Nat.cast_sub (NeZero.one_le)]
        simp
      have e : CGP.qPow r ((lam + 2 * n) * (γ + r - 1 - 2 * (j : ℕ) - 2 * n) / 2) *
          (CGP.qPow r ((γ + r - 1 - 2 * (j : ℕ) - 2 * n + 2 * n) * (lam + 2 * n - 2 * n) / 2) *
            CGP.qPow r (-((γ + r - 1 - 2 * (j : ℕ)) * ((r - 1 : ℕ) : ℂ)))) =
          CGP.qPow r (-(n * (lam + 2 * n))) *
            CGP.qPow r ((γ + r - 1 - 2 * (j : ℕ)) * (lam + n + 1 - r)) := by
        rw [← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add, hr1]
        apply CGP.QPow.congr
        ring
      linear_combination (rCoeff r n ^ 2 *
        ∏ t ∈ Finset.range n, hwCoeff r (γ + r - 1) ((j : ℕ) + t + 1)) * e
    · intro m _ hm
      rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, hcoord, LinearMap.proj_apply,
        typicalModule_Kinv_pow_E_pow_F_pow_single_apply, if_neg hm, zero_smul, smul_zero]
    · intro h
      exact absurd hn h
  rw [rightPartialTrace_hom_val_apply_of_ribbonSum θ hθ (typicalModule r γ)
    (Pi.basisFun ℂ (Fin r)), Finset.sum_congr rfl fun j _ => key j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  unfold hopfCoeff
  rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun j => CGP.qPow r ((γ + r - 1 - 2 * j) * (lam + n + 1 - r)) *
      ∏ t ∈ Finset.range n, hwCoeff r (γ + r - 1) (j + t + 1)) r]

/-! ### Sums of the coefficients over a Kirby colour -/

/-- `d(α) c_1 ⋯ c_(r-1) = (-1) ^ (r - 1) ({r - 1}!)² / {1} ^ (2 (r - 1))` for `α` not an integer,
where `c_i = {i}{α + r - i} / {1}²`. -/
theorem modifiedDim_mul_prod_hwCoeff_eq {α : ℂ} (hα : ∀ a : ℤ, α ≠ a) :
    CGP.modifiedDim r α * ∏ t ∈ Finset.range (r - 1), hwCoeff r (α + r - 1) (t + 1) =
      (-1) ^ (r - 1) * CGP.qBraceFactorial r (r - 1) ^ 2 / CGP.qBrace r 1 ^ (2 * (r - 1)) := by
  have hr : r ≠ 0 := NeZero.ne r
  have hne : ∀ t ∈ Finset.range (r - 1),
      CGP.qBrace r (α + r - ((t + 1 : ℕ) : ℂ)) ≠ 0 := by
    intro t ht
    rw [Ne, CGP.QBrace.eq_zero_iff hr]
    rintro ⟨n, hn⟩
    refine hα (n * r - r + (t + 1 : ℕ)) ?_
    push_cast at hn ⊢
    linear_combination hn
  unfold CGP.modifiedDim CGP.qBraceFactorial
  rw [CGP.prod_Icc_one_eq_prod_range, CGP.prod_Icc_one_eq_prod_range, mul_assoc,
    ← Finset.prod_mul_distrib, mul_div_assoc, pow_two, ← Finset.prod_mul_distrib, pow_mul,
    show (CGP.qBrace r 1 ^ 2) ^ (r - 1) = ∏ _x ∈ Finset.range (r - 1), CGP.qBrace r 1 ^ 2 by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  have h1 := hne t ht
  unfold hwCoeff
  rw [show α + (r : ℂ) - 1 + 1 - ((t + 1 : ℕ) : ℂ) = α + r - ((t + 1 : ℕ) : ℂ) by ring]
  field_simp

/-- `d(γ) a_(r-1)(γ, lam) = {1}^(2(r-1)) q^(γ lam)`. -/
theorem modifiedDim_mul_hopfCoeff_pred (hr2 : 2 ≤ r) {γ : ℂ} (hγ : ∀ a : ℤ, γ ≠ a) (lam : ℂ) :
    CGP.modifiedDim r γ * hopfCoeff r γ lam (r - 1) =
      CGP.qBrace r 1 ^ (2 * (r - 1)) * CGP.qPow r (γ * lam) := by
  have hr : r ≠ 0 := NeZero.ne r
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hc := hwCoeff_cast_self (R + 1) (γ + ((R + 1 : ℕ) : ℂ) - 1)
  -- the sum reduces to `j = 0`
  have hsum : ∑ j ∈ Finset.range (R + 1),
      CGP.qPow (R + 1) ((γ + ((R + 1 : ℕ) : ℂ) - 1 - 2 * j) * (lam + R + 1 - ((R + 1 : ℕ) : ℂ))) *
        ∏ t ∈ Finset.range R, hwCoeff (R + 1) (γ + ((R + 1 : ℕ) : ℂ) - 1) (j + t + 1) =
      CGP.qPow (R + 1) ((γ + R) * lam) *
        ∏ t ∈ Finset.range R, hwCoeff (R + 1) (γ + ((R + 1 : ℕ) : ℂ) - 1) (t + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add]
      congr 2
      push_cast
      ring
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      have hmem : R - j ∈ Finset.range R := by
        rw [Finset.mem_range]
        omega
      have e : j + (R - j) + 1 = R + 1 := by omega
      rw [Finset.prod_eq_zero hmem (by rw [e]; exact hc), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos R)) h
  have hne1 : CGP.qBrace (R + 1) 1 ≠ 0 := CGP.QBrace.one_ne_zero (by omega)
  have hprod := modifiedDim_mul_prod_hwCoeff_eq (r := R + 1) hγ
  simp only [Nat.add_sub_cancel] at hprod
  have hF : CGP.qBraceFactorial (R + 1) R ≠ 0 := CGP.QBraceFactorial.ne_zero (Nat.lt_succ_self R)
  have hq : CGP.qPow (R + 1) ((R : ℂ) * ((R + 1 : ℕ) : ℂ)) = (-1) ^ R := by
    rw [CGP.QPow.natCast_mul, CGP.qPow_cast_self hr]
  have hE : CGP.qPow (R + 1) ((R : ℂ) * ((R : ℂ) - 1) / 2) ^ 2 *
      CGP.qPow (R + 1) (-((R : ℂ) * (lam + 2 * (R : ℂ)))) * CGP.qPow (R + 1) ((γ + R) * lam) =
      (-1) ^ R * CGP.qPow (R + 1) (γ * lam) := by
    have h1 : CGP.qPow (R + 1) ((R : ℂ) * ((R : ℂ) - 1) / 2) ^ 2 *
        CGP.qPow (R + 1) (-((R : ℂ) * (lam + 2 * (R : ℂ)))) * CGP.qPow (R + 1) ((γ + R) * lam) *
        CGP.qPow (R + 1) ((R : ℂ) * ((R + 1 : ℕ) : ℂ)) = CGP.qPow (R + 1) (γ * lam) := by
      rw [pow_two, ← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add]
      apply CGP.QPow.congr
      push_cast
      ring
    have h2 : (-1 : ℂ) ^ R * (-1) ^ R = 1 := by
      rw [← mul_pow]
      simp
    rw [hq] at h1
    linear_combination ((-1) ^ R) * h1 - (CGP.qPow (R + 1) ((R : ℂ) * ((R : ℂ) - 1) / 2) ^ 2 *
      CGP.qPow (R + 1) (-((R : ℂ) * (lam + 2 * (R : ℂ)))) * CGP.qPow (R + 1) ((γ + R) * lam)) * h2
  have h2 : (-1 : ℂ) ^ R * (-1) ^ R = 1 := by
    rw [← mul_pow]
    simp
  unfold hopfCoeff
  rw [hsum]
  unfold rCoeff
  have key : CGP.modifiedDim (R + 1) γ *
      ((CGP.qBrace (R + 1) 1 ^ (2 * R) / CGP.qBraceFactorial (R + 1) R *
        CGP.qPow (R + 1) ((R : ℂ) * ((R : ℂ) - 1) / 2)) ^ 2 *
        CGP.qPow (R + 1) (-((R : ℂ) * (lam + 2 * (R : ℂ)))) *
        (CGP.qPow (R + 1) ((γ + R) * lam) *
          ∏ t ∈ Finset.range R, hwCoeff (R + 1) (γ + ((R + 1 : ℕ) : ℂ) - 1) (t + 1))) =
      (CGP.modifiedDim (R + 1) γ *
        ∏ t ∈ Finset.range R, hwCoeff (R + 1) (γ + ((R + 1 : ℕ) : ℂ) - 1) (t + 1)) *
      (CGP.qBrace (R + 1) 1 ^ (2 * R) / CGP.qBraceFactorial (R + 1) R) ^ 2 *
      (CGP.qPow (R + 1) ((R : ℂ) * ((R : ℂ) - 1) / 2) ^ 2 *
        CGP.qPow (R + 1) (-((R : ℂ) * (lam + 2 * (R : ℂ)))) *
        CGP.qPow (R + 1) ((γ + R) * lam)) := by
    ring
  rw [key, hprod, hE]
  field_simp
  linear_combination (CGP.qPow (R + 1) (γ * lam)) * h2

/-- Replacing `γ` by `γ + r`, for even `r` and an even weight `2 s`, changes the sign of the
coefficients `a_n(γ, 2 s)`. -/
theorem hopfCoeff_add_cast_self (he : Even r) (γ : ℂ) (s : ℤ) (n : ℕ) :
    hopfCoeff r (γ + r) (2 * s) n = -hopfCoeff r γ (2 * s) n := by
  have hr : r ≠ 0 := NeZero.ne r
  obtain ⟨m, hm⟩ := he
  have h1 : ∀ i : ℕ, hwCoeff r (γ + r + r - 1) i = -hwCoeff r (γ + r - 1) i := by
    intro i
    unfold hwCoeff
    rw [show γ + r + r - 1 + 1 - (i : ℂ) = (γ + r - 1 + 1 - i) + r by ring,
      CGP.qBrace_add_cast_self _ hr]
    ring
  have h2 : ∀ j : ℕ, CGP.qPow r ((γ + r + r - 1 - 2 * j) * (2 * s + n + 1 - r)) =
      (-1) ^ (n + 1) * CGP.qPow r ((γ + r - 1 - 2 * j) * (2 * s + n + 1 - r)) := by
    intro j
    have e : (γ + r + r - 1 - 2 * j) * (2 * (s : ℂ) + n + 1 - r) =
        (γ + r - 1 - 2 * j) * (2 * s + n + 1 - r) +
          (((s - m : ℤ) : ℂ) * (2 * r) + ((n + 1 : ℕ) : ℂ) * r) := by
      have hm' : (r : ℂ) = m + m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) hm
      push_cast
      linear_combination (-(r : ℂ)) * hm'
    rw [e, CGP.QPow.add, CGP.QPow.add, (CGP.QPow.eq_one_iff hr _).mpr ⟨s - m, rfl⟩,
      CGP.QPow.natCast_mul, CGP.qPow_cast_self hr]
    ring
  have h3 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  have hsum : ∑ j ∈ Finset.range r,
      CGP.qPow r ((γ + r + r - 1 - 2 * j) * (2 * s + n + 1 - r)) *
        ∏ t ∈ Finset.range n, hwCoeff r (γ + r + r - 1) (j + t + 1) =
      -∑ j ∈ Finset.range r, CGP.qPow r ((γ + r - 1 - 2 * j) * (2 * s + n + 1 - r)) *
        ∏ t ∈ Finset.range n, hwCoeff r (γ + r - 1) (j + t + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2, Finset.prod_congr rfl fun t _ => h1 (j + t + 1), Finset.prod_neg, Finset.card_range]
    linear_combination (-(CGP.qPow r ((γ + r - 1 - 2 * j) * (2 * s + n + 1 - r)) *
      ∏ t ∈ Finset.range n, hwCoeff r (γ + r - 1) (j + t + 1))) * h3
  unfold hopfCoeff
  rw [hsum, mul_neg]

/-- The sum over a full period `l < r` of `d(γ + 2 l) a_n(γ + 2 l, lam)` vanishes for
`n ≤ r - 2`, an integer weight `lam` and `γ` not an integer. -/
theorem sum_range_modifiedDim_mul_hopfCoeff {γ : ℂ} (hγ : ∀ a : ℤ, γ ≠ a) {n : ℕ}
    (hn : n + 2 ≤ r) (lam : ℤ) :
    ∑ l ∈ Finset.range r, CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) lam n = 0 := by
  have hr : r ≠ 0 := NeZero.ne r
  have hterm : ∀ l ∈ Finset.range r,
      CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) lam n =
        ((-1) ^ (r - 1) * r / CGP.qBrace r (r * γ) * rCoeff r n ^ 2 *
          CGP.qPow r (-(n * (lam + 2 * n))) / CGP.qBrace r 1 ^ (2 * n)) *
        (CGP.qBrace r (γ + 2 * l) *
          ∑ j ∈ Finset.range r, CGP.qPow r ((γ + 2 * l + r - 1 - 2 * j) *
              ((lam + n + 1 - r : ℤ) : ℂ)) *
            ∏ i ∈ Finset.range n, (CGP.qBrace r ((j + i + 1 : ℕ) : ℂ) *
              CGP.qBrace r (γ + 2 * l + r - ((j + i + 1 : ℕ) : ℂ)))) := by
    intro l _
    have hγl : ∀ a : ℤ, γ + 2 * l ≠ a := by
      intro a h
      exact hγ (a - 2 * l) (by push_cast; linear_combination h)
    have hd : CGP.modifiedDim r (γ + 2 * l) =
        (-1) ^ (r - 1) * r * CGP.qBrace r (γ + 2 * l) / CGP.qBrace r (r * γ) := by
      have h1 : CGP.modifiedDim r (γ + 2 * l) = _ := CGP.ModifiedDim.eq_of_not_int hr hγl
      rw [h1]
      congr 1
      unfold CGP.qBrace
      rw [show (r : ℂ) * (γ + 2 * l) = r * γ + ((l : ℤ) : ℂ) * (2 * r) by push_cast; ring,
        show -((r : ℂ) * γ + ((l : ℤ) : ℂ) * (2 * r)) = -(r * γ) + ((-l : ℤ) : ℂ) * (2 * r) by
          push_cast; ring,
        CGP.QPow.add, CGP.QPow.add, (CGP.QPow.eq_one_iff hr _).mpr ⟨l, rfl⟩,
        (CGP.QPow.eq_one_iff hr _).mpr ⟨-l, rfl⟩, mul_one, mul_one]
    have hin : ∀ j : ℕ, ∏ t ∈ Finset.range n, hwCoeff r (γ + 2 * l + r - 1) (j + t + 1) =
        (∏ i ∈ Finset.range n, (CGP.qBrace r ((j + i + 1 : ℕ) : ℂ) *
          CGP.qBrace r (γ + 2 * l + r - ((j + i + 1 : ℕ) : ℂ)))) / CGP.qBrace r 1 ^ (2 * n) := by
      intro j
      unfold hwCoeff
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      congr 2
      ring
    unfold hopfCoeff
    rw [hd, Finset.sum_congr rfl fun j _ => by rw [hin j]]
    simp only [mul_div_assoc', ← Finset.sum_div]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    CGP.sum_qBrace_mul_sum_qPow_mul_prod hr γ hn, mul_zero]

/-- The sum over `l < r'` of `d(γ + 2 l) a_n(γ + 2 l, 2 s)` vanishes for `n ≤ r - 2` and `γ` not
an integer, where `r' = r` for odd `r` and `r' = r / 2` for even `r`. -/
theorem sum_modifiedDim_mul_hopfCoeff_eq_zero {m : ℕ} (hm : m = if Even r then r / 2 else r)
    {γ : ℂ} (hγ : ∀ a : ℤ, γ ≠ a) {n : ℕ} (hn : n + 2 ≤ r) (s : ℤ) :
    ∑ l ∈ Finset.range m,
      CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) (2 * s) n = 0 := by
  have hr : r ≠ 0 := NeZero.ne r
  have hfull := sum_range_modifiedDim_mul_hopfCoeff hγ hn (2 * s)
  push_cast at hfull
  by_cases he : Even r
  · rw [if_pos he] at hm
    obtain ⟨k, hk⟩ := he
    have hmk : m = k := by omega
    subst hmk
    have hshift : ∀ l : ℕ, CGP.modifiedDim r (γ + 2 * ((m + l : ℕ) : ℂ)) *
        hopfCoeff r (γ + 2 * ((m + l : ℕ) : ℂ)) (2 * s) n =
        CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) (2 * s) n := by
      intro l
      have e : γ + 2 * ((m + l : ℕ) : ℂ) = γ + 2 * l + r := by
        have hk' : (r : ℂ) = m + m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) hk
        push_cast
        linear_combination -hk'
      have hd : CGP.modifiedDim r (γ + 2 * l + r) =
          (-1) ^ (r - 1) * CGP.modifiedDim r (γ + 2 * l) := CGP.ModifiedDim.add_cast_self hr _
      have hodd : Odd (r - 1) := ⟨m - 1, by omega⟩
      rw [e, hopfCoeff_add_cast_self ⟨m, hk⟩, hd, hodd.neg_one_pow]
      ring
    rw [show Finset.range r = Finset.range (m + m) by rw [hk], Finset.sum_range_add,
      Finset.sum_congr rfl fun l _ => hshift l] at hfull
    linear_combination hfull / 2
  · rw [if_neg he] at hm
    subst hm
    exact hfull

/-- The sum of the powers `q ^ (4 l s)` over `l < r'` vanishes when the integer `s` is not a
multiple of `r'`, where `r' = r` for odd `r` and `r' = r / 2` for even `r`. -/
theorem sum_qPow_four_mul_mul {m : ℕ} (hm : m = if Even r then r / 2 else r) {s : ℤ}
    (hs : ¬ (m : ℤ) ∣ s) : ∑ l ∈ Finset.range m, CGP.qPow r (4 * l * s) = 0 := by
  have hr : r ≠ 0 := NeZero.ne r
  have hw : CGP.qPow r (4 * s) ≠ 1 := by
    rw [Ne, CGP.QPow.eq_one_iff hr]
    rintro ⟨n, hn⟩
    have h2 : (2 : ℤ) * s = n * r := by
      have h3 : ((2 * s : ℤ) : ℂ) = ((n * r : ℤ) : ℂ) := by
        push_cast
        linear_combination hn / 2
      exact_mod_cast h3
    apply hs
    by_cases he : Even r
    · rw [if_pos he] at hm
      obtain ⟨k, hk⟩ := he
      have hmk : m = k := by omega
      subst hmk
      refine ⟨n, ?_⟩
      have h4 : (2 : ℤ) * s = 2 * (m * n) := by
        rw [h2, hk]
        push_cast
        ring
      exact mul_left_cancel₀ two_ne_zero h4
    · rw [if_neg he] at hm
      subst hm
      have hodd : Odd m := Nat.not_even_iff_odd.mp he
      have hcop : IsCoprime (m : ℤ) 2 := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨1, -k, by rw [hk]; push_cast; ring⟩
      exact hcop.dvd_of_dvd_mul_left ⟨n, by rw [h2]; ring⟩
  have h1 : ∀ l ∈ Finset.range m, CGP.qPow r (4 * l * s) = CGP.qPow r (4 * s) ^ l := by
    intro l _
    rw [← CGP.QPow.natCast_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl h1]
  have h := geom_sum_mul (CGP.qPow r (4 * s)) m
  have e : CGP.qPow r (4 * s) ^ m = 1 := by
    rw [← CGP.QPow.natCast_mul, CGP.QPow.eq_one_iff hr]
    by_cases he : Even r
    · rw [if_pos he] at hm
      obtain ⟨k, hk⟩ := he
      have hmk : m = k := by omega
      subst hmk
      refine ⟨s, ?_⟩
      rw [hk]
      push_cast
      ring
    · rw [if_neg he] at hm
      subst hm
      exact ⟨2 * s, by push_cast; ring⟩
  rw [e, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hw)

/-- The coefficient of `F ^ (r - 1) E ^ (r - 1)` in the Kirby colour on vectors of weight `2 s`:
the sum over `l < r'` of `d(γ + 2 l) a_(r-1)(γ + 2 l, 2 s)` vanishes when `s` is not a multiple
of `r'`. -/
theorem sum_modifiedDim_mul_hopfCoeff_pred_eq_zero (hr2 : 2 ≤ r) {m : ℕ}
    (hm : m = if Even r then r / 2 else r) {γ : ℂ} (hγ : ∀ a : ℤ, γ ≠ a) {s : ℤ}
    (hs : ¬ (m : ℤ) ∣ s) :
    ∑ l ∈ Finset.range m,
      CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) (2 * s) (r - 1) = 0 := by
  have hterm : ∀ l ∈ Finset.range m,
      CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) (2 * s) (r - 1) =
        (CGP.qBrace r 1 ^ (2 * (r - 1)) * CGP.qPow r (γ * (2 * s))) * CGP.qPow r (4 * l * s) := by
    intro l _
    have hγl : ∀ a : ℤ, γ + 2 * l ≠ a := by
      intro a h
      exact hγ (a - 2 * l) (by push_cast; linear_combination h)
    rw [modifiedDim_mul_hopfCoeff_pred hr2 hγl, mul_assoc, ← CGP.QPow.add]
    congr 2
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_qPow_four_mul_mul hm hs, mul_zero]

/-- The coefficient of `F ^ (r - 1) E ^ (r - 1)` in the Kirby colour on vectors of weight `0`:
the sum over `l < m` of `d(γ + 2 l) a_(r-1)(γ + 2 l, 0)` is `m {1} ^ (2 (r - 1))`. -/
theorem sum_modifiedDim_mul_hopfCoeff_pred_zero (hr2 : 2 ≤ r) (m : ℕ) {γ : ℂ}
    (hγ : ∀ a : ℤ, γ ≠ a) :
    ∑ l ∈ Finset.range m,
      CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) 0 (r - 1) =
        m * CGP.qBrace r 1 ^ (2 * (r - 1)) := by
  have hterm : ∀ l ∈ Finset.range m,
      CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) 0 (r - 1) =
        CGP.qBrace r 1 ^ (2 * (r - 1)) := by
    intro l _
    have hγl : ∀ a : ℤ, γ + 2 * l ≠ a := by
      intro a h
      exact hγ (a - 2 * l) (by push_cast; linear_combination h)
    rw [modifiedDim_mul_hopfCoeff_pred hr2 hγl, mul_zero, CGP.QPow.zero, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The Kirby colour on a vector `w` of even weight `2 s` of a weight module: the sum over
`l < r'` of `d(γ + 2 l)` times the circle coloured `V_(γ + 2 l)` acts on `w` as a multiple of
`F ^ (r - 1) E ^ (r - 1)`. -/
theorem sum_modifiedDim_smul_encircle_apply (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    {m : ℕ} (hm : m = if Even r then r / 2 else r) {γ : ℂ} (hγ : ∀ a : ℤ, γ ≠ a)
    (W : WeightModuleB r) {s : ℤ} {w : W.obj.V} (hw : W.obj.ρ H w = (2 * (s : ℂ)) • w) :
    ∑ l ∈ Finset.range m, CGP.modifiedDim r (γ + 2 * l) •
        (ModifiedTrace.rightPartialTrace θ (typicalModule r (γ + 2 * l))
          ((β_ W (typicalModule r (γ + 2 * l))).hom ≫
            (β_ (typicalModule r (γ + 2 * l)) W).hom)).hom.1 w =
      (∑ l ∈ Finset.range m,
        CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) (2 * s) (r - 1)) •
        (W.obj.ρ F ^ (r - 1)) ((W.obj.ρ E ^ (r - 1)) w) := by
  have h1 : ∀ l ∈ Finset.range m, CGP.modifiedDim r (γ + 2 * l) •
      (ModifiedTrace.rightPartialTrace θ (typicalModule r (γ + 2 * l))
        ((β_ W (typicalModule r (γ + 2 * l))).hom ≫
          (β_ (typicalModule r (γ + 2 * l)) W).hom)).hom.1 w =
      ∑ n ∈ Finset.range r, (CGP.modifiedDim r (γ + 2 * l) * hopfCoeff r (γ + 2 * l) (2 * s) n) •
        (W.obj.ρ F ^ n) ((W.obj.ρ E ^ n) w) := by
    intro l _
    rw [encircle_typicalModule_apply θ hθ _ W hw, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single (r - 1)]
  · intro n hn hne
    rw [Finset.mem_range] at hn
    rw [sum_modifiedDim_mul_hopfCoeff_eq_zero hm hγ (by omega) s, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.sub_lt (NeZero.pos r) Nat.one_pos)) h

/-! ### The Kirby colour identities -/

/-- The second Kirby colour identity of the weight modules: for `γ` and `α` not integers and
`i ≠ j` below `r'` (`r' = r` for odd `r` and `r / 2` for even `r`), the sum over `l < r'` of
`d(γ + 2 l)` times the circle coloured `V_(γ + 2 l)` around `V_(α + 2 i) ⊗ (V_(α + 2 j))^*`
vanishes.  Here `θ` is any natural automorphism of the identity functor whose components are
inverse to the ribbon operator. -/
theorem sum_modifiedDim_smul_encircle_eq_zero (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (hr2 : 2 ≤ r) {m : ℕ} (hm : m = if Even r then r / 2 else r) {α γ : ℂ}
    (hα : ∀ a : ℤ, α ≠ a) (hγ : ∀ a : ℤ, γ ≠ a) {i j : ℕ} (hi : i < m) (hj : j < m)
    (hij : i ≠ j) :
    ∑ l : Fin m, CGP.modifiedDim r (γ + 2 * (l : ℕ)) •
      ModifiedTrace.rightPartialTrace θ (typicalModule r (γ + 2 * (l : ℕ)))
        ((β_ (typicalModule r (α + 2 * i) ⊗ (typicalModule r (α + 2 * j))ᘁ)
            (typicalModule r (γ + 2 * (l : ℕ)))).hom ≫
          (β_ (typicalModule r (γ + 2 * (l : ℕ)))
              (typicalModule r (α + 2 * i) ⊗ (typicalModule r (α + 2 * j))ᘁ)).hom) = 0 := by
  have hβ : ∀ a : ℤ, α + 2 * (j : ℂ) ≠ a := by
    intro a h
    exact hα (a - 2 * j) (by push_cast; linear_combination h)
  have hc := hwCoeff_cast_self r (α + 2 * i + r - 1)
  have hw : (typicalModule r (α + 2 * i) ⊗ (typicalModule r (α + 2 * j))ᘁ).obj.ρ H
      ((Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
        (LinearMap.proj ⟨0, NeZero.pos r⟩ : Module.Dual ℂ (Fin r → ℂ))) =
      (2 * (((i : ℤ) - j : ℤ) : ℂ)) • ((Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
        (LinearMap.proj ⟨0, NeZero.pos r⟩ : Module.Dual ℂ (Fin r → ℂ))) := by
    rw [H_apply_tmul (typicalModule r (α + 2 * i)) ((typicalModule r (α + 2 * j))ᘁ)
      (highestWeightRep_H_single hc ⟨0, NeZero.pos r⟩)
      (rightDual_typicalModule_H_proj (α + 2 * j) ⟨0, NeZero.pos r⟩)]
    congr 1
    push_cast
    ring
  have hs : ¬ (m : ℤ) ∣ ((i : ℤ) - j) := by
    intro hd
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  refine typicalModule_tensor_rightDual_hom_ext _ (Or.inl hβ) ?_
  rw [sum_hom_apply]
  have h1 := sum_modifiedDim_smul_encircle_apply θ hθ hm hγ
    (typicalModule r (α + 2 * i) ⊗ (typicalModule r (α + 2 * j))ᘁ) hw
  rw [sum_modifiedDim_mul_hopfCoeff_pred_eq_zero hr2 hm hγ hs, zero_smul,
    ← Fin.sum_univ_eq_sum_range (fun l => CGP.modifiedDim r (γ + 2 * (l : ℕ)) •
      (ModifiedTrace.rightPartialTrace θ (typicalModule r (γ + 2 * (l : ℕ)))
        ((β_ (typicalModule r (α + 2 * i) ⊗ (typicalModule r (α + 2 * j))ᘁ)
            (typicalModule r (γ + 2 * (l : ℕ)))).hom ≫
          (β_ (typicalModule r (γ + 2 * (l : ℕ)))
              (typicalModule r (α + 2 * i) ⊗ (typicalModule r (α + 2 * j))ᘁ)).hom)).hom.1
        ((Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
          (LinearMap.proj ⟨0, NeZero.pos r⟩ : Module.Dual ℂ (Fin r → ℂ)))) m] at h1
  exact h1

/-- The first Kirby colour identity of the weight modules: for `γ` and `α` not integers, the sum
over `l < r'` (`r' = r` for odd `r` and `r / 2` for even `r`) of `d(γ + 2 l)` times the circle
coloured `V_(γ + 2 l)` around `V_α ⊗ (V_α)^*` is `r² r' / d(α)` times the evaluation on the other
side followed by the coevaluation.  Here `θ` is any natural automorphism of the identity functor
whose components are inverse to the ribbon operator. -/
theorem sum_modifiedDim_smul_encircle (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (hr2 : 2 ≤ r) {m : ℕ} (hm : m = if Even r then r / 2 else r) {α γ : ℂ}
    (hα : ∀ a : ℤ, α ≠ a) (hγ : ∀ a : ℤ, γ ≠ a) :
    ∑ l : Fin m, CGP.modifiedDim r (γ + 2 * (l : ℕ)) •
      ModifiedTrace.rightPartialTrace θ (typicalModule r (γ + 2 * (l : ℕ)))
        ((β_ (typicalModule r α ⊗ (typicalModule r α)ᘁ) (typicalModule r (γ + 2 * (l : ℕ)))).hom ≫
          (β_ (typicalModule r (γ + 2 * (l : ℕ))) (typicalModule r α ⊗ (typicalModule r α)ᘁ)).hom) =
      ((r : ℂ) ^ 2 * m / CGP.modifiedDim r α) •
        (ModifiedTrace.twistedEvaluation θ (typicalModule r α) ≫
          η_ (typicalModule r α) (typicalModule r α)ᘁ) := by
  have hr : r ≠ 0 := NeZero.ne r
  have hc := hwCoeff_cast_self r (α + r - 1)
  have hv : (typicalModule r α).obj.ρ H (Pi.single ⟨0, NeZero.pos r⟩ 1) =
      (α + r - 1 - 2 * ((0 : ℕ) : ℂ)) • (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) :=
    highestWeightRep_H_single hc ⟨0, NeZero.pos r⟩
  have hw : (typicalModule r α ⊗ (typicalModule r α)ᘁ).obj.ρ H
      ((Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
        (LinearMap.proj ⟨0, NeZero.pos r⟩ : Module.Dual ℂ (Fin r → ℂ))) =
      (2 * ((0 : ℤ) : ℂ)) • ((Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
        (LinearMap.proj ⟨0, NeZero.pos r⟩ : Module.Dual ℂ (Fin r → ℂ))) := by
    rw [H_apply_tmul (typicalModule r α) ((typicalModule r α)ᘁ) hv
      (rightDual_typicalModule_H_proj α ⟨0, NeZero.pos r⟩)]
    congr 1
    push_cast
    ring
  have hd : CGP.modifiedDim r α ≠ 0 := CGP.ModifiedDim.ne_zero hr (Or.inl hα)
  have hb : CGP.qBrace r 1 ≠ 0 := CGP.QBrace.one_ne_zero (by omega)
  have h1 := sum_modifiedDim_smul_encircle_apply θ hθ hm hγ
    (typicalModule r α ⊗ (typicalModule r α)ᘁ) hw
  rw [show (2 : ℂ) * ((0 : ℤ) : ℂ) = 0 by simp,
    sum_modifiedDim_mul_hopfCoeff_pred_zero hr2 m hγ,
    ← Fin.sum_univ_eq_sum_range (fun l => CGP.modifiedDim r (γ + 2 * (l : ℕ)) •
      (ModifiedTrace.rightPartialTrace θ (typicalModule r (γ + 2 * (l : ℕ)))
        ((β_ (typicalModule r α ⊗ (typicalModule r α)ᘁ) (typicalModule r (γ + 2 * (l : ℕ)))).hom ≫
          (β_ (typicalModule r (γ + 2 * (l : ℕ)))
              (typicalModule r α ⊗ (typicalModule r α)ᘁ)).hom)).hom.1
        ((Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
          (LinearMap.proj ⟨0, NeZero.pos r⟩ : Module.Dual ℂ (Fin r → ℂ)))) m] at h1
  have hΦ : (∑ l : Fin m, CGP.modifiedDim r (γ + 2 * (l : ℕ)) •
      ModifiedTrace.rightPartialTrace θ (typicalModule r (γ + 2 * (l : ℕ)))
        ((β_ (typicalModule r α ⊗ (typicalModule r α)ᘁ) (typicalModule r (γ + 2 * (l : ℕ)))).hom ≫
          (β_ (typicalModule r (γ + 2 * (l : ℕ)))
              (typicalModule r α ⊗ (typicalModule r α)ᘁ)).hom)).hom.1
        ((Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
          (LinearMap.proj ⟨0, NeZero.pos r⟩ : Module.Dual ℂ (Fin r → ℂ))) =
      ((m : ℂ) * CGP.qBrace r 1 ^ (2 * (r - 1))) •
        ((typicalModule r α ⊗ (typicalModule r α)ᘁ).obj.ρ F ^ (r - 1))
          (((typicalModule r α ⊗ (typicalModule r α)ᘁ).obj.ρ E ^ (r - 1))
            ((Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
              (LinearMap.proj ⟨0, NeZero.pos r⟩ : Module.Dual ℂ (Fin r → ℂ)))) := by
    rw [sum_hom_apply]
    exact h1
  rw [hom_eq_smul_twistedEvaluation_comp_coevaluation θ hθ (Or.inl hα) _ _ hΦ]
  congr 1
  change _ / (CGP.qBrace r 1 ^ (2 * (r - 1)) * CGP.modifiedDim r α) = _
  field_simp

end WeightModuleB

end UnrolledSl2

end QuantumGroup
