/-
The numerical bound behind the finiteness of pivotal fusion categories of rank three.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A bound for the dimension from two Frobenius–Schur equations

Let `I` be three labels with positive dimensions `f`, and `J` labels (those of a centre) with
multiplicities `m z x`, weights `G z = ∑ m z x * f x > 0` and complex numbers `w z` of absolute
value one.  With `F = ∑ f²`, assume `∑ G m(·,x) = F f x`, `∑ G w m(·,one) = F`, and for
`x ≠ one` that `∑ G w m(·,x) = 0` and `‖∑ G w² m(·,x)‖ ≤ F`.  The first equation makes `w = 1`
on the labels over `one`.  If `P x` is the part of `F f x` carried by those labels, the other
two equations and `2 r² - 1 ≥ -4 r - 3` give `8 P x ≤ F (1 + 3 f x)`; Cauchy's inequality on
those labels gives a lower bound for `∑ f P` that is quadratic with a larger coefficient, so
`F ≤ 24`.

* `ModularData.card_le_card_of_mul_eq_sum`: a fusion rule has no more characters than labels.
* `ModularData.sum_le_twentyfour_of_twist_eqs`: the bound.
-/

open Finset

namespace ModularData

/-- The numerical core: twists `w` of absolute value one on labels `J`, multiplicities `m` and
positive weights `G`, with the first two indicator equations on three labels `I`, force the sum
`F` of the squares of the dimensions `f` to be at most `24`. -/
theorem sum_le_twentyfour_of_twist_eqs {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {m : J → I → ℕ} {one : I} {oneJ : J} {G : J → ℝ} {w : J → ℂ} {f : I → ℝ}
    {F : ℝ} (hG : ∀ z, G z = ∑ x, (m z x : ℝ) * f x) (hG0 : ∀ z, 0 < G z) (hG1 : G oneJ = 1)
    (hone : m oneJ one = 1) (hf1 : f one = 1) (hf0 : ∀ x, 0 ≤ f x) (hF : F = ∑ x, f x ^ 2)
    (hw : ∀ z, ‖w z‖ = 1)
    (hind : ∀ x, ∑ z, G z * m z x = F * f x)
    (hunit : ∑ z, (G z : ℂ) * w z * m z one = F)
    (hfirst : ∀ x, x ≠ one → ∑ z, (G z : ℂ) * w z * m z x = 0)
    (hsecond : ∀ x, x ≠ one → ‖∑ z, (G z : ℂ) * w z ^ 2 * m z x‖ ≤ F)
    (hthree : ∑ z, m z one ^ 2 = 3) (hI : Fintype.card I = 3) : F ≤ 24 := by
  -- the twists over the unit are trivial
  have hre1 : ∀ z, (w z).re ≤ 1 := fun z => (Complex.re_le_norm _).trans (hw z).le
  have hw1 : ∀ z, m z one ≠ 0 → w z = 1 := by
    have h0 : ∑ z, G z * m z one * (1 - (w z).re) = 0 := by
      have h1 := congrArg Complex.re hunit
      rw [Complex.re_sum, Complex.ofReal_re] at h1
      have h2 : ∀ z, ((G z : ℂ) * w z * m z one).re = G z * m z one * (w z).re := fun z => by
        simp [Complex.mul_re]; ring
      simp_rw [h2] at h1
      simp_rw [mul_sub, mul_one, sum_sub_distrib, h1, hind one, hf1, mul_one, sub_self]
    intro z hz
    have h3 := (sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg
      (mul_nonneg (hG0 z).le (Nat.cast_nonneg _)) (sub_nonneg.2 (hre1 z))).1 h0 z (mem_univ z)
    have hre : (w z).re = 1 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (mul_ne_zero (hG0 z).ne' (Nat.cast_ne_zero.2 hz))
      · linarith
    refine Complex.ext (by simpa using hre) ?_
    have := Complex.sq_norm (w z)
    rw [hw z, Complex.normSq_apply, hre] at this
    simp only [Complex.one_im]
    nlinarith
  -- the part over the unit
  set P : I → ℝ := fun x => ∑ z, if m z one = 0 then 0 else G z * m z x with hP
  have hPx : ∀ x, x ≠ one → 8 * P x ≤ F * (1 + 3 * f x) := by
    intro x hx
    have e1 : ∑ z, G z * m z x * (w z).re = 0 := by
      have h1 := congrArg Complex.re (hfirst x hx)
      rw [Complex.re_sum, Complex.zero_re] at h1
      refine (sum_congr rfl fun z _ => ?_).trans h1
      simp [Complex.mul_re]; ring
    have e2 : ∑ z, G z * m z x * (2 * (w z).re ^ 2 - 1) ≤ F := by
      refine le_trans (le_of_eq ?_) ((Complex.re_le_norm _).trans (hsecond x hx))
      rw [Complex.re_sum]
      refine sum_congr rfl fun z _ => ?_
      have hn := Complex.sq_norm (w z)
      rw [hw z, Complex.normSq_apply] at hn
      simp [pow_two, Complex.mul_re]
      linear_combination G z * (m z x : ℝ) * -hn
    have e3 : ∀ z, G z * m z x * (8 * (if m z one = 0 then (0 : ℝ) else 1) - 4 * (w z).re - 3)
        ≤ G z * m z x * (2 * (w z).re ^ 2 - 1) := fun z => by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hG0 z).le (Nat.cast_nonneg _))
      by_cases hz : m z one = 0
      · rw [if_pos hz]; nlinarith [sq_nonneg ((w z).re + 1)]
      · rw [if_neg hz, hw1 z hz]; norm_num
    have e4 := (sum_le_sum fun z (_ : z ∈ univ) => e3 z).trans e2
    have e5 : ∑ z, G z * m z x * (8 * (if m z one = 0 then (0 : ℝ) else 1) - 4 * (w z).re - 3)
        = 8 * P x - 4 * (∑ z, G z * m z x * (w z).re) - 3 * ∑ z, G z * m z x := by
      simp only [hP, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by split_ifs <;> ring
    rw [e5, e1, hind x] at e4
    linarith
  -- the squares over the unit
  have hsq : ∑ x ∈ univ.erase one, f x * P x = (∑ z, if m z one = 0 then 0 else G z ^ 2) - F := by
    rw [sum_erase_eq_sub (mem_univ one), hf1, one_mul]
    congr 1
    · simp only [hP, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : m z one = 0
      · simp [hz]
      · simp only [if_neg hz]
        rw [sq]
        nth_rw 3 [hG z]
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    · rw [← mul_one F, ← hf1, ← hind one]
      refine sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · simp [hz]
      · rfl
  -- Cauchy's inequality away from the unit of the centre
  have hcs : (F - 1) ^ 2 ≤ 2 * ((∑ z, if m z one = 0 then 0 else G z ^ 2) - 1) := by
    have hmem := mem_univ oneJ
    have h1 : F - 1 = ∑ z ∈ univ.erase oneJ, (if m z one = 0 then 0 else G z) * m z one := by
      have : ∑ z, (if m z one = 0 then 0 else G z) * m z one = F := by
        rw [← mul_one F, ← hf1, ← hind one]
        refine sum_congr rfl fun z _ => ?_
        split_ifs with hz
        · simp [hz]
        · rfl
      rw [sum_erase_eq_sub hmem, this, hone, hG1]; norm_num
    have h2 : ∑ z ∈ univ.erase oneJ, (m z one : ℝ) ^ 2 = 2 := by
      rw [sum_erase_eq_sub hmem, hone]
      have : (∑ z, (m z one : ℝ) ^ 2) = 3 := by exact_mod_cast hthree
      rw [this]; norm_num
    have h3 : ∑ z ∈ univ.erase oneJ, (if m z one = 0 then 0 else G z) ^ 2
        = (∑ z, if m z one = 0 then 0 else G z ^ 2) - 1 := by
      rw [sum_erase_eq_sub hmem]
      congr 1
      · exact sum_congr rfl fun z _ => by split_ifs <;> ring
      · rw [hone, if_neg one_ne_zero, hG1, one_pow]
    rw [h1]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    rw [h2, h3, mul_comm]
  -- the two bounds together
  have hb : ∑ x ∈ univ.erase one, f x * P x ≤ F / 8 * (13 / 4 * F) + F / 4 := by
    have hF0 : 0 ≤ F := hF ▸ sum_nonneg fun x _ => sq_nonneg (f x)
    calc ∑ x ∈ univ.erase one, f x * P x
        ≤ ∑ x ∈ univ.erase one, F / 8 * (13 / 4 * f x ^ 2 + 1) := sum_le_sum fun x hx => by
          have h1 : P x ≤ F / 8 * (1 + 3 * f x) := by linarith [hPx x (mem_erase.1 hx).1]
          refine (mul_le_mul_of_nonneg_left h1 (hf0 x)).trans ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          nlinarith [sq_nonneg (f x - 2)]
      _ = F / 8 * (13 / 4 * (F - 1) + 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_erase_eq_sub (mem_univ one), ← hF, hf1,
            one_pow, sum_const, card_erase_of_mem (mem_univ one), card_univ, hI]
          norm_num
      _ ≤ _ := by nlinarith
  have hF1 : 1 ≤ F := by
    rw [hF, ← one_pow (2 : ℕ), ← hf1]
    exact single_le_sum (fun x _ => sq_nonneg (f x)) (mem_univ one)
  nlinarith

/-- There are at most as many functions multiplicative for structure constants on `I`, taking
the value `1` at a fixed label, as there are labels: distinct ones are linearly independent. -/
theorem card_le_card_of_mul_eq_sum {I K ι : Type*} [Fintype I] [Field K] [Fintype ι]
    {N : I → I → I → ℕ} {one : I} (f : ι → I → K) (hinj : Function.Injective f)
    (hmul : ∀ i x y, f i x * f i y = ∑ z, (N x y z : K) * f i z) (hone : ∀ i, f i one = 1) :
    Fintype.card ι ≤ Fintype.card I := by
  classical
  have key : ∀ (s : Finset ι) (g : ι → K), (∀ x, ∑ i ∈ s, g i * f i x = 0) → ∀ i ∈ s, g i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro g hg
      have h2 : ∀ x y, ∑ i ∈ s, g i * (f i x - f a x) * f i y = 0 := fun x y => by
        have e1 : ∑ i ∈ insert a s, g i * (f i x * f i y) = 0 := by
          simp_rw [hmul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [← mul_zero (N x y z : K), ← hg z, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have e2 : ∑ i ∈ insert a s, g i * (f i x - f a x) * f i y = 0 := by
          have : ∑ i ∈ insert a s, g i * (f i x - f a x) * f i y
              = ∑ i ∈ insert a s, g i * (f i x * f i y)
                - f a x * ∑ i ∈ insert a s, g i * f i y := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, e1, hg y, mul_zero, sub_zero]
        rwa [Finset.sum_insert ha, sub_self, mul_zero, zero_mul, zero_add] at e2
      have hs : ∀ i ∈ s, g i = 0 := fun i hi => by
        obtain ⟨x, hx⟩ := Function.ne_iff.1 (hinj.ne (show i ≠ a from fun h => ha (h ▸ hi)))
        exact (mul_eq_zero.1 (ih (fun i => g i * (f i x - f a x)) (h2 x) i hi)).resolve_right
          (sub_ne_zero.2 hx)
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have h := hg one
        rwa [Finset.sum_insert ha, hone, mul_one,
          Finset.sum_eq_zero (fun j hj => by rw [hs j hj, zero_mul]), add_zero] at h
      · exact hs i hi
  have hli : LinearIndependent K f := linearIndependent_iff'.2 fun s g hg i hi =>
    key s g (fun x => by simpa using congrFun hg x) i hi
  simpa using hli.fintype_card_le_finrank

end ModularData
