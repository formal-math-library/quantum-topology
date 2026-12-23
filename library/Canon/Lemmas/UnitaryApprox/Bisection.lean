import Canon.Lemmas.UnitaryApprox.Algebraic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bisection for real algebraic numbers, on natural numbers

A positive real algebraic number `x` is approximated by bisection with natural-number
arithmetic only: additions, multiplications, comparisons and doubling, and no subtraction or
division. The state of the bisection is a pair `(L, D)` with `D` a power of two and
`L / D ≤ x ≤ (L + 2) / D`; one step tests the sign of an integer polynomial at the midpoint
`(L + 1) / D`, after clearing denominators, and doubles `D`.

* `UnitaryApprox.homEval`: the homogeneous evaluation `∑ c i * M ^ i * D ^ (d - i)`;
* `UnitaryApprox.bisectStep`, `UnitaryApprox.bisect`: one step and `N` steps of the bisection;
* `UnitaryApprox.bisect_snd`, `UnitaryApprox.bisect_fst_add_two_le`: the denominator after `N`
  steps and the bound on the size of the numerator;
* `UnitaryApprox.exists_dyadic_isolating_interval`: a positive real algebraic number is isolated
  by dyadic intervals of every small enough mesh;
* `UnitaryApprox.exists_bisect_of_isAlgebraic_of_pos`: the bisection encloses a positive real
  algebraic number;
* `UnitaryApprox.exists_bisect_of_isAlgebraic`: every real algebraic number is, up to a sign, the
  limit of the bisection, with the error `2 / 2 ^ (e + N)` after `N` steps.
-/

open Polynomial

namespace UnitaryApprox

/-- The homogeneous evaluation `∑ i ≤ d, c i * M ^ i * D ^ (d - i)` of the polynomial with the
coefficients `c 0, …, c d`: it is `D ^ d` times the value of the polynomial at `M / D`. -/
def homEval (c : ℕ → ℕ) (d M D : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), c i * M ^ i * D ^ (d - i)

/-- One step of the bisection on a state `(L, D)`, which stands for the interval from `L / D`
to `(L + 2) / D`: the sign of the polynomial with the coefficients `cp i - cn i` is tested at
the midpoint `(L + 1) / D`; if it is not positive the upper half is kept, else the lower half,
and the denominator is doubled. -/
def bisectStep (cp cn : ℕ → ℕ) (d : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (if homEval cp d (s.1 + 1) s.2 ≤ homEval cn d (s.1 + 1) s.2 then 2 * s.1 + 2 else 2 * s.1,
    2 * s.2)

/-- The state of the bisection after `N` steps from the interval from `α / 2 ^ e` to
`(α + 2) / 2 ^ e`. -/
def bisect (cp cn : ℕ → ℕ) (d α e N : ℕ) : ℕ × ℕ :=
  (bisectStep cp cn d)^[N] (α, 2 ^ e)

variable (cp cn : ℕ → ℕ) (d α e : ℕ)

/-- The bisection starts at `(α, 2 ^ e)`. -/
theorem bisect_zero : bisect cp cn d α e 0 = (α, 2 ^ e) :=
  rfl

/-- One more step of the bisection. -/
theorem bisect_succ (N : ℕ) :
    bisect cp cn d α e (N + 1) = bisectStep cp cn d (bisect cp cn d α e N) :=
  Function.iterate_succ_apply' _ _ _

/-- After `N` steps the denominator is `2 ^ (e + N)`. -/
theorem bisect_snd (N : ℕ) : (bisect cp cn d α e N).2 = 2 ^ (e + N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [bisect_succ]
    change 2 * (bisect cp cn d α e N).2 = 2 ^ (e + (N + 1))
    rw [ih, ← add_assoc, pow_succ, mul_comm]

/-- The numerator after `N` steps is at most `(α + 2) * 2 ^ N`. -/
theorem bisect_fst_add_two_le (N : ℕ) :
    (bisect cp cn d α e N).1 + 2 ≤ (α + 2) * 2 ^ N := by
  induction N with
  | zero => simp [bisect_zero]
  | succ N ih =>
    have e1 : (α + 2) * 2 ^ (N + 1) = 2 * ((α + 2) * 2 ^ N) := by ring
    rw [bisect_succ, bisectStep, e1]
    dsimp only
    split_ifs <;> omega

variable {cp cn d}

/-- The homogeneous evaluations of the positive and of the negative parts of the coefficients of
an integer polynomial `P` of degree at most `d` differ by `D ^ d * P (M / D)`. -/
theorem homEval_sub_homEval (P : ℤ[X]) (hd : P.natDegree ≤ d)
    (hcp : ∀ i, cp i = (P.coeff i).toNat) (hcn : ∀ i, cn i = (-P.coeff i).toNat) (M : ℕ)
    {D : ℕ} (hD : D ≠ 0) :
    (homEval cp d M D : ℝ) - (homEval cn d M D : ℝ) =
      (D : ℝ) ^ d * aeval ((M : ℝ) / (D : ℝ)) P := by
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hcoef : ∀ i, ((cp i : ℕ) : ℝ) - ((cn i : ℕ) : ℝ) = ((P.coeff i : ℤ) : ℝ) := fun i => by
    rw [hcp, hcn]
    have := Int.toNat_sub_toNat_neg (P.coeff i)
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
  have hev : aeval ((M : ℝ) / (D : ℝ)) P =
      ∑ i ∈ Finset.range (d + 1), ((P.coeff i : ℤ) : ℝ) * ((M : ℝ) / (D : ℝ)) ^ i := by
    rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℤ ℝ) (Nat.lt_succ_of_le hd)]
    rfl
  rw [hev, Finset.mul_sum, homEval, homEval, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (D : ℝ) ^ d = (D : ℝ) ^ (d - i) * (D : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  push_cast
  rw [← hcoef i, hpow, div_pow]
  field_simp

/-- The test of one bisection step is the sign test of the polynomial at the midpoint: the
comparison of the two homogeneous evaluations holds exactly when `P ((L + 1) / D) ≤ 0`. -/
theorem homEval_le_homEval_iff (P : ℤ[X]) (hd : P.natDegree ≤ d)
    (hcp : ∀ i, cp i = (P.coeff i).toNat) (hcn : ∀ i, cn i = (-P.coeff i).toNat) (M : ℕ)
    {D : ℕ} (hD : D ≠ 0) :
    homEval cp d M D ≤ homEval cn d M D ↔ aeval ((M : ℝ) / (D : ℝ)) P ≤ 0 := by
  have hpos : (0 : ℝ) < (D : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)) d
  rw [← Nat.cast_le (α := ℝ), ← sub_nonpos, homEval_sub_homEval P hd hcp hcn M hD,
    ← not_lt, ← not_lt (a := (0 : ℝ)), mul_pos_iff_of_pos_left hpos]

/-- One bisection step keeps the enclosure: if the state `(L, D)` gives an interval from `L / D`
to `(L + 2) / D` which contains `x` and lies in an interval from `lo` to `hi` on which the sign of
`P y` is the sign of `y - x`, then so does the next state. -/
theorem bisectStep_enclosure (P : ℤ[X]) (hd : P.natDegree ≤ d)
    (hcp : ∀ i, cp i = (P.coeff i).toNat) (hcn : ∀ i, cn i = (-P.coeff i).toNat) {x lo hi : ℝ}
    (hsign : ∀ y : ℝ, lo ≤ y → y ≤ hi → SignType.sign (aeval y P) = SignType.sign (y - x))
    {s : ℕ × ℕ} (hD : s.2 ≠ 0) (hlo : lo ≤ (s.1 : ℝ) / (s.2 : ℝ))
    (hhi : ((s.1 : ℝ) + 2) / (s.2 : ℝ) ≤ hi) (h1 : (s.1 : ℝ) / (s.2 : ℝ) ≤ x)
    (h2 : x ≤ ((s.1 : ℝ) + 2) / (s.2 : ℝ)) :
    lo ≤ ((bisectStep cp cn d s).1 : ℝ) / ((bisectStep cp cn d s).2 : ℝ) ∧
      (((bisectStep cp cn d s).1 : ℝ) + 2) / ((bisectStep cp cn d s).2 : ℝ) ≤ hi ∧
      ((bisectStep cp cn d s).1 : ℝ) / ((bisectStep cp cn d s).2 : ℝ) ≤ x ∧
      x ≤ (((bisectStep cp cn d s).1 : ℝ) + 2) / ((bisectStep cp cn d s).2 : ℝ) := by
  obtain ⟨L, D⟩ := s
  dsimp only at hD hlo hhi h1 h2
  have hD0 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  set y : ℝ := ((L : ℝ) + 1) / (D : ℝ) with hy
  have hyl : (L : ℝ) / (D : ℝ) ≤ y := by
    rw [hy]
    gcongr
    linarith
  have hyu : y ≤ ((L : ℝ) + 2) / (D : ℝ) := by
    rw [hy]
    gcongr
    linarith
  have htest : homEval cp d (L + 1) D ≤ homEval cn d (L + 1) D ↔ y ≤ x := by
    rw [homEval_le_homEval_iff P hd hcp hcn (L + 1) hD]
    have hs := hsign y (hlo.trans hyl) (hyu.trans hhi)
    have hcast : (((L + 1 : ℕ) : ℝ)) / (D : ℝ) = y := by
      rw [hy]
      push_cast
      rfl
    rw [hcast, ← sub_nonpos (a := y), ← sign_nonpos_iff, ← sign_nonpos_iff (a := y - x), hs]
  have e1 : ((2 * L + 2 : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ) = y := by
    rw [hy]
    push_cast
    field_simp
  have e2 : (((2 * L + 2 : ℕ) : ℝ) + 2) / ((2 * D : ℕ) : ℝ) = ((L : ℝ) + 2) / (D : ℝ) := by
    push_cast
    field_simp
    ring
  have e3 : ((2 * L : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ) = (L : ℝ) / (D : ℝ) := by
    push_cast
    field_simp
  have e4 : (((2 * L : ℕ) : ℝ) + 2) / ((2 * D : ℕ) : ℝ) = y := by
    rw [hy]
    push_cast
    field_simp
  unfold bisectStep
  dsimp only
  split_ifs with h
  · rw [e1, e2]
    exact ⟨hlo.trans hyl, hhi, htest.mp h, h2⟩
  · rw [e3, e4]
    exact ⟨hlo, hyu.trans hhi, h1, (not_le.mp (mt htest.mpr h)).le⟩

/-- The bisection keeps the enclosure: if the starting interval from `α / 2 ^ e` to
`(α + 2) / 2 ^ e` contains `x` and the sign of `P y` is the sign of `y - x` on it, then after
`N` steps the interval from `L / 2 ^ (e + N)` to `(L + 2) / 2 ^ (e + N)` contains `x`. -/
theorem bisect_enclosure (P : ℤ[X]) (hd : P.natDegree ≤ d)
    (hcp : ∀ i, cp i = (P.coeff i).toNat) (hcn : ∀ i, cn i = (-P.coeff i).toNat) {x : ℝ}
    (hsign : ∀ y : ℝ, (α : ℝ) / 2 ^ e ≤ y → y ≤ ((α : ℝ) + 2) / 2 ^ e →
      SignType.sign (aeval y P) = SignType.sign (y - x))
    (h1 : (α : ℝ) / 2 ^ e ≤ x) (h2 : x ≤ ((α : ℝ) + 2) / 2 ^ e) (N : ℕ) :
    ((bisect cp cn d α e N).1 : ℝ) / 2 ^ (e + N) ≤ x ∧
      x ≤ (((bisect cp cn d α e N).1 : ℝ) + 2) / 2 ^ (e + N) := by
  have key : ∀ N, (α : ℝ) / 2 ^ e ≤
        ((bisect cp cn d α e N).1 : ℝ) / ((bisect cp cn d α e N).2 : ℝ) ∧
      (((bisect cp cn d α e N).1 : ℝ) + 2) / ((bisect cp cn d α e N).2 : ℝ) ≤
        ((α : ℝ) + 2) / 2 ^ e ∧
      ((bisect cp cn d α e N).1 : ℝ) / ((bisect cp cn d α e N).2 : ℝ) ≤ x ∧
      x ≤ (((bisect cp cn d α e N).1 : ℝ) + 2) / ((bisect cp cn d α e N).2 : ℝ) := by
    intro N
    induction N with
    | zero =>
      rw [bisect_zero]
      push_cast
      exact ⟨le_rfl, le_rfl, h1, h2⟩
    | succ N ih =>
      rw [bisect_succ]
      have hD : (bisect cp cn d α e N).2 ≠ 0 := by
        rw [bisect_snd]
        positivity
      exact bisectStep_enclosure P hd hcp hcn hsign hD ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  have h := key N
  rw [bisect_snd] at h
  push_cast at h
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- A positive real algebraic number `x` is isolated by dyadic intervals of every small enough
mesh: there are an integer polynomial `P` and an exponent `e₀` such that for every `e ≥ e₀` some
natural number `α` has `α / 2 ^ e < x ≤ (α + 1) / 2 ^ e`, and on the interval from `α / 2 ^ e` to
`(α + 2) / 2 ^ e` the sign of `P y` is the sign of `y - x`. -/
theorem exists_dyadic_isolating_interval {x : ℝ} (hx : IsAlgebraic ℤ x) (h0 : 0 < x) :
    ∃ (P : ℤ[X]) (e₀ : ℕ), ∀ e, e₀ ≤ e → ∃ α : ℕ, (α : ℝ) / 2 ^ e < x ∧
      x ≤ ((α : ℝ) + 1) / 2 ^ e ∧ ∀ y : ℝ, (α : ℝ) / 2 ^ e ≤ y → y ≤ ((α : ℝ) + 2) / 2 ^ e →
        SignType.sign (aeval y P) = SignType.sign (y - x) := by
  obtain ⟨P, a, b, ha, hb, hsign⟩ := exists_isolating_interval hx
  set δ : ℝ := min (x - (a : ℝ)) ((b : ℝ) - x) with hδ
  have hδ0 : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  obtain ⟨e₀, he₀⟩ := pow_unbounded_of_one_lt (2 / δ) (one_lt_two (α := ℝ))
  refine ⟨P, e₀, fun e he => ?_⟩
  have hpow : (0 : ℝ) < 2 ^ e := by positivity
  have hmesh : 2 / (2 : ℝ) ^ e < δ := by
    have h1 : (2 : ℝ) ^ e₀ ≤ 2 ^ e := pow_le_pow_right₀ one_le_two he
    rw [div_lt_iff₀ hpow]
    rw [div_lt_iff₀ hδ0] at he₀
    nlinarith
  have hxe : 0 < x * 2 ^ e := mul_pos h0 hpow
  have hk1 : 1 ≤ ⌈x * 2 ^ e⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hxe).ne'
  have hk2 : (⌈x * 2 ^ e⌉₊ : ℝ) < x * 2 ^ e + 1 := Nat.ceil_lt_add_one hxe.le
  have hk3 : x * 2 ^ e ≤ (⌈x * 2 ^ e⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨⌈x * 2 ^ e⌉₊ - 1, ?_, ?_, fun y hy1 hy2 => hsign y ?_ ?_⟩
  all_goals rw [Nat.cast_sub hk1, Nat.cast_one] at *
  · rw [div_lt_iff₀ hpow]
    linarith
  · rw [le_div_iff₀ hpow]
    linarith
  · have h1 : x - 2 / 2 ^ e ≤ ((⌈x * 2 ^ e⌉₊ : ℝ) - 1) / 2 ^ e := by
      rw [le_div_iff₀ hpow, sub_mul, div_mul_cancel₀ _ hpow.ne']
      linarith
    have h2 : δ ≤ x - (a : ℝ) := min_le_left _ _
    linarith
  · have h1 : ((⌈x * 2 ^ e⌉₊ : ℝ) - 1 + 2) / 2 ^ e ≤ x + 2 / 2 ^ e := by
      rw [div_le_iff₀ hpow, add_mul, div_mul_cancel₀ _ hpow.ne']
      linarith
    have h2 : δ ≤ (b : ℝ) - x := min_le_right _ _
    linarith

/-- Bisection encloses a positive real algebraic number `x`: there are coefficient functions
`cp`, `cn`, a degree `d` and an exponent `e₀` such that for every `e ≥ e₀` and a suitable start
`α`, after any number `N` of steps the numerator `L` of the bisection satisfies
`L / 2 ^ (e + N) ≤ x ≤ (L + 2) / 2 ^ (e + N)`. -/
theorem exists_bisect_of_isAlgebraic_of_pos {x : ℝ} (hx : IsAlgebraic ℤ x) (h0 : 0 < x) :
    ∃ (cp cn : ℕ → ℕ) (d e₀ : ℕ), ∀ e, e₀ ≤ e → ∃ α : ℕ, ∀ N : ℕ,
      ((bisect cp cn d α e N).1 : ℝ) / 2 ^ (e + N) ≤ x ∧
        x ≤ (((bisect cp cn d α e N).1 : ℝ) + 2) / 2 ^ (e + N) := by
  obtain ⟨P, e₀, h⟩ := exists_dyadic_isolating_interval hx h0
  refine ⟨fun i => (P.coeff i).toNat, fun i => (-P.coeff i).toNat, P.natDegree, e₀,
    fun e he => ?_⟩
  obtain ⟨α, h1, h2, hsign⟩ := h e he
  refine ⟨α, fun N => bisect_enclosure (α := α) (e := e) P le_rfl (fun _ => rfl) (fun _ => rfl)
    hsign h1.le (h2.trans ?_) N⟩
  gcongr
  linarith

/-- Every real algebraic number `x` is approximated by bisection up to a sign: there are a sign
`σ`, coefficient functions `cp`, `cn`, a degree `d` and an exponent `e₀` such that for every
`e ≥ e₀` and a suitable start `α`, after `N` steps the numerator `L` of the bisection satisfies
`|x - σ L / 2 ^ (e + N)| ≤ 2 / 2 ^ (e + N)`. -/
theorem exists_bisect_of_isAlgebraic {x : ℝ} (hx : IsAlgebraic ℤ x) :
    ∃ (σ : SignType) (cp cn : ℕ → ℕ) (d e₀ : ℕ), ∀ e, e₀ ≤ e → ∃ α : ℕ, ∀ N : ℕ,
      |x - (σ : ℝ) * ((bisect cp cn d α e N).1 : ℝ) / 2 ^ (e + N)| ≤ 2 / 2 ^ (e + N) := by
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨cp, cn, d, e₀, H⟩ := exists_bisect_of_isAlgebraic_of_pos hx.neg (neg_pos.mpr h)
    refine ⟨-1, cp, cn, d, e₀, fun e he => ?_⟩
    obtain ⟨α, hα⟩ := H e he
    refine ⟨α, fun N => ?_⟩
    obtain ⟨h1, h2⟩ := hα N
    have hpos : (0 : ℝ) ≤ 2 / 2 ^ (e + N) := by positivity
    rw [add_div] at h2
    rw [abs_le]
    simp only [SignType.coe_neg, SignType.coe_one, neg_mul, one_mul, neg_div, sub_neg_eq_add]
    constructor <;> linarith
  · subst h
    refine ⟨0, fun _ => 0, fun _ => 0, 0, 0, fun e _ => ⟨0, fun N => ?_⟩⟩
    simp only [SignType.coe_zero, zero_mul, zero_div, sub_zero, abs_zero]
    positivity
  · obtain ⟨cp, cn, d, e₀, H⟩ := exists_bisect_of_isAlgebraic_of_pos hx h
    refine ⟨1, cp, cn, d, e₀, fun e he => ?_⟩
    obtain ⟨α, hα⟩ := H e he
    refine ⟨α, fun N => ?_⟩
    obtain ⟨h1, h2⟩ := hα N
    have hpos : (0 : ℝ) ≤ 2 / 2 ^ (e + N) := by positivity
    rw [add_div] at h2
    rw [abs_le]
    simp only [SignType.coe_one, one_mul]
    constructor <;> linarith

end UnitaryApprox
