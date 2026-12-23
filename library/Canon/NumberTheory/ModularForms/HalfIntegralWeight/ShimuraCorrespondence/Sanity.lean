import Canon.NumberTheory.ModularForms.HalfIntegralWeight.ShimuraCorrespondence
import Mathlib.NumberTheory.LSeries.Convolution

open Complex
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

namespace ModularForm

/-- An even number is coprime to no even number. -/
theorem not_coprime_of_even {n m : ℕ} (hn : Even n) (hm : 2 ∣ m) : ¬ Nat.Coprime n m := by
  intro hc
  have h2 : 2 ∣ Nat.gcd n m := Nat.dvd_gcd hn.two_dvd hm
  rw [Nat.Coprime.gcd_eq_one hc] at h2
  norm_num at h2

/-- `e^{2πinz} = qⁿ` for `q = e^{2πiz}` (Mathlib's `qParam 1`). -/
theorem cexp_eq_qParam_pow (n : ℕ) (z : ℍ) :
    cexp (2 * π * I * n * z) = Function.Periodic.qParam 1 (z : ℂ) ^ n := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The `q`-expansion coefficients of a function given by a convergent `q`-series whose cusp
function is analytic at `0` are the coefficients of that series (Mathlib's
`qExpansion_coeff_unique`, for bare functions). -/
theorem qExpansion_coeff_eq_of_hasSum {g : ℍ → ℂ} {a : ℕ → ℂ}
    (hg : AnalyticAt ℂ (cuspFunction 1 g) 0)
    (hsum : ∀ τ : ℍ, HasSum (fun m ↦ a m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (g τ))
    (m : ℕ) : (qExpansion 1 g).coeff m = a m := by
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos hg hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 g)
      (.ofScalars ℂ fun m ↦ (qExpansion 1 g).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using hg.hasFPowerSeriesAt
  simpa using
    (congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)).symm

/-- The cusp function of the zero function is analytic at `0`. -/
theorem analyticAt_cuspFunction_zeroFun : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
  have h : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simpa [cuspFunction, Function.Periodic.cuspFunction]
      using! (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
  rw [h]
  exact analyticAt_const

/-- The series `Σ χ₄(n) qⁿ` converges on `ℍ`. -/
theorem summable_chi4_qParam (τ : ℍ) :
    Summable (fun n : ℕ ↦ (ZMod.χ₄ n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _)
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  refine mul_le_of_le_one_left (by positivity) ?_
  rcases ZMod.isQuadratic_χ₄ (n : ZMod 4) with h | h | h <;> simp [h]

/-- The coefficients `r₃(n)` of `θ(z)³ = Σ r₃(n) qⁿ` for `n ≤ 9` (`r₃(n)` = number of ways to
write `n` as a sum of three squares of integers), `0` beyond (only `n ≤ 9` is read below). -/
def threeSquaresCoeff (n : ℕ) : ℂ :=
  if n = 0 then 1 else if n = 1 then 6 else if n = 2 then 12 else if n = 3 then 8 else
  if n = 4 then 6 else if n = 5 then 24 else if n = 6 then 24 else if n = 7 then 0 else
  if n = 8 then 12 else if n = 9 then 30 else 0

/-- The coefficients of `q = e^{2πiz}` itself: `1` at `n = 1`, `0` elsewhere. -/
def qCoeff (n : ℕ) : ℂ :=
  if n = 1 then 1 else 0

/-- The function `q = e^{2πiz}` is the `q`-series with coefficients `qCoeff`. -/
theorem hasSum_qCoeff (τ : ℍ) :
    HasSum (fun m ↦ qCoeff m • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (Function.Periodic.qParam 1 (τ : ℂ)) := by
  convert hasSum_ite_eq 1 (Function.Periodic.qParam 1 (τ : ℂ)) using 1
  funext m
  by_cases h : m = 1 <;> simp [qCoeff, h]

/-- The cusp function of `q` is analytic at `0`. -/
theorem analyticAt_cuspFunction_qParam :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ))) 0 := by
  refine analyticAt_cuspFunction_zero one_pos ?_ ?_
    (isBoundedAtImInfty_of_hasSum_qExpansion one_pos hasSum_qCoeff)
  · intro w
    by_cases hw : 0 < w.im
    · have hw' : 0 < (w + 1).im := by simpa using hw
      simp [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw',
        Function.Periodic.qParam, mul_add, Complex.exp_add]
    · have hw₀ : w.im ≤ 0 := not_lt.1 hw
      have hw' : (w + 1).im ≤ 0 := by simpa using hw₀
      simp [ofComplex_apply_of_im_nonpos hw₀, ofComplex_apply_of_im_nonpos hw']
  · rw [mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr fun z hz ↦ by
      simp [ofComplex_apply_of_im_pos hz]

/-- For `θ³ = Σ r₃(n) qⁿ` (weight `3/2`, `k = 1`, `χ` trivial mod `4`, `t = 1`),
`A₁(3) = r₃(9) + χ(3)(−1/3)·3⁰·r₃(1) = 30 − 6 = 24 = 6σ(3)`. `χ = 1` is Shimura's character of
`θ³`; the carrier's (`IsHalfIntegralWeightFormChar`, the character of `θ⁶`) would be `χ₋₄`, and
passing `χ₋₄` gives `30 + 6 = 36`. Catches the sign `(-1)ᵏ` dropped
(`36`), the power `d^k` for `d^{k-1}` (`12`) and the index `a(t n/d)` for `a(t n²/d²)`.
Catalogue: nt-def-shimura-lift. -/
theorem shimuraCoeff_threeSquares_three :
    shimuraCoeff 1 (1 : DirichletCharacter ℂ (4 * 1)) 1 threeSquaresCoeff 3 = 24 := by
  have hχ : (1 : DirichletCharacter ℂ (4 * 1)) ((3 : ℕ) : ZMod (4 * 1)) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 (4 * 1)).2 (by decide))
  have hJ : jacobiSym (-1) 3 = -1 := by
    rw [jacobiSym.at_neg_one (b := 3) ⟨1, rfl⟩]
    exact ZMod.χ₄_nat_three_mod_four (by norm_num)
  rw [shimuraCoeff, Nat.prime_three.divisors, Finset.sum_pair (by norm_num), hχ]
  norm_num [threeSquaresCoeff, hJ]

/-- `A₁(2) = r₃(4) = 6 = 6σ(1)` for `θ³`: the term `d = 2` vanishes because `χ(2) = 0`
for `χ` mod `4`. Here `χ = 1` is Shimura's character of `θ³`; the carrier's would be `χ₋₄`.
Catches the character `χ` dropped from `L(s − k + 1, χ χ_t)` (`12`).
Catalogue: nt-def-shimura-lift. -/
theorem shimuraCoeff_threeSquares_two :
    shimuraCoeff 1 (1 : DirichletCharacter ℂ (4 * 1)) 1 threeSquaresCoeff 2 = 6 := by
  have hχ : (1 : DirichletCharacter ℂ (4 * 1)) ((2 : ℕ) : ZMod (4 * 1)) = 0 :=
    MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; decide)
  rw [shimuraCoeff, Nat.prime_two.divisors, Finset.sum_pair (by norm_num), hχ]
  norm_num [threeSquaresCoeff]

/-- The source's definition by Dirichlet series: `A_t = ψ ⍟ b` with `ψ(d) = χ(d)((-1)ᵏt/d)d^{k-1}`
(the coefficients of `L(s − k + 1, χ χ_t)`) and `b(m) = a(t m²)`, so `L(A_t, s) = L(ψ, s)·L(b, s)`
where both converge (`LSeries_convolution'`). Catches every change of the twist or the index.
Catalogue: nt-def-shimura-lift. -/
theorem shimuraCoeff_eq_convolution (k : ℕ) {N : ℕ} (χ : DirichletCharacter ℂ (4 * N)) (t : ℕ)
    (a : ℕ → ℂ) :
    shimuraCoeff k χ t a = LSeries.convolution
      (fun d ↦ χ (d : ZMod (4 * N)) * (jacobiSym ((-1) ^ k * (t : ℤ)) d : ℂ) *
        (d : ℂ) ^ ((k : ℤ) - 1))
      (fun m ↦ a (t * m ^ 2)) := by
  funext n
  simp only [LSeries.convolution_def]
  exact (Nat.sum_divisorsAntidiagonal (fun x y ↦ χ (x : ZMod (4 * N)) *
    (jacobiSym ((-1) ^ k * (t : ℤ)) x : ℂ) * (x : ℂ) ^ ((k : ℤ) - 1) * a (t * y ^ 2))).symm

/-- The Shimura coefficients of `q` (`k = 1`, `χ` trivial mod `4`, `t = 1`) are
`A₁(n) = χ(n)(−1/n) = χ₄(n)`. Catches the sign `(-1)ᵏ` dropped (`(1/n) = 1` for odd `n`).
Catalogue: nt-def-shimura-lift. -/
theorem shimuraCoeff_qCoeff (n : ℕ) :
    shimuraCoeff 1 (1 : DirichletCharacter ℂ (4 * 1)) 1 qCoeff n = ZMod.χ₄ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [shimuraCoeff]
  rw [shimuraCoeff, Finset.sum_eq_single n]
  · rw [Nat.div_self hn]
    have hq : qCoeff (1 * 1 ^ 2) = 1 := by simp [qCoeff]
    simp only [hq, Nat.cast_one, pow_one, mul_one, sub_self, zpow_zero]
    rcases Nat.even_or_odd n with he | ho
    · have hu : ¬ IsUnit ((n : ℕ) : ZMod (4 * 1)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact not_coprime_of_even he (by norm_num)
      have hu' : ¬ IsUnit ((n : ℕ) : ZMod 4) := by
        rw [ZMod.isUnit_iff_coprime]
        exact not_coprime_of_even he (by norm_num)
      rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit ZMod.χ₄ hu']
      simp
    · have hc : Nat.Coprime n (4 * 1) := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 ho)
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n (4 * 1)).2 hc),
        jacobiSym.at_neg_one ho, one_mul]
  · intro d hd hdn
    have hq : qCoeff (1 * (n / d) ^ 2) = 0 := by
      unfold qCoeff
      rw [if_neg]
      intro h
      rw [one_mul] at h
      have h0 : n / d ≠ 0 := by
        rintro h'
        rw [h'] at h
        norm_num at h
      have h1 : 1 ≤ n / d := Nat.one_le_iff_ne_zero.2 h0
      have hx : n / d = 1 := by nlinarith
      have hdiv := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      rw [hx, one_mul] at hdiv
      exact hdn hdiv
    rw [hq, mul_zero]
  · intro h
    exact absurd (Nat.mem_divisors_self n hn.ne') h

/-- For `g = Σ a(m) qᵐ` (a convergent `q`-series with analytic cusp function) the lift is
`Σ A_t(n) e^{2πinz}` on the coefficients `a`: catches the Fourier coefficients of `g` read at the
wrong width (`qExpansion 2`, i.e. in `e^{πiz}`).
Catalogue: nt-def-shimura-lift. -/
theorem shimuraLift_eq_of_hasSum (k : ℕ) {N : ℕ} (χ : DirichletCharacter ℂ (4 * N)) (t : ℕ)
    {g : ℍ → ℂ} {a : ℕ → ℂ} (hg : AnalyticAt ℂ (cuspFunction 1 g) 0)
    (hsum : ∀ τ : ℍ, HasSum (fun m ↦ a m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (g τ)) :
    shimuraLift k χ t g =
      fun z : ℍ ↦ ∑' n : ℕ, shimuraCoeff k χ t a n * cexp (2 * π * I * n * z) := by
  funext z
  simp only [shimuraLift, qExpansion_coeff_eq_of_hasSum hg hsum]

/-- The lift is `1`-periodic (a series in `q = e^{2πiz}`): catches the lift written in
`e^{πinz}` (the half-integral `q^{1/2}` normalisation).
Catalogue: nt-def-shimura-lift. -/
theorem shimuraLift_vadd_one (k : ℕ) {N : ℕ} (χ : DirichletCharacter ℂ (4 * N)) (t : ℕ)
    (g : ℍ → ℂ) (z : ℍ) : shimuraLift k χ t g ((1 : ℝ) +ᵥ z) = shimuraLift k χ t g z := by
  have h : ∀ (n : ℕ) (w : ℂ),
      cexp (2 * π * I * n * (((1 : ℝ) : ℂ) + w)) = cexp (2 * π * I * n * w) := fun n w ↦ by
    rw [show 2 * π * I * n * (((1 : ℝ) : ℂ) + w) = 2 * π * I * n * w + n * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp only [shimuraLift, coe_vadd, h]

/-- The lift of `q` (`k = 1`, `χ` trivial mod `4`, `t = 1`) is `Σ χ₄(n) qⁿ`.
Catalogue: nt-def-shimura-lift. -/
theorem shimuraLift_qParam :
    shimuraLift 1 (1 : DirichletCharacter ℂ (4 * 1)) 1
        (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) =
      fun z : ℍ ↦ ∑' n : ℕ, (ZMod.χ₄ n : ℂ) * cexp (2 * π * I * n * z) := by
  rw [shimuraLift_eq_of_hasSum 1 _ 1 analyticAt_cuspFunction_qParam hasSum_qCoeff]
  simp only [shimuraCoeff_qCoeff]

/-- The lift of `q` is not the zero function (its first coefficient is `χ₄(1) = 1`).
Catalogue: nt-def-shimura-lift. -/
theorem shimuraLift_qParam_ne_zero :
    shimuraLift 1 (1 : DirichletCharacter ℂ (4 * 1)) 1
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) ≠ 0 := by
  intro h0
  have hF := shimuraLift_qParam
  rw [h0] at hF
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (ZMod.χ₄ m : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      ((0 : ℍ → ℂ) τ) := by
    intro τ
    rw [hF]
    simp only [cexp_eq_qParam_pow, smul_eq_mul]
    exact (summable_chi4_qParam τ).hasSum
  have h1 := qExpansion_coeff_eq_of_hasSum analyticAt_cuspFunction_zeroFun hsum 1
  rw [qExpansion_zero] at h1
  simp at h1

/-- Degenerate case, the source's literal wording (`c_t = 0` allowed): `g = 0` corresponds to
every `f`. Catches a definition demanding `c_t ≠ 0`.
Catalogue: nt-def-shimura-lift. -/
theorem shimuraCorresponds_zero (k : ℕ) {N : ℕ} (χ : DirichletCharacter ℂ (4 * N))
    (f : ℍ → ℂ) : ShimuraCorresponds k χ 0 f := by
  intro t _
  refine ⟨0, ?_⟩
  funext z
  simp [shimuraLift, shimuraCoeff, qExpansion_zero]

/-- Non-instance: `q` does not correspond to `0`, since `Sh₁(q) = Σ χ₄(n) qⁿ ≠ 0`. Catches the
direction reversed (`f` a multiple of `Sh_t(g)`, which `f = 0` always satisfies) and `∀ t`
weakened to `∃ t`.
Catalogue: nt-def-shimura-lift. -/
theorem not_shimuraCorresponds_qParam_zero :
    ¬ ShimuraCorresponds 1 (1 : DirichletCharacter ℂ (4 * 1))
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) 0 := by
  intro h
  obtain ⟨c, hc⟩ := h 1 squarefree_one
  exact shimuraLift_qParam_ne_zero (by rw [hc, smul_zero])

end ModularForm
