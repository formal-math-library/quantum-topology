import Canon.MelvinMorton.AlexanderConway
import Canon.Lemmas.Braid.SkeinResolution
import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Mathlib.Tactic

/-!
# Tests for the Alexander–Conway power series

Coefficients of `e^{h/2} - e^{-h/2}` and of `h / (e^{h/2} - e^{-h/2})`, the defining formula
of the Alexander–Conway series cleared of its denominator, the two relations that characterise
the series (its value on the unknot and the skein relation, for all braids and with the Hopf
link as an instance; a function on braids with these two relations that is constant on the
classes of Markov equivalence is the series), its constant term on knots, and its first terms for the unknot, the trefoil and the
figure-eight knot, given as closures of braids.  For a knot the series is expressed by the
Alexander polynomial, `(e^{h/2} - e^{-h/2}) · A = h · Δ(e^h)`, and it is even.  The skein
relation at `d` marked crossings shows that the coefficient of `hⁿ` is an invariant of order at
most `n` in the sense of Vassiliev, with the symbol of the coefficient of `tⁿ` in the Conway
polynomial.
-/

namespace MelvinMorton

open PowerSeries
open Braid.BraidGroup (σ)

/-- The coefficient of `hⁿ` in `e^{h/2} - e^{-h/2}` is `(1 - (-1)ⁿ) / (2ⁿ n!)`: it vanishes for
even `n` and is `2 / (2ⁿ n!)` for odd `n`. -/
theorem coeff_expHalfSub (n : ℕ) :
    coeff n expHalfSub = (1 - (-1) ^ n) / (2 ^ n * (n.factorial : ℚ)) := by
  simp only [expHalfSub, map_sub, coeff_rescale, coeff_exp]
  rw [div_pow, div_pow, one_pow]
  simp
  field_simp

/-- `e^{h/2} - e^{-h/2} = h + h³/24 + h⁵/1920 + …`. -/
theorem coeff_expHalfSub_low :
    coeff 0 expHalfSub = 0 ∧ coeff 1 expHalfSub = 1 ∧ coeff 2 expHalfSub = 0 ∧
      coeff 3 expHalfSub = 1 / 24 ∧ coeff 4 expHalfSub = 0 ∧ coeff 5 expHalfSub = 1 / 1920 := by
  simp only [coeff_expHalfSub]
  norm_num [Nat.factorial]

/-- `e^{h/2} - e^{-h/2}` is `h` times the series of its shifted coefficients. -/
theorem expHalfSub_eq_X_mul :
    expHalfSub = X * PowerSeries.mk fun n => coeff (n + 1) expHalfSub := by
  ext n
  cases n with
  | zero => simp [coeff_expHalfSub]
  | succ n => simp [coeff_succ_X_mul]

/-- The defining property of `h / (e^{h/2} - e^{-h/2})`: multiplied by `e^{h/2} - e^{-h/2}` it
gives `h`. -/
theorem hDivExpHalfSub_mul_expHalfSub : hDivExpHalfSub * expHalfSub = X := by
  have h : hDivExpHalfSub * (PowerSeries.mk fun n => coeff (n + 1) expHalfSub) = 1 := by
    apply PowerSeries.inv_mul_cancel
    simp [coeff_expHalfSub]
  conv_lhs => rw [expHalfSub_eq_X_mul]
  rw [mul_left_comm, h, mul_one]

/-- `h / (e^{h/2} - e^{-h/2}) = 1 - h²/24 + 7h⁴/5760 - …`. -/
theorem coeff_hDivExpHalfSub :
    coeff 0 hDivExpHalfSub = 1 ∧ coeff 1 hDivExpHalfSub = 0 ∧
      coeff 2 hDivExpHalfSub = -1 / 24 ∧ coeff 3 hDivExpHalfSub = 0 ∧
      coeff 4 hDivExpHalfSub = 7 / 5760 := by
  have e : ∀ n, coeff (n + 1) (hDivExpHalfSub * expHalfSub) = coeff (n + 1) (X : PowerSeries ℚ) :=
    fun n => by rw [hDivExpHalfSub_mul_expHalfSub]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  simp only [coeff_mul, coeff_expHalfSub, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_cons, Finset.sum_map, Finset.map_singleton,
    Finset.sum_singleton, coeff_X] at e0 e1 e2 e3 e4
  simp at e0 e1 e2 e3 e4
  norm_num [Nat.factorial] at e0 e1 e2 e3 e4
  simp only [← coeff_zero_eq_constantCoeff_apply] at e0 e1 e2 e3 e4
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The defining formula cleared of its denominator:
`(e^{h/2} - e^{-h/2}) · A(K) = h · C(K)(e^{h/2} - e^{-h/2})`, with `C(K)` the Conway polynomial
of the closed braid. -/
theorem alexanderConwaySeries_mul_expHalfSub {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) :
    alexanderConwaySeries β * expHalfSub =
      X * Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
        (Burau.conwayPolynomial β) := by
  rw [alexanderConwaySeries, mul_right_comm, hDivExpHalfSub_mul_expHalfSub]

/-- The formula determines the series: a series `A` with
`(e^{h/2} - e^{-h/2}) · A = h · C(K)(e^{h/2} - e^{-h/2})` is the Alexander–Conway series. -/
theorem eq_alexanderConwaySeries_of_mul_expHalfSub {m : ℕ} [NeZero m]
    (β : Braid.BraidGroup m) (A : PowerSeries ℚ)
    (h : A * expHalfSub = X * Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
      (Burau.conwayPolynomial β)) : A = alexanderConwaySeries β := by
  have h0 : expHalfSub ≠ 0 := by
    intro h0
    have h1 := coeff_expHalfSub_low.2.1
    rw [h0] at h1
    simp at h1
  exact mul_right_cancel₀ h0 (h.trans (alexanderConwaySeries_mul_expHalfSub β).symm)

/-- The value on the unknot, the closure of the braid on one strand, whose Conway polynomial is
`1`: the series `h / (e^{h/2} - e^{-h/2})`. -/
theorem alexanderConwaySeries_unknot :
    alexanderConwaySeries (1 : Braid.BraidGroup 1) = hDivExpHalfSub := by
  simp [alexanderConwaySeries, Burau.conwayPolynomial_one_strand]

/-- The series of the unknot begins `1 - h²/24 + 7h⁴/5760`. -/
theorem coeff_alexanderConwaySeries_unknot :
    coeff 0 (alexanderConwaySeries (1 : Braid.BraidGroup 1)) = 1 ∧
      coeff 1 (alexanderConwaySeries (1 : Braid.BraidGroup 1)) = 0 ∧
      coeff 2 (alexanderConwaySeries (1 : Braid.BraidGroup 1)) = -1 / 24 ∧
      coeff 3 (alexanderConwaySeries (1 : Braid.BraidGroup 1)) = 0 ∧
      coeff 4 (alexanderConwaySeries (1 : Braid.BraidGroup 1)) = 7 / 5760 := by
  rw [alexanderConwaySeries_unknot]
  exact coeff_hDivExpHalfSub

/-- The unknot on two strands, the closure of the generator, has the same series as the unknot
on one strand. -/
theorem alexanderConwaySeries_σ_two :
    alexanderConwaySeries (σ 0 : Braid.BraidGroup 2) =
      alexanderConwaySeries (1 : Braid.BraidGroup 1) := by
  rw [alexanderConwaySeries, alexanderConwaySeries, Burau.conwayPolynomial_two_σ,
    Burau.conwayPolynomial_one_strand]

/-- The skein relation: if the Conway polynomials of three closed braids satisfy the Conway
relation `C₊ - C₋ = t C₀`, then their series satisfy `A₊ - A₋ = (e^{h/2} - e^{-h/2}) A₀`. -/
theorem alexanderConwaySeries_skein {m₁ m₂ m₃ : ℕ} [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (βp : Braid.BraidGroup m₁) (βm : Braid.BraidGroup m₂) (β0 : Braid.BraidGroup m₃)
    (h : Burau.conwayPolynomial βp - Burau.conwayPolynomial βm =
      Polynomial.X * Burau.conwayPolynomial β0) :
    alexanderConwaySeries βp - alexanderConwaySeries βm =
      expHalfSub * alexanderConwaySeries β0 := by
  have h1 := congrArg (Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub) h
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X] at h1
  rw [alexanderConwaySeries, alexanderConwaySeries, alexanderConwaySeries, ← mul_sub, h1]
  ring

/-- The skein relation for the closures of braids: the series of the braids `α σᵢ γ`,
`α σᵢ⁻¹ γ` and `α γ`, which differ at one crossing (positive, negative, smoothed), satisfy
`A₊ - A₋ = (e^{h/2} - e^{-h/2}) A₀`. -/
theorem alexanderConwaySeries_mul_σ_mul_sub {m : ℕ} [NeZero m] (α γ : Braid.BraidGroup m)
    (i : Fin (m - 1)) :
    alexanderConwaySeries (α * σ i * γ) - alexanderConwaySeries (α * (σ i)⁻¹ * γ) =
      expHalfSub * alexanderConwaySeries (α * γ) :=
  alexanderConwaySeries_skein _ _ _ (Burau.conwayPolynomial_mul_σ_mul_sub α γ i)

/-- The series does not depend on the braid that presents the link: Markov equivalent braids,
whose closures are the same link, have the same series. -/
theorem alexanderConwaySeries_eq_of_markovEquiv {k n : ℕ} [NeZero k] [NeZero n]
    {α : Braid.BraidGroup k} {γ : Braid.BraidGroup n} (h : Braid.MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩) :
    alexanderConwaySeries α = alexanderConwaySeries γ := by
  rw [alexanderConwaySeries, alexanderConwaySeries, Burau.conwayPolynomial_spec.1 k n α γ h]

/-- The two relations by which the source refers to the series, its equations (11.2.4.1) and
(11.2.4.2), determine it: a function on the braids with at least one strand, with values in
`ℚ⟦h⟧`, that is constant on the classes of Markov equivalence, has the value
`h / (e^{h/2} - e^{-h/2})` on the braid on one strand, which closes to the unknot, and satisfies
the skein relation `F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = (e^{h/2} - e^{-h/2}) F(α γ)` is the
Alexander–Conway power series. -/
theorem eq_alexanderConwaySeries_of_skein
    {F : (n : ℕ) → [NeZero n] → Braid.BraidGroup n → PowerSeries ℚ}
    (hM : ∀ (k n : ℕ) [NeZero k] [NeZero n] (α : Braid.BraidGroup k) (γ : Braid.BraidGroup n),
      Braid.MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → F k α = F n γ)
    (h1 : F 1 1 = hDivExpHalfSub)
    (hS : ∀ (n : ℕ) [NeZero n] (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
      F n (α * σ i * γ) - F n (α * (σ i)⁻¹ * γ) = expHalfSub * F n (α * γ))
    {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) : F m β = alexanderConwaySeries β := by
  have h0 : expHalfSub ≠ 0 := by
    intro h0
    have h1 := coeff_expHalfSub_low.2.1
    rw [h0] at h1
    simp at h1
  have hm : m ≠ 0 := NeZero.ne m
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := Braid.eq_of_skein_of_markovEquiv (F := Braid.extendByZero F)
    (G := Braid.extendByZero fun _ _ β => alexanderConwaySeries β) h0
    (Braid.extendByZero_markovEquiv hM)
    (Braid.extendByZero_markovEquiv fun _ _ _ _ _ _ h => alexanderConwaySeries_eq_of_markovEquiv h)
    (Braid.extendByZero_skein hS)
    (Braid.extendByZero_skein fun _ _ α γ i => alexanderConwaySeries_mul_σ_mul_sub α γ i)
    (by rw [Braid.extendByZero_mk, Braid.extendByZero_mk, h1, alexanderConwaySeries_unknot]) n β
  rwa [Braid.extendByZero_mk, Braid.extendByZero_mk] at h

/-- The positive Hopf link, the closure of `σ 0 ^ 2` on two strands, whose Conway polynomial is
`t`: the series is `h`. -/
theorem alexanderConwaySeries_hopf :
    alexanderConwaySeries ((σ 0 : Braid.BraidGroup 2) ^ 2) = X := by
  rw [alexanderConwaySeries, Burau.conwayPolynomial_two_σ_pow_two, Polynomial.eval₂_X,
    hDivExpHalfSub_mul_expHalfSub]

/-- The unlink of two components, the closure of the trivial braid on two strands, whose Conway
polynomial vanishes: the series is `0`. -/
theorem alexanderConwaySeries_unlink : alexanderConwaySeries (1 : Braid.BraidGroup 2) = 0 := by
  rw [alexanderConwaySeries, Burau.conwayPolynomial_two_one, Polynomial.eval₂_zero, mul_zero]

/-- An instance of the skein relation: changing a crossing of the Hopf link `σ 0 ^ 2` gives
the unlink `σ 0 * (σ 0)⁻¹ = 1` on two strands, smoothing it gives the unknot `σ 0`, and
`A(Hopf) - A(unlink) = (e^{h/2} - e^{-h/2}) A(unknot)`. -/
theorem alexanderConwaySeries_hopf_sub_unlink :
    alexanderConwaySeries ((σ 0 : Braid.BraidGroup 2) ^ 2) -
        alexanderConwaySeries (1 : Braid.BraidGroup 2) =
      expHalfSub * alexanderConwaySeries (σ 0 : Braid.BraidGroup 2) := by
  apply alexanderConwaySeries_skein
  rw [Burau.conwayPolynomial_two_σ_pow_two, Burau.conwayPolynomial_two_one,
    Burau.conwayPolynomial_two_σ, sub_zero, mul_one]

/-- The constant term of the series is the constant term of the Conway polynomial. -/
theorem constantCoeff_alexanderConwaySeries {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) :
    constantCoeff (alexanderConwaySeries β) = ((Burau.conwayPolynomial β).coeff 0 : ℚ) := by
  have h0 : constantCoeff expHalfSub = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_expHalfSub]
    norm_num
  have h1 : constantCoeff hDivExpHalfSub = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_hDivExpHalfSub.1
  rw [alexanderConwaySeries, map_mul, h1, one_mul, Polynomial.eval₂_eq_sum_range, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [h0, hb]
  · intro h
    simp at h

/-- The Alexander–Conway series of a knot has constant term `1`: this holds for every braid
whose permutation is one cycle through all strands. -/
theorem constantCoeff_alexanderConwaySeries_of_isCycleOn {m : ℕ} [NeZero m]
    (β : Braid.BraidGroup m) (h : (Braid.BraidGroup.toPerm m β).IsCycleOn Set.univ) :
    constantCoeff (alexanderConwaySeries β) = 1 := by
  rw [constantCoeff_alexanderConwaySeries, Burau.conwayPolynomial_coeff_zero_of_isCycleOn β h,
    Int.cast_one]

/-- The trefoil, the closure of `σ 0 ^ 3` on two strands, with Conway polynomial `1 + t²`: the
series begins `1 + (23/24)h²`. -/
theorem coeff_alexanderConwaySeries_trefoil :
    coeff 0 (alexanderConwaySeries ((σ 0 : Braid.BraidGroup 2) ^ 3)) = 1 ∧
      coeff 1 (alexanderConwaySeries ((σ 0 : Braid.BraidGroup 2) ^ 3)) = 0 ∧
      coeff 2 (alexanderConwaySeries ((σ 0 : Braid.BraidGroup 2) ^ 3)) = 23 / 24 := by
  have h : alexanderConwaySeries ((σ 0 : Braid.BraidGroup 2) ^ 3) =
      hDivExpHalfSub + X * expHalfSub := by
    rw [alexanderConwaySeries, Burau.conwayPolynomial_two_σ_pow_three, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_add, mul_one, pow_two,
      ← mul_assoc, hDivExpHalfSub_mul_expHalfSub]
  obtain ⟨a0, a1, a2, -, -⟩ := coeff_hDivExpHalfSub
  obtain ⟨b0, b1, -, -, -, -⟩ := coeff_expHalfSub_low
  rw [h]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, a0, coeff_zero_X_mul, add_zero]
  · rw [map_add, a1, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, b0, add_zero]
  · rw [map_add, a2, show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul, b1]
    norm_num

/-- The figure-eight knot, the closure of `σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹` on three strands,
with Conway polynomial `1 - t²`: the series begins `1 - (25/24)h²`. -/
theorem coeff_alexanderConwaySeries_figureEight :
    coeff 0 (alexanderConwaySeries (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3)) = 1 ∧
      coeff 1 (alexanderConwaySeries (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3)) = 0 ∧
      coeff 2 (alexanderConwaySeries (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3)) =
        -25 / 24 := by
  have h : alexanderConwaySeries (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) =
      hDivExpHalfSub - X * expHalfSub := by
    rw [alexanderConwaySeries, Burau.conwayPolynomial_three_figureEight, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_sub, mul_one, pow_two,
      ← mul_assoc, hDivExpHalfSub_mul_expHalfSub]
  obtain ⟨a0, a1, a2, -, -⟩ := coeff_hDivExpHalfSub
  obtain ⟨b0, b1, -, -, -, -⟩ := coeff_expHalfSub_low
  rw [h]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub, a0, coeff_zero_X_mul, sub_zero]
  · rw [map_sub, a1, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, b0, sub_zero]
  · rw [map_sub, a2, show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul, b1]
    norm_num

/-- The unknot case of the Melvin–Morton identity: the series `(e^{h/2} - e^{-h/2}) / h`
(the highest order part of the coloured Jones polynomials `[k]` of the unknot) is inverse to
the Alexander–Conway series of the unknot. -/
theorem unknot_mul_alexanderConwaySeries_unknot :
    (PowerSeries.mk fun n => coeff (n + 1) expHalfSub) *
      alexanderConwaySeries (1 : Braid.BraidGroup 1) = 1 := by
  have h : X * ((PowerSeries.mk fun n => coeff (n + 1) expHalfSub) *
      alexanderConwaySeries (1 : Braid.BraidGroup 1)) = X * 1 := by
    rw [← mul_assoc, ← expHalfSub_eq_X_mul, alexanderConwaySeries_unknot, mul_comm,
      hDivExpHalfSub_mul_expHalfSub, mul_one]
  exact mul_left_cancel₀ X_ne_zero h

/-- The series tells the trefoil from the unknot: the coefficients of `h²` are `23/24` and
`-1/24`. -/
theorem alexanderConwaySeries_trefoil_ne_unknot :
    alexanderConwaySeries ((σ 0 : Braid.BraidGroup 2) ^ 3) ≠
      alexanderConwaySeries (1 : Braid.BraidGroup 1) := by
  intro h
  have h2 := congrArg (coeff 2) h
  rw [coeff_alexanderConwaySeries_trefoil.2.2, coeff_alexanderConwaySeries_unknot.2.2.1] at h2
  norm_num at h2

/-! ### The Alexander polynomial of a knot -/

/-- The series substituted for the variable of the Conway polynomial is the expansion of
`T - T⁻¹` at `T = e^{h/2}`. -/
theorem expExpansion_half_T_sub_T_neg :
    LaurentPolynomial.expExpansion (1 / 2)
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) =
      expHalfSub := by
  rw [map_sub, LaurentPolynomial.expExpansion_T_eq_expUnit,
    LaurentPolynomial.expExpansion_T_eq_expUnit, coe_expUnit, coe_expUnit, expHalfSub]
  congr 3 <;> norm_num

/-- The Alexander–Conway series of a knot in terms of its Alexander polynomial `Δ`: for a
braid whose permutation is one cycle through all strands,
`(e^{h/2} - e^{-h/2}) · A = h · Δ(e^h)`.  Both exponential substitutions are written as
expansions of Laurent polynomials: `e^{h/2} - e^{-h/2}` is `T - T⁻¹` at `T = e^{h/2}`, and
`Δ(e^h)` is `Δ` at `t = e^h`. -/
theorem alexanderConwaySeries_mul_expExpansion_of_isCycleOn {m : ℕ} [NeZero m]
    (β : Braid.BraidGroup m) (h : (Braid.BraidGroup.toPerm m β).IsCycleOn Set.univ) :
    alexanderConwaySeries β *
        LaurentPolynomial.expExpansion (1 / 2)
          (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) =
      X * LaurentPolynomial.expExpansion 1 (Burau.alexander β) := by
  have he := Burau.even_sub_toAdd_exponentSum_of_isCycleOn β h
  have h1 := congrArg (LaurentPolynomial.expExpansion (1 / 2))
    (Burau.aeval_conwayPolynomial_of_even β he)
  rw [LaurentPolynomial.expExpansion_mapDomain_mul, Polynomial.aeval_def, Polynomial.hom_eval₂,
    expExpansion_half_T_sub_T_neg] at h1
  have h2 : (LaurentPolynomial.expExpansion (1 / 2)).comp
      (algebraMap ℤ (LaurentPolynomial ℤ)) = Int.castRingHom (PowerSeries ℚ) :=
    RingHom.ext_int _ _
  have h3 : ((2 : ℤ) : ℚ) * (1 / 2) = 1 := by norm_num
  rw [h2, h3] at h1
  rw [expExpansion_half_T_sub_T_neg, alexanderConwaySeries_mul_expHalfSub, h1]

/-- The Alexander–Conway series of a knot is even: for a braid whose permutation is one cycle
through all strands it does not change when `h` is replaced by `-h`. -/
theorem rescale_neg_one_alexanderConwaySeries_of_isCycleOn {m : ℕ} [NeZero m]
    (β : Braid.BraidGroup m) (h : (Braid.BraidGroup.toPerm m β).IsCycleOn Set.univ) :
    rescale (-1 : ℚ) (alexanderConwaySeries β) = alexanderConwaySeries β := by
  have he := Burau.even_sub_toAdd_exponentSum_of_isCycleOn β h
  have h1 := alexanderConwaySeries_mul_expExpansion_of_isCycleOn β h
  have h2 := congrArg (rescale (-1 : ℚ)) h1
  have hz : LaurentPolynomial.invert
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) =
      -(LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) := by
    simp
  rw [map_mul, map_mul, LaurentPolynomial.rescale_expExpansion,
    LaurentPolynomial.rescale_expExpansion, rescale_X, neg_one_mul, neg_one_mul,
    ← LaurentPolynomial.expExpansion_invert_eq, ← LaurentPolynomial.expExpansion_invert_eq, hz,
    Burau.invert_alexander β he, map_neg, map_neg, map_one, neg_one_mul, neg_mul, mul_neg,
    neg_inj] at h2
  have h0 : LaurentPolynomial.expExpansion (1 / 2)
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ≠ 0 := by
    rw [expExpansion_half_T_sub_T_neg]
    intro h0
    have h3 := coeff_expHalfSub_low.2.1
    rw [h0] at h3
    simp at h3
  exact mul_right_cancel₀ h0 (h2.trans h1.symm)

/-- The trefoil as an instance: its Alexander polynomial is `t - 1 + t⁻¹`, and
`(e^{h/2} - e^{-h/2}) · A = h · (e^h - 1 + e^{-h})`. -/
theorem alexanderConwaySeries_trefoil_mul_expHalfSub :
    alexanderConwaySeries ((σ 0 : Braid.BraidGroup 2) ^ 3) * expHalfSub =
      X * (exp ℚ - 1 + rescale (-1 : ℚ) (exp ℚ)) := by
  have hE : expHalfSub ^ 2 = exp ℚ - 2 + rescale (-1 : ℚ) (exp ℚ) := by
    have h1 : rescale (1 / 2 : ℚ) (exp ℚ) * rescale (1 / 2 : ℚ) (exp ℚ) = exp ℚ := by
      rw [exp_mul_exp_eq_exp_add]
      norm_num
    have h2 : rescale (-1 / 2 : ℚ) (exp ℚ) * rescale (-1 / 2 : ℚ) (exp ℚ) =
        rescale (-1 : ℚ) (exp ℚ) := by
      rw [exp_mul_exp_eq_exp_add]
      norm_num
    have h3 : rescale (1 / 2 : ℚ) (exp ℚ) * rescale (-1 / 2 : ℚ) (exp ℚ) = 1 := by
      rw [exp_mul_exp_eq_exp_add]
      norm_num
    rw [expHalfSub]
    linear_combination h1 + h2 - 2 * h3
  rw [alexanderConwaySeries_mul_expHalfSub, Burau.conwayPolynomial_two_σ_pow_three,
    Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X, hE]
  ring

/-! ### Finite type -/

/-- The skein relation at `d` marked crossings of a braid
`u₀ σ^{±1} u₁ σ^{±1} ⋯ u_{d-1} σ^{±1} v`, the resolutions of a singular braid with `d` double
points: the alternating sum of the series over the `2^d` choices of the signs of the marked
crossings is `(e^{h/2} - e^{-h/2})^d` times the series of the braid `u₀ u₁ ⋯ u_{d-1} v`, in
which the marked crossings are smoothed. -/
theorem sum_resolutions_alexanderConwaySeries {m d : ℕ} [NeZero m]
    (u : Fin d → Braid.BraidGroup m) (i : Fin d → Fin (m - 1)) (v : Braid.BraidGroup m) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : PowerSeries ℚ) else -1) *
        alexanderConwaySeries
          ((List.ofFn fun j => u j * if ε j then σ (i j) else (σ (i j))⁻¹).prod * v) =
      expHalfSub ^ d * alexanderConwaySeries ((List.ofFn u).prod * v) :=
  Braid.sum_resolutions_of_skein (fun α γ i => alexanderConwaySeries_mul_σ_mul_sub α γ i) u i v

/-- The alternating sum of the coefficients of `hⁿ` over the resolutions of a singular braid
with `d ≥ n` double points: it is zero for `n < d`, and for `n = d` it is the constant term of
the Conway polynomial of the braid with the double points smoothed. -/
theorem coeff_sum_resolutions_alexanderConwaySeries {m d : ℕ} [NeZero m]
    (u : Fin d → Braid.BraidGroup m) (i : Fin d → Fin (m - 1)) (v : Braid.BraidGroup m) {n : ℕ}
    (hn : n ≤ d) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℚ) else -1) *
        coeff n (alexanderConwaySeries
          ((List.ofFn fun j => u j * if ε j then σ (i j) else (σ (i j))⁻¹).prod * v)) =
      if n = d then ((Burau.conwayPolynomial ((List.ofFn u).prod * v)).coeff 0 : ℚ) else 0 := by
  have h := congrArg (coeff n) (sum_resolutions_alexanderConwaySeries u i v)
  rw [map_sum, expHalfSub_eq_X_mul, mul_pow, mul_assoc, coeff_X_pow_mul'] at h
  have hs : ∀ ε : Fin d → Bool, (∏ j, if ε j then (1 : PowerSeries ℚ) else -1) =
      C (∏ j, if ε j then (1 : ℚ) else -1) := by
    intro ε
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp only [hs, coeff_C_mul] at h
  rw [h]
  by_cases hnd : n = d
  · subst hnd
    rw [if_pos le_rfl, if_pos rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul,
      map_pow, constantCoeff_alexanderConwaySeries]
    have hg : constantCoeff (PowerSeries.mk fun k => coeff (k + 1) expHalfSub) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
      exact coeff_expHalfSub_low.2.1
    rw [hg, one_pow, one_mul]
  · rw [if_neg (by omega), if_neg hnd]

/-- The coefficient of `hⁿ` in the Alexander–Conway power series is an invariant of order at
most `n` in the sense of Vassiliev, for links given as closed braids: its alternating sum over
the `2^d` resolutions of a singular braid with `d > n` double points is zero. -/
theorem coeff_sum_resolutions_alexanderConwaySeries_of_lt {m d n : ℕ} [NeZero m] (hn : n < d)
    (u : Fin d → Braid.BraidGroup m) (i : Fin d → Fin (m - 1)) (v : Braid.BraidGroup m) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℚ) else -1) *
        coeff n (alexanderConwaySeries
          ((List.ofFn fun j => u j * if ε j then σ (i j) else (σ (i j))⁻¹).prod * v)) = 0 := by
  rw [coeff_sum_resolutions_alexanderConwaySeries u i v hn.le, if_neg hn.ne]

/-- The symbol of the series is the symbol of the Conway polynomial: on a singular braid with
`d` double points the coefficient of `h^d` in the Alexander–Conway power series and the
coefficient of `t^d` in the Conway polynomial, both extended by the alternating sum over the
`2^d` resolutions, take the same value. -/
theorem coeff_sum_resolutions_alexanderConwaySeries_eq_conwayPolynomial {m d : ℕ} [NeZero m]
    (u : Fin d → Braid.BraidGroup m) (i : Fin d → Fin (m - 1)) (v : Braid.BraidGroup m) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℚ) else -1) *
        coeff d (alexanderConwaySeries
          ((List.ofFn fun j => u j * if ε j then σ (i j) else (σ (i j))⁻¹).prod * v)) =
      ((∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℤ) else -1) *
        (Burau.conwayPolynomial
          ((List.ofFn fun j => u j * if ε j then σ (i j) else (σ (i j))⁻¹).prod * v)).coeff d :
            ℤ) : ℚ) := by
  rw [coeff_sum_resolutions_alexanderConwaySeries u i v le_rfl, if_pos rfl]
  have h := congrArg (fun p : Polynomial ℤ => p.coeff d)
    (Braid.sum_resolutions_of_skein
      (fun α γ i => Burau.conwayPolynomial_mul_σ_mul_sub α γ i) u i v)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul', le_refl, if_true,
    Nat.sub_self] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hc : (∏ j, if ε j then (1 : Polynomial ℤ) else -1) =
      Polynomial.C (∏ j, if ε j then (1 : ℤ) else -1) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hc, Polynomial.coeff_C_mul]

end MelvinMorton
