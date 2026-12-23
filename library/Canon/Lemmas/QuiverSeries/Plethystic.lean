/-
Möbius inversion of plethystic logarithms, and the transcendence of the indeterminate.
-/
import Canon.Lemmas.QuiverSeries.Efimov
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Plethystic logarithms

If `G m = ∑ ψ s (F (m / s))` over the divisors `s` of `m`, for a family `ψ` of endomorphisms
composing multiplicatively, then `F g = ∑ μ s • ψ s (G (g / s))`. With the logarithmic derivative
of a motivic series as `G`, Efimov's theorem then says that the coefficients `F` are Laurent
polynomials. Evaluation at a transcendental unit embeds the integer Laurent polynomials.
-/

noncomputable section

namespace QuiverSeries

open Finset
open scoped ArithmeticFunction.Moebius

/-- Möbius inversion twisted by a multiplicative family of additive maps. -/
theorem sum_moebius_smul_eq {M : Type*} [AddCommGroup M] (ψ : ℕ → M →+ M)
    (hψ : ∀ s t x, s ≠ 0 → t ≠ 0 → ψ s (ψ t x) = ψ (s * t) x) (hψ1 : ∀ x, ψ 1 x = x)
    (F G : ℕ → M) (h : ∀ m, m ≠ 0 → G m = ∑ s ∈ m.divisors, ψ s (F (m / s)))
    {g : ℕ} (hg : g ≠ 0) : ∑ s ∈ g.divisors, μ s • ψ s (G (g / s)) = F g := by
  classical
  have e : ∀ s ∈ g.divisors, μ s • ψ s (G (g / s)) =
      ∑ u ∈ g.divisors, if s ∣ u then μ s • ψ u (F (g / u)) else 0 := by
    intro s hs
    have hsg := Nat.dvd_of_mem_divisors hs
    have hs0 : s ≠ 0 := fun h0 => hg (Nat.eq_zero_of_zero_dvd (h0 ▸ hsg))
    have hgs : g / s ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hsg)
      (Nat.pos_of_ne_zero hs0)).ne'
    rw [h _ hgs, map_sum, smul_sum, ← Finset.sum_filter]
    refine sum_bij' (fun t _ => s * t) (fun u _ => u / s) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hg⟩, dvd_mul_right s t⟩
      exact (mul_dvd_mul_left s (Nat.dvd_of_mem_divisors ht)).trans
        (dvd_of_eq (Nat.mul_div_cancel' hsg))
    · intro u hu
      rw [mem_filter] at hu
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hu.2 (Nat.dvd_of_mem_divisors hu.1), hgs⟩
    · exact fun t _ => Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hs0)
    · exact fun u hu => Nat.mul_div_cancel' (mem_filter.mp hu).2
    · intro t ht
      have ht0 : t ≠ 0 := fun h0 => hgs (Nat.eq_zero_of_zero_dvd (h0 ▸ Nat.dvd_of_mem_divisors ht))
      rw [hψ s t _ hs0 ht0, Nat.div_div_eq_div_mul]
  rw [sum_congr rfl e, sum_comm, sum_eq_single 1]
  · rw [sum_eq_single 1]
    · simp [hψ1]
    · intro b _ hb
      rw [if_neg (fun hb' => hb (Nat.dvd_one.mp hb'))]
    · simp [hg]
  · intro u hu hu1
    rw [← Finset.sum_filter]
    have : g.divisors.filter (· ∣ u) = u.divisors := by
      ext x
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · exact fun hx => ⟨hx.2, fun h0 => hg (Nat.eq_zero_of_zero_dvd (h0 ▸
          Nat.dvd_of_mem_divisors hu))⟩
      · exact fun hx => ⟨⟨hx.1.trans (Nat.dvd_of_mem_divisors hu), hg⟩, hx.1⟩
    rw [this, ← sum_smul, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hu1, zero_smul]
  · simp [hg]

/-- Evaluation at a unit transcendental over the integers is injective. -/
theorem evalAt_injective {K : Type*} [CommRing K] (q : Kˣ)
    (h : ∀ p : Polynomial ℤ, Polynomial.eval₂ (Int.castRingHom K) (q : K) p = 0 → p = 0) :
    Function.Injective (evalAt q) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨N, p, hp⟩ := LaurentPolynomial.exists_T_pow r
  have : evalAt q (Polynomial.toLaurent p) = 0 := by rw [hp, map_mul, hr, zero_mul]
  rw [evalAt, LaurentPolynomial.eval₂_toLaurent] at this
  rw [h p this, map_zero] at hp
  exact ((LaurentPolynomial.isUnit_T N).mul_left_eq_zero).mp hp.symm

variable {K : Type*} [Field K]

/-- No power of an element with injective evaluation is one. -/
theorem pow_ne_one_of_injective {q : Kˣ} (hinj : Function.Injective (evalAt q)) {n : ℕ}
    (hn : n ≠ 0) : (q : K) ^ n ≠ 1 := fun h => by
  have e : evalAt q (LaurentPolynomial.T n) = evalAt q 1 := by
    rw [map_one, evalAt_T, zpow_natCast, Units.val_pow_eq_pow_val, h]
  have h4 := congrArg (evalAt (Units.mk0 (2 : ℚ) two_ne_zero)) (hinj e)
  rw [map_one, evalAt_T, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0] at h4
  exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn).ne' h4

/-- The indeterminate of `ℚ(q)` as a unit. -/
def ratFuncX : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The integer Laurent polynomials embed in `ℚ(q)`. -/
theorem evalAt_ratFuncX_injective : Function.Injective (evalAt ratFuncX) := by
  refine evalAt_injective _ fun p hp => ?_
  have e : algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) = 0 := by
    rw [← hp]
    refine DFunLike.congr_fun (f := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℚ)))
      (g := Polynomial.eval₂RingHom (Int.castRingHom (RatFunc ℚ)) (ratFuncX : RatFunc ℚ))
      (Polynomial.ringHom_ext (fun a => by simp) (by simp [ratFuncX])) p
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)] at e
  exact (Polynomial.map_eq_zero_iff Int.cast_injective).mp e

/-- Efimov's theorem for the coefficients of the plethystic logarithm: if
`euler (log P) = ∑ ψ s (|d| f d) x ^ (s d)`, then `(q⁻¹ - q) f` has Laurent polynomial values. -/
theorem IsMotivic.exists_laurentPolynomial_of_plethystic {σ : Type*} [Fintype σ] [DecidableEq σ]
    [CharZero K] {q : Kˣ} {C : σ → σ → ℤ} {P : MvPowerSeries σ K} (h : IsMotivic q C P)
    (hinj : Function.Injective (evalAt q)) (ψ : ℕ → K →+* K)
    (hψ : ∀ s t x, s ≠ 0 → t ≠ 0 → ψ s (ψ t x) = ψ (s * t) x) (hψ1 : ∀ x, ψ 1 x = x)
    (hψq : ∀ s, s ≠ 0 → ψ s q = (q : K) ^ s) (f : (σ →₀ ℕ) → K)
    (hf : ∀ (g : ℕ) (d₀ : σ →₀ ℕ), g ≠ 0 → (∃ v, pairing v d₀ = 1) →
      MvPowerSeries.coeff (g • d₀) (logDeriv P) =
        ∑ s ∈ g.divisors, ψ s ((((g / s) • d₀).degree : K) * f ((g / s) • d₀)))
    {d : σ →₀ ℕ} (hd : d ≠ 0) :
    ∃ Ω : LaurentPolynomial ℤ, ((q : K)⁻¹ - q) * f d = evalAt q Ω := by
  obtain ⟨g, d₀, v, hg, rfl, hv⟩ := exists_primitive hd
  obtain ⟨Ω, hΩ⟩ := h.exists_laurentPolynomial hinj ψ hψq hg hv
  have hsum := sum_moebius_smul_eq (fun s => (ψ s).toAddMonoidHom) hψ hψ1
    (fun m => ((m • d₀).degree : K) * f (m • d₀))
    (fun m => MvPowerSeries.coeff (m • d₀) (logDeriv P)) (fun m hm => hf m d₀ hm ⟨v, hv⟩) hg
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at hsum
  rw [hsum] at hΩ
  refine ⟨Ω, mul_left_cancel₀ (Nat.cast_ne_zero.mpr fun h0 => hd
    ((Finsupp.degree_eq_zero_iff _).mp h0) : ((g • d₀).degree : K) ≠ 0) ?_⟩
  linear_combination hΩ

end QuiverSeries
