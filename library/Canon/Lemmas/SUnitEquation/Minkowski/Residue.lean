import Canon.Lemmas.SUnitEquation.Gauge
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Residue classes at a finite place

Facts on the powers of the maximal ideal of a finite place of a number field, used to count
residue classes in the proof of Minkowski's first theorem for `S`-integral points by the
pigeonhole principle.

* `SUnitEquation.two_le_absNorm_maximalIdeal`: the norm of the maximal ideal is at least two.
* `SUnitEquation.card_quotient_maximalIdeal_pow`: the ring of integers modulo the `a`-th power
  of the maximal ideal has `N ^ a` elements, `N` the norm of the maximal ideal.
* `SUnitEquation.apply_le_of_mem_maximalIdeal_pow`: an integer in the `a`-th power of the
  maximal ideal has absolute value at most `N ^ (-a)`.
* `SUnitEquation.isSInteger_coe`: an algebraic integer is an `S`-integer.
* `SUnitEquation.exists_pow_between`: a real `y ≥ 1` has a power of `q` between `y` and `q * y`.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of the maximal ideal of a finite place is at least two. -/
theorem two_le_absNorm_maximalIdeal (w : FinitePlace K) :
    2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

/-- The ring of integers modulo a power of the maximal ideal of a finite place is finite. -/
instance finite_quotient_maximalIdeal_pow (w : FinitePlace K) (a : ℕ) :
    Finite (𝓞 K ⧸ w.maximalIdeal.asIdeal ^ a) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero a w.maximalIdeal.ne_bot)

/-- The ring of integers modulo the `a`-th power of the maximal ideal of a finite place has
`N ^ a` elements, where `N` is the norm of the maximal ideal. -/
theorem card_quotient_maximalIdeal_pow (w : FinitePlace K) (a : ℕ) :
    Nat.card (𝓞 K ⧸ w.maximalIdeal.asIdeal ^ a) = Ideal.absNorm w.maximalIdeal.asIdeal ^ a := by
  rw [← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- An algebraic integer in the `a`-th power of the maximal ideal of a finite place has absolute
value at most `N ^ (-a)` at this place, where `N` is the norm of the maximal ideal. -/
theorem apply_le_of_mem_maximalIdeal_pow (w : FinitePlace K) (a : ℕ) {z : 𝓞 K}
    (hz : z ∈ w.maximalIdeal.asIdeal ^ a) :
    w (z : K) ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ a := by
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast (one_le_two.trans (two_le_absNorm_maximalIdeal w))
  have hN0 : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := zero_lt_one.trans_le hN
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hspan : Ideal.span {z} ≠ 0 := mt Submodule.span_singleton_eq_bot.mp hz0
    have hfin : FiniteMultiplicity w.maximalIdeal.asIdeal (Ideal.span {z}) :=
      FiniteMultiplicity.of_not_isUnit
        (mt Ideal.isUnit_iff.1 w.maximalIdeal.isPrime.ne_top) hspan
    have hle : a ≤ multiplicity w.maximalIdeal.asIdeal (Ideal.span {z}) :=
      hfin.le_multiplicity_of_pow_dvd (Ideal.dvd_span_singleton.2 hz)
    have h := w.apply_mul_absNorm_pow_eq_one hz0
    rw [inv_pow, eq_inv_of_mul_eq_one_left h]
    exact inv_anti₀ (pow_pos hN0 a) (pow_le_pow_right₀ hN hle)

/-- An algebraic integer is an `S`-integer, for every set `S` of finite places. -/
theorem isSInteger_coe (S : Finset (FinitePlace K)) (z : 𝓞 K) : IsSInteger K S (z : K) :=
  fun w _ => (w.norm_embedding_eq (z : K)) ▸ FinitePlace.norm_le_one K w.maximalIdeal z

/-- For an integer `q > 1`, every real `y ≥ 1` has a power of `q` between `y` and `q * y`. -/
theorem exists_pow_between {q : ℕ} (hq : 1 < q) {y : ℝ} (hy : 1 ≤ y) :
    ∃ a : ℕ, y ≤ (q : ℝ) ^ a ∧ (q : ℝ) ^ a ≤ q * y := by
  classical
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hex : ∃ a : ℕ, y ≤ (q : ℝ) ^ a := (pow_unbounded_of_one_lt y hq').imp fun _ h => h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]
    nlinarith
  · have hlt : ¬ y ≤ (q : ℝ) ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    obtain ⟨b, hb⟩ : ∃ b, Nat.find hex = b + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hb] at hlt ⊢
    rw [Nat.add_sub_cancel] at hlt
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (not_le.1 hlt).le (zero_le_one.trans hq'.le)

end SUnitEquation
