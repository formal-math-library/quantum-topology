/-
Geometric series in fields of Hahn series, and Hahn series with restricted coefficients.
-/
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Geometric series in fields of Hahn series

For a positive exponent `g`, the inverse of `1 - X ^ g` in a field of Hahn series is the sum of
all powers of `X ^ g`.  This file computes its coefficients, gives the recursion for the
coefficients of a quotient by `1 - X ^ g`, and shows that the Hahn series with coefficients in a
given subsemiring and exponents in a given additive submonoid form a subsemiring.
-/

namespace HahnSeries

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {R : Type*} [Field R]

omit [IsOrderedAddMonoid Γ] in
/-- For a positive exponent `g`, the Hahn series `1 - X ^ g` is not zero. -/
theorem one_sub_single_ne_zero {g : Γ} (hg : 0 < g) : (1 - single g (1 : R)) ≠ 0 := by
  intro h
  have := congrArg (fun x => x.coeff 0) h
  simp [hg.ne] at this

/-- For a positive exponent `g`, the inverse of `1 - X ^ g` is the sum of all powers of
`X ^ g`. -/
theorem inv_one_sub_single {g : Γ} (hg : 0 < g) :
    (1 - single g (1 : R))⁻¹ = (SummableFamily.powers (single g (1 : R))).hsum := by
  have hpos : 0 < (single g (1 : R)).orderTop := by
    rw [orderTop_single one_ne_zero]
    exact_mod_cast hg
  exact (eq_inv_of_mul_eq_one_right (SummableFamily.one_sub_self_mul_hsum_powers hpos)).symm

/-- For a positive exponent `g`, the coefficients of the inverse of `1 - X ^ g` are `1` at the
multiples `n • g` of `g` by natural numbers `n`, and `0` elsewhere. -/
theorem coeff_inv_one_sub_single {g : Γ} (hg : 0 < g) (b : Γ)
    [Decidable (∃ n : ℕ, b = n • g)] :
    ((1 - single g (1 : R))⁻¹).coeff b = if ∃ n : ℕ, b = n • g then 1 else 0 := by
  have hpos : 0 < (single g (1 : R)).orderTop := by
    rw [orderTop_single one_ne_zero]
    exact_mod_cast hg
  rw [inv_one_sub_single hg, SummableFamily.coeff_hsum]
  simp only [SummableFamily.powers_of_orderTop_pos hpos, single_pow, one_pow, coeff_single]
  split_ifs with h
  · obtain ⟨n₀, rfl⟩ := h
    rw [finsum_eq_single _ n₀]
    · simp
    · intro n hn
      rw [if_neg]
      intro h
      rcases lt_or_gt_of_ne hn with h' | h'
      · exact (nsmul_lt_nsmul_left hg h').ne' h
      · exact (nsmul_lt_nsmul_left hg h').ne h
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro n
    rw [if_neg]
    exact fun h' => h ⟨n, h'⟩

/-- Dividing a Hahn series `x` by `1 - X ^ g`, for a positive exponent `g`: the coefficient of
the quotient at `b` is the coefficient of `x` at `b` plus the coefficient of the quotient at
`b - g`. -/
theorem coeff_mul_inv_one_sub_single (x : HahnSeries Γ R) {g : Γ} (hg : 0 < g) (b : Γ) :
    (x * (1 - single g (1 : R))⁻¹).coeff b =
      x.coeff b + (x * (1 - single g (1 : R))⁻¹).coeff (b - g) := by
  have h : x * (1 - single g (1 : R))⁻¹ =
      x + x * (1 - single g (1 : R))⁻¹ * single g (1 : R) := by
    have hu := one_sub_single_ne_zero (R := R) hg
    have h1 : x * (1 - single g (1 : R))⁻¹ * (1 - single g (1 : R)) = x := by
      rw [mul_assoc, inv_mul_cancel₀ hu, mul_one]
    calc x * (1 - single g (1 : R))⁻¹
        = x * (1 - single g (1 : R))⁻¹ * (1 - single g (1 : R)) +
            x * (1 - single g (1 : R))⁻¹ * single g (1 : R) := by
          rw [← mul_add, sub_add_cancel, mul_one]
      _ = x + x * (1 - single g (1 : R))⁻¹ * single g (1 : R) := by rw [h1]
  conv_lhs => rw [h]
  rw [coeff_add, coeff_mul_single, mul_one]

/-- The Hahn series all of whose coefficients lie in a subsemiring `S` of the coefficient field
and all of whose exponents lie in an additive submonoid `L` form a subsemiring. -/
def coeffSubsemiring (S : Subsemiring R) (L : AddSubmonoid Γ) :
    Subsemiring (HahnSeries Γ R) where
  carrier := {x | ∀ g, x.coeff g ∈ S ∧ (x.coeff g ≠ 0 → g ∈ L)}
  one_mem' := by
    intro g
    rw [coeff_one]
    split_ifs with h
    · exact ⟨one_mem S, fun _ => h ▸ zero_mem L⟩
    · exact ⟨zero_mem S, fun h' => absurd rfl h'⟩
  zero_mem' := fun g => ⟨zero_mem S, fun h' => absurd rfl h'⟩
  add_mem' := by
    intro x y hx hy g
    rw [coeff_add]
    refine ⟨add_mem (hx g).1 (hy g).1, fun h => ?_⟩
    by_cases hxg : x.coeff g = 0
    · rw [hxg, zero_add] at h
      exact (hy g).2 h
    · exact (hx g).2 hxg
  mul_mem' := by
    intro x y hx hy g
    rw [coeff_mul]
    constructor
    · exact sum_mem fun p _ => mul_mem (hx p.1).1 (hy p.2).1
    · intro h
      obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Finset.mem_antidiagonal] at hp
      rw [← hp.2.2]
      exact add_mem ((hx p.1).2 (left_ne_zero_of_mul hne)) ((hy p.2).2 (right_ne_zero_of_mul hne))

/-- A monomial with coefficient in `S` and exponent in `L` lies in the subsemiring of Hahn
series with coefficients in `S` and exponents in `L`. -/
theorem single_mem_coeffSubsemiring {S : Subsemiring R} {L : AddSubmonoid Γ} {g : Γ} {r : R}
    (hr : r ∈ S) (hg : g ∈ L) : single g r ∈ coeffSubsemiring S L := by
  intro b
  rw [coeff_single]
  split_ifs with h
  · exact ⟨hr, fun _ => h ▸ hg⟩
  · exact ⟨zero_mem S, fun h' => absurd rfl h'⟩

/-- For a positive exponent `g` in `L`, the inverse of `1 - X ^ g` lies in the subsemiring of
Hahn series with coefficients in `S` and exponents in `L`. -/
theorem inv_one_sub_single_mem_coeffSubsemiring {S : Subsemiring R} {L : AddSubmonoid Γ} {g : Γ}
    (hg : 0 < g) (hgL : g ∈ L) : (1 - single g (1 : R))⁻¹ ∈ coeffSubsemiring S L := by
  classical
  intro b
  rw [coeff_inv_one_sub_single hg]
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    exact ⟨one_mem S, fun _ => nsmul_mem hgL n⟩
  · exact ⟨zero_mem S, fun h' => absurd rfl h'⟩

end HahnSeries
