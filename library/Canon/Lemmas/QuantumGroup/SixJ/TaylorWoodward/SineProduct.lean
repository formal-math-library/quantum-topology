import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.QuantumGamma
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Products of sines

The values of the interpolated quantum factorial at integers, its behaviour under conjugation, and
`∏ sin (π m / r) = r / 2 ^ (r - 1)` over `1 ≤ m < r`.
-/

noncomputable section

open Filter Topology Complex Finset

namespace QuantumGroup.SixJAsymptotic

variable {r n : ℕ}

/-- The product of `sin (π m / r)` over `1 ≤ m ≤ n`. -/
def sineProd (r n : ℕ) : ℝ := ∏ m ∈ range n, Real.sin (Real.pi * (m + 1) / r)

theorem sineProd_pos (h : n < r) : 0 < sineProd r n := by
  refine prod_pos fun m hm => Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · have : (0 : ℝ) < r := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le n) h
    positivity
  · have h1 : ((m : ℝ) + 1) < r := by exact_mod_cast (by rw [mem_range] at hm; omega : m + 1 < r)
    rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])]
    nlinarith [Real.pi_pos]

theorem natCast_add_one_mem_levelStrip (h : n + 1 < r) : (n : ℂ) + 1 ∈ levelStrip r := by
  show |((n : ℂ) + 1).re| < r
  rw [add_re, natCast_re, one_re, abs_of_nonneg (by positivity)]
  exact_mod_cast h

/-- At a positive integer the inverse `Γ`-function inverts the product of sines. -/
theorem invGamma_natCast_add_one (h : n + 1 < r) :
    invGamma r (n + 1) * sineProd r n = r / Real.pi := by
  induction n with
  | zero => simpa [sineProd] using invGamma_one (r := r) (by omega)
  | succ n ih =>
    rw [← ih (by omega), invGamma_eq_sin_mul (natCast_add_one_mem_levelStrip (by omega : n + 1 < r))
      (by exact_mod_cast natCast_add_one_mem_levelStrip h), sineProd, prod_range_succ, ← sineProd]
    push_cast
    ring

/-- The inverse `Γ`-function vanishes at the integers `≤ 0`. -/
theorem invGamma_neg_natCast (r n : ℕ) : invGamma r (-n) = 0 := by
  simp [invGamma, Gamma_neg_nat_eq_zero]

/-- The inverse `Γ`-function commutes with conjugation. -/
theorem invGamma_conj {z : ℂ} (hz : z ∈ levelStrip r) :
    invGamma r ((starRingEnd ℂ) z) = (starRingEnd ℂ) (invGamma r z) := by
  have hz' : (starRingEnd ℂ) z ∈ levelStrip r := by
    show |((starRingEnd ℂ) z).re| < r
    rw [conj_re]; exact hz
  have hterm : ∀ m, exp (corrTerm r ((starRingEnd ℂ) z) m) =
      (starRingEnd ℂ) (exp (corrTerm r z m)) := fun m => by
    rw [exp_corrTerm hz' m, exp_corrTerm hz m]
    simp only [map_mul, map_div₀, ← exp_conj, map_neg, map_sub, map_add, map_ofNat, map_one,
      conj_ofReal, map_natCast, ← Gamma_conj]
  have hexp : exp (gammaCorr r ((starRingEnd ℂ) z)) = (starRingEnd ℂ) (exp (gammaCorr r z)) := by
    refine tendsto_nhds_unique (hasSum_corrTerm hz').cexp.tendsto_prod_nat ?_
    simp only [Function.comp_apply, hterm, ← map_prod]
    exact (continuous_conj.tendsto _).comp (hasSum_corrTerm hz).cexp.tendsto_prod_nat
  rw [invGamma, invGamma, exp_sub, exp_sub, hexp]
  simp only [map_mul, map_div₀, ← exp_conj, map_neg, conj_ofReal, map_inv₀, ← Gamma_conj]

/-- `∏ sin (π m / r) = r / 2 ^ (r - 1)`. -/
theorem sineProd_self : sineProd (n + 1) n = (n + 1 : ℝ) / 2 ^ n := by
  set θ : ℕ → ℝ := fun m => Real.pi * (m + 1) / (n + 1 : ℕ) with hθ
  have hμ := Complex.isPrimitiveRoot_exp (n + 1) n.succ_ne_zero
  set μ := exp (2 * Real.pi * I / (n + 1 : ℕ))
  have key : ∀ m ∈ range n, ‖1 - μ ^ (m + 1)‖ = 2 * Real.sin (θ m) := fun m hm => by
    have hs : 0 ≤ Real.sin (θ m) := by
      have h1 : ((m : ℝ) + 1) ≤ (n + 1 : ℕ) := by
        exact_mod_cast (by rw [mem_range] at hm; omega : m + 1 ≤ n + 1)
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [hθ, div_le_iff₀ (by positivity)]
      gcongr
    rw [norm_sub_rev, show μ ^ (m + 1) = exp (I * ((2 * θ m : ℝ) : ℂ)) by
      simp only [μ, θ, ← exp_nat_mul]; push_cast; ring_nf,
      norm_exp_I_mul_ofReal_sub_one, show 2 * θ m / 2 = θ m by ring, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hs, abs_two]
  have := congrArg (‖·‖) hμ.prod_one_sub_pow_eq_order
  rw [norm_prod, prod_congr rfl key, prod_mul_distrib, prod_const, card_range] at this
  rw [eq_div_iff (by positivity), mul_comm]
  refine this.trans ?_
  rw [← Nat.cast_succ, Complex.norm_natCast]
  push_cast
  ring

/-- The product up to `n + 1` in terms of the product up to its reflection. -/
theorem sineProd_mul_sineProd_reflect (h : n < r) :
    sineProd r n * sineProd r (r - 1 - n) = sineProd r (r - 1) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le n) h
  have hsplit : sineProd r (r - 1) = sineProd r n *
      ∏ k ∈ range (r - 1 - n), Real.sin (Real.pi * ((n + k : ℕ) + 1) / r) := by
    rw [sineProd, sineProd, ← prod_range_add, show n + (r - 1 - n) = r - 1 by omega]
  rw [hsplit, sineProd]
  congr 1
  rw [sineProd, ← prod_range_reflect]
  refine prod_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [← Real.sin_pi_sub]
  congr 1
  rw [Nat.cast_sub (by omega : k ≤ r - 1 - n - 1), Nat.cast_sub (by omega : 1 ≤ r - 1 - n),
    Nat.cast_sub (by omega : n ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]
  push_cast
  field_simp
  ring

end QuantumGroup.SixJAsymptotic
