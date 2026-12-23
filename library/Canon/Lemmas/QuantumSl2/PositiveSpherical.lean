/-
The pivotal structure of the quotient category of quantum `sl₂` as a positive spherical
structure.
-/
import Canon.Lemmas.QuantumSl2.GaussSum
import Canon.Lemmas.QuantumSl2.Ribbon
import Canon.Lemmas.TensorCat.PositiveSphericalTwist

/-!
# Positive spherical structures on the quotient category of quantum `sl₂`

When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the quotient category of quantum `sl₂`
is a fusion category with the fusion rules of the Ising categories, and its simple objects have
the dimensions `1`, `[2]_q = s ^ 2 + s ^ (-2)`, `1` for its pivotal structure; `[2]_q` is a
square root of `2`.

* `QuantumSl2.FundamentalQuotient.isPositiveSpherical_four_iff`: the pivotal structure of the
  quotient category is a positive spherical structure for an embedding `ϕ` of the real
  cyclotomic numbers into `ℝ` exactly when `[2]_q` is a real cyclotomic number whose image
  under `ϕ` is positive.
* `QuantumSl2.FundamentalQuotient.isPositiveSpherical_of_eq_exp_iff_exists`,
  `QuantumSl2.FundamentalQuotient.isPositiveSpherical_of_eq_exp_iff`: over the complex numbers,
  for `s = exp(2πi a/16)` with `a` odd, `[2]_q = 2 cos(πa/4)`, and the structure is positive for
  the inclusion of the real cyclotomic numbers into `ℝ` exactly when `cos(πa/4) > 0`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace QuantumSl2

open CategoryTheory MonoidalCategory TensorCat QuantumGroup

namespace FundamentalQuotient

section Four

universe u

variable {k : Type u} [Field k] {s : kˣ}

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the pivotal structure of the
quotient category of quantum `sl₂` is a positive spherical structure for an embedding `ϕ` of
the real cyclotomic numbers into `ℝ` exactly when the dimension `[2]_q = s ^ 2 + s ^ (-2)` of
the fundamental object is a real cyclotomic number whose image under `ϕ` is positive. -/
theorem isPositiveSpherical_four_iff (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)
    (ϕ : maxCyclotomicReal k →+* ℝ) :
    IsPositiveSpherical ϕ (FundamentalQuotient s) ↔
      ∃ z : maxCyclotomicReal k, (z : k) = (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ ∧ 0 < ϕ z := by
  have hℓ : 2 ≤ 4 := by norm_num
  have hF := isFusion hℓ hs
  have hR : IsRibbon (pivotalTwist (FundamentalQuotient s) pivotalIso pivotalIso_naturality) :=
    twist_eq_pivotalTwist s ▸ isRibbon_twist hℓ hs
  have hS : IsSpherical (FundamentalQuotient s) := isSpherical_of_isRibbon_pivotalTwist hR
  have h2 : qInt (s ^ 2) 2 = (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ := by
    rw [qInt_two]
    simp
  have hdim : ∀ n, n < 4 →
      PivotalCategoryB.scalarDim k (weylSeq hℓ hs n) = qInt (s ^ 2) ((n : ℤ) + 1) := by
    intro n hn
    have hi := isFundamentalSummand_weylModule_of_lt hℓ hs hn
    rw [← ribbonScalarDim_pivotalTwist k, ← twist_eq_pivotalTwist, weylSeq_eq hℓ hs hn hi,
      ribbonScalarDim_twist_weyl hℓ hs hi]
  rw [isPositiveSpherical_iff_forall_simple]
  constructor
  · rintro ⟨-, -, h⟩
    obtain ⟨z, hz, hpos⟩ := h (weylSeq hℓ hs 1) (simple_weylSeq hℓ hs 1 (by norm_num))
    refine ⟨z, ?_, hpos⟩
    rw [hz, hdim 1 (by norm_num), show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, h2]
  · rintro ⟨z, hz, hpos⟩
    refine ⟨hF, hS, fun X hX => ?_⟩
    obtain ⟨n, hn, ⟨e⟩⟩ := exists_weylSeq_iso_of_simple hℓ hs X hX
    rw [PivotalCategoryB.scalarDim_eq_of_iso k e, hdim n (by omega)]
    have hn3 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn3 with rfl | rfl | rfl
    · refine ⟨1, ?_, by rw [map_one]; exact one_pos⟩
      rw [show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num, qInt_one]
      rfl
    · refine ⟨z, ?_, hpos⟩
      rw [hz, show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, h2]
    · refine ⟨1, ?_, by rw [map_one]; exact one_pos⟩
      rw [show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, qInt_three_of_four hs]
      rfl

end Four

section Complex

open Complex

variable {s : ℂˣ} {a : ℕ}

/-- For `s = exp(2πi a/16)` with `a` odd, the pivotal structure of the quotient category of
quantum `sl₂` is a positive spherical structure for an embedding `ϕ` of the real cyclotomic
numbers into `ℝ` exactly when the dimension `[2]_q = 2 cos(πa/4)` of the fundamental object is
a real cyclotomic number whose image under `ϕ` is positive. -/
theorem isPositiveSpherical_of_eq_exp_iff_exists (ha : Odd a)
    (hs : (s : ℂ) = exp (2 * Real.pi * I * a / 16)) (ϕ : maxCyclotomicReal ℂ →+* ℝ) :
    IsPositiveSpherical ϕ (FundamentalQuotient s) ↔
      ∃ z : maxCyclotomicReal ℂ,
        (z : ℂ) = ((2 * Real.cos (Real.pi * a / 4) : ℝ) : ℂ) ∧ 0 < ϕ z := by
  have e : (s : ℂ) ^ 2 + ((s : ℂ) ^ 2)⁻¹ = ((2 * Real.cos (Real.pi * a / 4) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cos, ofReal_ofNat, two_cos, hs, ← exp_nat_mul, ← exp_neg]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  rw [isPositiveSpherical_four_iff (isPrimitiveRoot_pow_four_of_eq_exp ha hs), e]

/-- For `s = exp(2πi a/16)` with `a` odd, the pivotal structure of the quotient category of
quantum `sl₂`, whose twist is the twist of the category, is a positive spherical structure, for
the inclusion of the real cyclotomic numbers into `ℝ`, exactly when the dimension
`[2]_q = 2 cos(πa/4)` of the fundamental object is positive. -/
theorem isPositiveSpherical_of_eq_exp_iff (ha : Odd a)
    (hs : (s : ℂ) = exp (2 * Real.pi * I * a / 16)) :
    IsPositiveSpherical maxCyclotomicReal.toReal (FundamentalQuotient s) ↔
      0 < Real.cos (Real.pi * a / 4) := by
  rw [← isPositiveTwist_twist_of_eq_exp_iff ha hs, twist_eq_pivotalTwist]
  exact isPositiveSpherical_toReal_iff_isPositiveTwist_pivotalTwist

end Complex

end FundamentalQuotient

end QuantumSl2
