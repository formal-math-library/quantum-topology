/-
Pseudo-inverses from hermitian homotopy equivalences of ungraded differential modules.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Hermitian homotopy equivalences in a star ring

In a star ring containing the rationals let `d` square to zero and let hermitian `φ`, `ψ` commute
with it: `d⋆ φ = φ d`, `d ψ = ψ d⋆`.  If `ψ φ` is chain homotopic to `1`, then the homotopy can be
corrected so that the block element `[[φ, d⋆], [d, 0]]` has the pseudo-inverse
`[[ψ, h], [h⋆, x]]`; and if `φ ψ φ` is chain homotopic to `φ` only, `ψ φ ψ` improves `ψ` so that
both homotopies exist.

## Main results

* `TopologicalFour.LTwo.HermitianEquiv.exists_correction`: the corrected homotopy.
* `TopologicalFour.LTwo.HermitianPair.improve`: the improvement of a homotopy pseudo-inverse.
-/

namespace TopologicalFour.LTwo

variable {M : Type*} [Ring M] [StarRing M] [Algebra ℚ M]

/-- Hermitian `φ`, `ψ` commuting with the differential `d` in the twisted sense. -/
structure HermitianPair (d φ ψ : M) : Prop where
  /-- The differential squares to zero. -/
  mul_dd : d * d = 0
  /-- `φ` is hermitian. -/
  star_φ : star φ = φ
  /-- `ψ` is hermitian. -/
  star_ψ : star ψ = ψ
  /-- `φ` is a chain map to the dual. -/
  chain_φ : star d * φ = φ * d
  /-- `ψ` is a chain map from the dual. -/
  chain_ψ : d * ψ = ψ * star d

/-- The data of a hermitian homotopy equivalence: `ψ φ + d h + h d = 1`. -/
structure HermitianEquiv (d φ ψ h : M) : Prop extends HermitianPair d φ ψ where
  /-- `h` is a homotopy from `ψ φ` to the identity. -/
  homotopy : ψ * φ + d * h + h * d = 1

omit [Algebra ℚ M] in
/-- The improvement `ψ φ ψ` of a homotopy pseudo-inverse, with its two homotopies. -/
theorem HermitianPair.improve {d φ ψ H : M} (h : HermitianPair d φ ψ)
    (hH : φ * ψ * φ - φ = star d * H + H * d) :
    HermitianPair d φ (ψ * φ * ψ) ∧
      φ * (ψ * φ * ψ) * φ - φ = star d * (H * ψ * φ + H) + (H * ψ * φ + H) * d ∧
      ψ * φ * ψ * φ * (ψ * φ * ψ) - ψ * φ * ψ =
        d * (ψ * (H * ψ * φ + H) * ψ) + ψ * (H * ψ * φ + H) * ψ * star d := by
  have hd : d * (ψ * φ) = ψ * φ * d := by
    rw [← mul_assoc, h.chain_ψ, mul_assoc, h.chain_φ, mul_assoc]
  have h1 : φ * (ψ * φ * ψ) * φ - φ = star d * (H * ψ * φ + H) + (H * ψ * φ + H) * d := by
    have e : φ * (ψ * φ * ψ) * φ - φ =
        (φ * ψ * φ - φ) * (ψ * φ) + (φ * ψ * φ - φ) := by
      simp only [sub_mul, mul_assoc]
      abel
    have e' : H * d * (ψ * φ) = H * ψ * φ * d := by
      rw [mul_assoc H d, hd]
      simp only [mul_assoc]
    rw [e, hH, add_mul, e']
    simp only [mul_add, add_mul, mul_assoc]
    abel
  refine ⟨⟨h.mul_dd, h.star_φ, ?_, h.chain_φ, ?_⟩, h1, ?_⟩
  · simp only [star_mul, h.star_φ, h.star_ψ, mul_assoc]
  · calc d * (ψ * φ * ψ) = d * (ψ * φ) * ψ := by rw [← mul_assoc]
      _ = ψ * φ * (d * ψ) := by rw [hd, mul_assoc]
      _ = ψ * φ * ψ * star d := by rw [h.chain_ψ, ← mul_assoc]
  · calc ψ * φ * ψ * φ * (ψ * φ * ψ) - ψ * φ * ψ
          = ψ * (φ * (ψ * φ * ψ) * φ - φ) * ψ := by
          simp only [mul_sub, sub_mul, mul_assoc]
      _ = ψ * star d * (H * ψ * φ + H) * ψ + ψ * (H * ψ * φ + H) * (d * ψ) := by
          rw [h1, mul_add, add_mul]
          simp only [mul_assoc]
      _ = _ := by
          rw [← h.chain_ψ, h.chain_ψ]
          simp only [← h.chain_ψ, mul_assoc]

/-- **Correction of the homotopy.**  For a hermitian homotopy equivalence there are a homotopy
`h'` and a hermitian `x`, built from `h`, `φ` and `ψ`, which make `[[ψ, h'], [h'⋆, x]]` a
pseudo-inverse of `[[φ, d⋆], [d, 0]]`. -/
theorem HermitianEquiv.exists_correction {d φ ψ h : M} (H : HermitianEquiv d φ ψ h) :
    ∃ h' x : M, h' = h - (1 / 2 : ℚ) • (ψ * (φ * h - star h * φ)) ∧
      x = -((1 / 2 : ℚ) • (star h * (φ * h - star h * φ) - (φ * h - star h * φ) * h)) ∧
      star x = x ∧ ψ * φ + d * h' + h' * d = 1 ∧
      φ * ψ * φ + star d * star h' * φ + φ * h' * d + star d * x * d = φ := by
  set g := φ * h - star h * φ with hg
  have hgs : star g = -g := by
    rw [hg, star_sub, star_mul, star_mul, star_star, H.star_φ, neg_sub]
  have hadj : φ * ψ + star h * star d + star d * star h = 1 := by
    have := congrArg star H.homotopy
    simpa only [star_add, star_mul, H.star_φ, H.star_ψ, star_one] using this
  have hgd : star d * g + g * d = 0 := by
    have e : φ * (ψ * φ + d * h + h * d) = (φ * ψ + star h * star d + star d * star h) * φ := by
      rw [H.homotopy, hadj, mul_one, one_mul]
    have e1 : star d * g + g * d = φ * (ψ * φ + d * h + h * d) -
        (φ * ψ + star h * star d + star d * star h) * φ := by
      simp only [hg, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, ← H.chain_φ]
      simp only [← mul_assoc, H.chain_φ]
      abel
    rw [e1, e, sub_self]
  have hgd1 : g * d = -(star d * g) := eq_neg_of_add_eq_zero_right hgd
  have hgd2 : star d * g = -(g * d) := eq_neg_of_add_eq_zero_left hgd
  have hψg : d * (ψ * g) + ψ * g * d = 0 := by
    rw [← mul_assoc, H.chain_ψ, mul_assoc, mul_assoc, ← mul_add, hgd, mul_zero]
  set y := (1 / 2 : ℚ) • (star h * g - g * h) with hy
  have hys : star y = y := by
    rw [hy, ← starAddEquiv_apply, map_rat_smul, starAddEquiv_apply, star_sub, star_mul, star_mul,
      star_star, hgs, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]
  set h' := h - (1 / 2 : ℚ) • (ψ * g) with hh'
  have hhom : ψ * φ + d * h' + h' * d = 1 := by
    calc ψ * φ + d * h' + h' * d
        = ψ * φ + d * h + h * d - (1 / 2 : ℚ) • (d * (ψ * g) + ψ * g * d) := by
          simp only [hh', mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
          module
      _ = 1 := by rw [hψg, smul_zero, sub_zero, H.homotopy]
  have hg' : φ * h' - star h' * φ = star d * y - y * d := by
    have hs : star h' = star h + (1 / 2 : ℚ) • (g * ψ) := by
      rw [hh', star_sub, ← starAddEquiv_apply ((1 / 2 : ℚ) • _), map_rat_smul,
        starAddEquiv_apply, star_mul, hgs, H.star_ψ, neg_mul, smul_neg, sub_neg_eq_add]
    have e1 : φ * ψ * g = g - star h * star d * g - star d * star h * g := by
      have := congrArg (· * g) hadj
      simp only [add_mul, one_mul] at this
      calc φ * ψ * g = (φ * ψ * g + star h * star d * g + star d * star h * g) -
            star h * star d * g - star d * star h * g := by abel
        _ = _ := by rw [this]
    have e2 : g * ψ * φ = g - g * d * h - g * h * d := by
      have := congrArg (g * ·) H.homotopy
      simp only [mul_add, mul_one, ← mul_assoc] at this
      calc g * ψ * φ = (g * ψ * φ + g * d * h + g * h * d) - g * d * h - g * h * d := by abel
        _ = _ := by rw [this]
    have e3 : star h * star d * g = -(star h * g * d) := by
      rw [mul_assoc, hgd2, mul_neg, mul_assoc]
    have e4 : g * d * h = -(star d * g * h) := by rw [hgd1, neg_mul]
    calc φ * h' - star h' * φ = g - (1 / 2 : ℚ) • (φ * ψ * g + g * ψ * φ) := by
          rw [hs, hh', mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc φ]
          conv_rhs => arg 1; rw [hg]
          module
      _ = star d * y - y * d := by
          simp only [e1, e2, e3, e4, hy, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
            ← mul_assoc]
          module
  clear_value h' y
  refine ⟨h', -y, rfl, rfl, by rw [star_neg, hys], hhom, ?_⟩
  have e1 : φ * ψ * φ = φ - φ * d * h' - φ * h' * d := by
    have := congrArg (φ * ·) hhom
    simp only [mul_add, mul_one, ← mul_assoc] at this
    calc φ * ψ * φ = (φ * ψ * φ + φ * d * h' + φ * h' * d) - φ * d * h' - φ * h' * d := by abel
      _ = _ := by rw [this]
  have e2 : star d * (φ * h' - star h' * φ) = -(star d * y * d) := by
    rw [hg', mul_sub, ← mul_assoc, ← star_mul, H.mul_dd, star_zero, zero_mul, zero_sub,
      ← mul_assoc]
  have e3 : φ * d * h' = star d * (φ * h') := by rw [← mul_assoc, H.chain_φ]
  rw [e1, e3, mul_neg, neg_mul, ← e2, mul_sub, mul_assoc (star d) (star h') φ]
  abel

end TopologicalFour.LTwo
