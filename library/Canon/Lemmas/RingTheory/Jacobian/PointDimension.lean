/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz

/-!
# The dimension of affine space at a point

Every maximal ideal of the polynomial ring in `n` variables over a field has height `n`
(`MvPolynomial.height_eq_natCard_of_isMaximal`): a maximal ideal of `R[X]` over the Jacobson
ring `R` lies over a maximal ideal of `R`, whose height is smaller by one.  In particular the
local ring of affine space at a point has dimension the number of variables
(`MvPolynomial.ringKrullDim_localization_vanishingIdeal_singleton`).
-/

namespace MvPolynomial

variable {k : Type*} [Field k]

/-- A maximal ideal of the polynomial ring in finitely many variables over a field has height
the number of variables. -/
theorem height_eq_natCard_of_isMaximal {σ : Type*} [Finite σ] (M : Ideal (MvPolynomial σ k))
    [M.IsMaximal] : M.height = Nat.card σ := by
  induction σ using Finite.induction_empty_option with
  | @of_equiv α β e H =>
    have hmax : (M.comap (renameEquiv k e).toRingEquiv).IsMaximal :=
      Ideal.comap_isMaximal_of_equiv _
    rw [← Nat.card_congr e, ← H (M.comap (renameEquiv k e).toRingEquiv)]
    exact ((renameEquiv k e).toRingEquiv.height_comap M).symm
  | h_empty =>
    have h1 : (M.height : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial PEmpty k) :=
      Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
    simpa using h1
  | @h_option α _ IH =>
    set e := (optionEquivLeft k α).toRingEquiv
    set M' : Ideal (Polynomial (MvPolynomial α k)) := M.comap e.symm
    have hM'max : M'.IsMaximal := Ideal.comap_isMaximal_of_equiv _
    have hp : (M'.comap (Polynomial.C : MvPolynomial α k →+* _)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing M'
    have h1 : M'.height = (M'.under (MvPolynomial α k)).height + 1 :=
      Polynomial.height_eq_height_add_one _ M'
    have h2 : (M'.under (MvPolynomial α k)).height = Nat.card α := IH _
    rw [← e.symm.height_comap M, h1, h2]
    simp [Nat.card_eq_fintype_card]

/-- The local ring of affine space at a point has dimension the number of variables. -/
theorem ringKrullDim_localization_vanishingIdeal_singleton {σ : Type*} [Fintype σ] (x : σ → k) :
    ringKrullDim (Localization.AtPrime (vanishingIdeal k ({x} : Set (σ → k)))) =
      (Fintype.card σ : ℕ) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (vanishingIdeal k ({x} : Set (σ → k))),
    height_eq_natCard_of_isMaximal, Nat.card_eq_fintype_card]
  rfl

end MvPolynomial
