/-
The Jones polynomial and the normalized coloured Jones polynomial of the first colour.
-/
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.LinkPoly.ColoredJonesLoop
import Canon.Lemmas.LinkPoly.Iso
import Canon.LinkPoly.Jones
import Canon.LinkPoly.NormalizedColoredJones

/-!
# The first normalized coloured Jones polynomial

On the fundamental representation the normalized coloured Jones polynomial is the Jones polynomial.

## Main result

* `SharedLemmasB.normalizedColoredJones_one`: the two polynomials of a diagram agree, for a link up
  to the sign that depends on the number of its components.
-/

open Diagram LaurentPolynomial LinkPoly

namespace SharedLemmasB

/-- **The Jones polynomial as a coloured one.**  For an oriented diagram with `k` components, at
least one, the normalized coloured Jones polynomial of the fundamental representation is
`(-1) ^ (k + 1)` times the Jones polynomial with `A ^ (-2)` in place of `t ^ (1 / 2)`. -/
theorem normalizedColoredJones_one (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    normalizedColoredJones D o 1 = (-1) ^ (Fintype.card D.Component + 1) *
      eval₂ (Int.castRingHom (RatFunc ℚ)) ((Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ ^ 2)
        (jones D o) := by
  set A : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with hA
  have hV : jonesAt (A⁻¹ ^ 2) D o = eval₂ (Int.castRingHom (RatFunc ℚ)) (A⁻¹ ^ 2) (jones D o) :=
    (eval₂_jonesSum _ D o).symm
  have hJ : (-(A : RatFunc ℚ) ^ 2 - ((A⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) *
      jonesAt (A⁻¹ ^ 2) D o = _ := delta_mul_jonesSum A (A⁻¹ ^ 2) rfl D o h
  have h2 : coloredJonesAt A D o 2 = _ := coloredJonesSum_two A D o
  obtain ⟨e, r, hi⟩ := (PD.iso_iff _ _).1 D.cable_one_iso
  have hw : (-A⁻¹ ^ 3) ^ D.writhe o = (-A ^ 3) ^ (-D.writhe o) := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_pow]
  rw [bracketAt_eq_of_isIsoVia A hi, hw, mul_right_comm, ← hJ, hV] at h2
  have hc : toRatFunc (coloredJones D o 2) = coloredJonesAt A D o 2 := by
    rw [← eval₂_coloredJones, toRatFunc, Subsingleton.elim (algebraMap ℤ (RatFunc ℚ))]
  have h1 : coloredJonesOfClass D o (Polynomial.Chebyshev.S (RatFunc ℚ) ((1 : ℕ) : ℤ)) =
      toRatFunc (coloredJones D o 2) := by
    have hb : repClassBasis 1 = Polynomial.Chebyshev.S (RatFunc ℚ) ((1 : ℕ) : ℤ) :=
      Polynomial.Sequence.basis_eq_self _ _ 1
    rw [← hb]
    exact Module.Basis.constr_basis _ _ _ _
  have hA0 : -(A : RatFunc ℚ) ^ 2 - ((A⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 0 := by
    have h0 : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := fun h3 => by
      simpa using congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 2) h3
    have h3 := toRatFunc_ne_zero h0
    rwa [map_sub, map_neg, toRatFunc_T, toRatFunc_T, zpow_neg, ← inv_zpow, zpow_ofNat,
      zpow_ofNat] at h3
  have hs : ∑ j ∈ Finset.range (1 + 1), (RatFunc.X : RatFunc ℚ) ^ (4 * (j : ℤ) - 2 * (1 : ℕ)) =
      -(-(A : RatFunc ℚ) ^ 2 - ((A⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, Units.val_inv_eq_inv_val, inv_pow]
    norm_num [hA, zpow_neg]
  rw [normalizedColoredJones, ← Polynomial.smul_eq_C_mul, map_smul, h1, hc, h2, smul_eq_mul, hs]
  field_simp
  ring

end SharedLemmasB
