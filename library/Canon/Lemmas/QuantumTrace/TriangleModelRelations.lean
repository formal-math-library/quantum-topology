/-
Lê's relations among the corner arcs of the strip without a point of its right edge.
-/
import Canon.Lemmas.QuantumTrace.TrianglePresentation
import Canon.Lemmas.Skein.BigonTriangleStateExchange
import Canon.Lemmas.Skein.BigonOqSL2

/-!
# The relations of the triangle algebra in a model triangle

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge is an ideal triangle.  Its
three boundary edges, in the order in which the boundary orientation meets them, are the lower
right edge `D`, the upper right edge `U` and the left edge `L`; they are numbered `0`, `1`, `2`.
The corner arc `α_k(ε, ε')` of Lê's presentation goes from the edge `k + 1`, with the state `ε`,
to the edge `k`, with the state `ε'`: so `α_0` is the right cap around the removed point, `α_1`
the upper arc and `α_2` the lower arc.

This file derives, from the exchange of heights and of states on the left edge, the three
relations of Lê's presentation (Theorem 4.6 of *Triangular decomposition of skein algebras*)
that mix two different corner arcs, each at the one index `k` at which the two arcs meet on the
left edge, and the two relations between two parallel arcs in the stated skein algebra of the
bigon.  The rotations of the triangle carry them to all indices.

## Main definitions

* `Skein.BigonTriangle.cornerTangle g`, `Skein.BigonTriangle.cornerArc R r g`: the corner arc of
  the model triangle of a generator `g = (k, ε, ε')`, and its class.

## Main statements

* `Skein.BigonTriangle.mk_upperArc_mul_mk_lowerArc_eq`: the exchange of the heights of two ends
  on the left edge, for any states.
* `Skein.BigonTriangle.cornerArc_exchange`, `cornerArc_third`, `cornerArc_fourth`: relations
  (41), (44) and (45) at the indices `1`, `1` and `2`.
* `Skein.Bigon.arcs_second`, `Skein.Bigon.arcs_first`: relations (43) and (42) for the single
  arcs of the bigon.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

/-- The corner arc of the model triangle of the generator `(k, ε, ε')`: for `k = 0` the right
cap around the removed point, from the upper right edge with the state `ε` to the lower right
edge with the state `ε'`; for `k = 1` the upper arc, from the left edge with the state `ε` to the
upper right edge with the state `ε'`; for `k = 2` the lower arc, from the lower right edge with
the state `ε` to the left edge with the state `ε'`. -/
def cornerTangle (g : TriangleGen) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ :=
  ![rightCapTangle fun b => bif b then g.2.1 else g.2.2, upperArc g.2.1 g.2.2,
    lowerArc g.2.2 g.2.1] g.1

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of the corner arc of the model triangle of a generator. -/
def cornerArc (g : TriangleGen) : StatedSkein orientation R r :=
  StatedSkein.mk orientation R r (cornerTangle g)

/-- The corner arc `α_0(ε, ε')` is the right cap. -/
theorem cornerArc_zero (ε ε' : ℤˣ) :
    cornerArc R r (0, ε, ε') =
      StatedSkein.mk orientation R r (rightCapTangle fun b => bif b then ε else ε') :=
  rfl

/-- The corner arc `α_1(ε, ε')` is the upper arc. -/
theorem cornerArc_one (ε ε' : ℤˣ) :
    cornerArc R r (1, ε, ε') = StatedSkein.mk orientation R r (upperArc ε ε') :=
  rfl

/-- The corner arc `α_2(ε, ε')` is the lower arc. -/
theorem cornerArc_two (ε ε' : ℤˣ) :
    cornerArc R r (2, ε, ε') = StatedSkein.mk orientation R r (lowerArc ε' ε) :=
  rfl

/-- **The exchange of the heights of two ends on the left edge.**  The product of the upper arc,
with the states `η₁`, `μ₁`, and the lower arc, with the states `η₀`, `μ₀`, is `r⁻²` times the
product of the lower arc with the states `η₁`, `μ₀` and the upper arc with the states `η₀`, `μ₁`,
plus `r²` times Lê's constant of the states `η₁`, `η₀` times the right cap. -/
theorem mk_upperArc_mul_mk_lowerArc_eq (η₀ η₁ μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk orientation R r (upperArc η₁ μ₁) *
        StatedSkein.mk orientation R r (lowerArc η₀ μ₀) =
      (((r ^ 2 : Rˣ) : R) * TriangleAlgebra.cup R r η₁ η₀) •
          StatedSkein.mk orientation R r (rightCapTangle fun b => bif b then μ₁ else μ₀) +
        (((r ^ 2)⁻¹ : Rˣ) : R) •
          (StatedSkein.mk orientation R r (lowerArc η₁ μ₀) *
            StatedSkein.mk orientation R r (upperArc η₀ μ₁)) := by
  have hinf : Bigon.inftyLabels (Bigon.endLabels ![η₀, η₁] ![μ₀, μ₁]) =
      Bigon.endLabels ![η₁, η₀] ![μ₀, μ₁] := by
    funext j b
    fin_cases j <;> cases b <;> rfl
  have hcap : Bigon.zeroLabels (Bigon.endLabels ![η₀, η₁] ![μ₀, μ₁]) 1 =
      fun b => bif b then μ₁ else μ₀ := by
    funext b
    cases b <;> rfl
  rw [mk_upperArc_mul_mk_lowerArc_eq_mk R r η₀ η₁ μ₀ μ₁ ![0, 1],
    mk_pairTangle_flat R r _ ![0, 1] ![1, 0], hinf,
    ← mk_lowerArc_mul_mk_upperArc_eq_mk R r η₁ η₀ μ₀ μ₁ ![1, 0]]
  congr 1
  rw [mul_smul]
  congr 1
  rcases Int.units_eq_one_or η₁ with rfl | rfl <;> rcases Int.units_eq_one_or η₀ with rfl | rfl
  · rw [mk_capTangle_eq_zero R r _ rfl, TriangleAlgebra.cup, if_pos rfl, zero_smul]
  · rw [mk_capTangle_pos_neg R r _ rfl rfl, hcap, TriangleAlgebra.cup, if_neg (by decide),
      if_pos rfl]
  · rw [mk_capTangle_neg_pos R r _ rfl rfl, hcap, TriangleAlgebra.cup, if_neg (by decide),
      if_neg (by decide), neg_smul, inv_pow]
  · rw [mk_capTangle_eq_zero R r _ rfl, TriangleAlgebra.cup, if_pos rfl, zero_smul]

/-- **The exchange of states on the left edge.**  The product of the lower arc with the state
`-` and the upper arc with the state `+` on the left edge is `r⁴` times the product of the lower
arc with the state `+` and the upper arc with the state `-`, plus `r⁻¹` times the right cap. -/
theorem mk_lowerArc_neg_mul_mk_upperArc_pos (μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk orientation R r (lowerArc (-1) μ₀) *
        StatedSkein.mk orientation R r (upperArc 1 μ₁) =
      ((r ^ 4 : Rˣ) : R) •
          (StatedSkein.mk orientation R r (lowerArc 1 μ₀) *
            StatedSkein.mk orientation R r (upperArc (-1) μ₁)) +
        ((r⁻¹ : Rˣ) : R) •
          StatedSkein.mk orientation R r (rightCapTangle fun b => bif b then μ₁ else μ₀) := by
  rw [mk_lowerArc_mul_mk_upperArc_eq_mk R r (-1) 1 μ₀ μ₁ ![1, 0],
    mk_lowerArc_mul_mk_upperArc_eq_mk R r 1 (-1) μ₀ μ₁ ![1, 0]]
  exact mk_pairTangle_twist_neg_pos R r ![μ₀, μ₁] ![1, 0]

/-- **Relation (41) of Lê's presentation in the model triangle**, at the index `1`: the lower
arc and the upper arc exchange their heights on the left edge. -/
theorem cornerArc_exchange (μ ε μ' ε' : ℤˣ) :
    cornerArc R r (2, μ, ε) * cornerArc R r (1, μ', ε') =
      ((r ^ 2 : Rˣ) : R) • (cornerArc R r (1, ε, ε') * cornerArc R r (2, μ, μ')) -
        (((r ^ 4 : Rˣ) : R) * TriangleAlgebra.cup R r ε μ') • cornerArc R r (0, ε', μ) := by
  have h := mk_upperArc_mul_mk_lowerArc_eq R r μ' ε μ ε'
  have hr : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := Units.mul_inv r
  rw [cornerArc_two, cornerArc_one, cornerArc_one, cornerArc_two, cornerArc_zero]
  simp only [Units.val_pow_eq_pow_val, ← inv_pow] at h ⊢
  linear_combination (norm := module) (-(r : R) ^ 2) • h -
    (((r : R) * ((r⁻¹ : Rˣ) : R) + 1) * hr) •
      (StatedSkein.mk orientation R r (lowerArc ε μ) *
        StatedSkein.mk orientation R r (upperArc μ' ε'))

/-- **Relation (45) of Lê's presentation in the model triangle**, at the index `2`: the lower
arc and the upper arc exchange their states on the left edge. -/
theorem cornerArc_fourth (ε ε' : ℤˣ) :
    cornerArc R r (2, ε, -1) * cornerArc R r (1, 1, ε') =
      ((r ^ 4 : Rˣ) : R) • (cornerArc R r (2, ε, 1) * cornerArc R r (1, -1, ε')) +
        ((r⁻¹ : Rˣ) : R) • cornerArc R r (0, ε', ε) :=
  mk_lowerArc_neg_mul_mk_upperArc_pos R r ε ε'

/-- **Relation (44) of Lê's presentation in the model triangle**, at the index `1`. -/
theorem cornerArc_third (ε ε' : ℤˣ) :
    cornerArc R r (1, -1, ε) * cornerArc R r (2, ε', 1) =
      ((r ^ 4 : Rˣ) : R) • (cornerArc R r (1, 1, ε) * cornerArc R r (2, ε', -1)) -
        ((r ^ 5 : Rˣ) : R) • cornerArc R r (0, ε, ε') := by
  have h1 := mk_upperArc_mul_mk_lowerArc_eq R r 1 (-1) ε' ε
  have h2 := mk_upperArc_mul_mk_lowerArc_eq R r (-1) 1 ε' ε
  have h3 := mk_lowerArc_neg_mul_mk_upperArc_pos R r ε' ε
  have hr : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := Units.mul_inv r
  have c1 : TriangleAlgebra.cup R r (-1) 1 = -((r⁻¹ : Rˣ) : R) ^ 5 := by
    rw [TriangleAlgebra.cup, if_neg (by decide), if_neg (by decide), Units.val_pow_eq_pow_val]
  have c2 : TriangleAlgebra.cup R r 1 (-1) = ((r⁻¹ : Rˣ) : R) := by
    rw [TriangleAlgebra.cup, if_neg (by decide), if_pos rfl]
  rw [cornerArc_two, cornerArc_one, cornerArc_one, cornerArc_two, cornerArc_zero]
  rw [c1] at h1
  rw [c2] at h2
  simp only [Units.val_pow_eq_pow_val, ← inv_pow] at h1 h2 h3 ⊢
  linear_combination (norm := module) h1 + (((r⁻¹ : Rˣ) : R) ^ 2) • h3 - ((r : R) ^ 4) • h2 -
    (((r : R) ^ 5 + ((r⁻¹ : Rˣ) : R) ^ 3 * ((r : R) * ((r⁻¹ : Rˣ) : R) + 1)) * hr) •
      StatedSkein.mk orientation R r (rightCapTangle fun b => bif b then ε else ε')

end BigonTriangle

namespace Bigon

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **Relation (43) of Lê's presentation for the single arcs of the bigon**: the exchange of the
states `-` and `+` of two parallel arcs on the right edge. -/
theorem arcs_second (ε ε' : ℤˣ) :
    arcs R r ![ε] ![-1] * arcs R r ![ε'] ![1] =
      ((r ^ 4 : Rˣ) : R) • (arcs R r ![ε] ![1] * arcs R r ![ε'] ![-1]) -
        algebraMap R (StatedSkein orientation R r)
          (((r ^ 5 : Rˣ) : R) * TriangleAlgebra.cup R r ε ε') := by
  have h := arcs_mul_arcs_pos_neg R r ε' ε
  have hr : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := Units.mul_inv r
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · rw [mk_reflectedCapTangle_same R r _ rfl, smul_zero, add_zero] at h
    rw [h, TriangleAlgebra.cup, if_pos rfl, mul_zero, map_zero, sub_zero]
  · rw [mk_reflectedCapTangle_pos_neg R r _ rfl rfl] at h
    rw [h, TriangleAlgebra.cup, if_neg (by decide), if_pos rfl, Algebra.algebraMap_eq_smul_one]
    simp only [Units.val_pow_eq_pow_val]
    module
  · rw [mk_reflectedCapTangle_neg_pos R r _ rfl rfl] at h
    rw [h, TriangleAlgebra.cup, if_neg (by decide), if_neg (by decide),
      Algebra.algebraMap_eq_smul_one]
    simp only [Units.val_pow_eq_pow_val]
    linear_combination (norm := module)
      (-((r : R) * ((r⁻¹ : Rˣ) : R) * ((r : R) ^ 2 * ((r⁻¹ : Rˣ) : R) ^ 2 + 1) *
        ((r : R) * ((r⁻¹ : Rˣ) : R) + 1)) * hr) • (1 : StatedSkein orientation R r)
  · rw [mk_reflectedCapTangle_same R r _ rfl, smul_zero, add_zero] at h
    rw [h, TriangleAlgebra.cup, if_pos rfl, mul_zero, map_zero, sub_zero]

/-- **Relation (42) of Lê's presentation for the single arcs of the bigon**: the exchange of the
states `-` and `+` of two parallel arcs on the left edge, the image of relation (43) under the
rotation of the bigon. -/
theorem arcs_first (ε ε' : ℤˣ) :
    arcs R r ![-1] ![ε] * arcs R r ![1] ![ε'] =
      ((r ^ 4 : Rˣ) : R) • (arcs R r ![1] ![ε] * arcs R r ![-1] ![ε']) -
        algebraMap R (StatedSkein orientation R r)
          (((r ^ 5 : Rˣ) : R) * TriangleAlgebra.cup R r ε ε') := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_rotate R r
  have h := congrArg ρ (arcs_second R r ε ε')
  rwa [map_mul, map_sub, map_smul, map_mul, AlgHom.commutes, hρ, hρ, hρ, hρ] at h

end Bigon

end Skein
