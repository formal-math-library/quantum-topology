/-
A surgery circle with framing `±1` around a strand: the Hopf diagram at `N = 5`.
-/
import Canon.Lemmas.WRT.SO3PairTools
import Canon.Lemmas.LinkPoly.HopfCable
import Canon.Lemmas.Kirby.HopfDiagram

/-!
# A surgery circle with framing `±1` around a strand

Surgery on an unknot with framing `ε = ±1` which encircles a strand of a link gives the 3-sphere
again, and the strand gets `-ε` full twists.  On the standard code of the Hopf link, with one
component for surgery and the other for the link, the formula for the `SO(3)` invariant must
therefore give the bracket of an unknot whose framing has dropped by `ε`.  This file has the
identity behind it at a root of unity `ζ` of order `10`, where the Kirby colour is
`ω₅ = 1 + ⟨e_1⟩ e_1`, and the linking matrix of a single surgery component.

## Main results

* `WRT.posInertia_submatrix_of_forall_iff`, `WRT.negInertia_submatrix_of_forall_iff`: the
  linking matrix of a single marked component has one positive (negative) eigenvalue when its
  framing is positive (negative), and none otherwise.
* `WRT.eval_twistedColor_of_orderOf_eq_ten`: the value at `-ζ⁴ - ζ⁻⁴` of the Kirby colour `ω₅`
  with the twist `ε = ±1` is `μ_1^(-ε)` times the bracket of the unknot with framing `ε` coloured
  by `ω₅`.
* `WRT.multiBracketAt_hopf_of_orderOf_eq_ten`: the bracket of the Hopf diagram with `ω₅` twisted
  by `ε = ±1` on one component and the core with `k` twists on the other.
-/

open Polynomial

namespace WRT

section Marked

variable (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool)

/-- The linking matrix of a single marked component is the matrix of its framing. -/
theorem submatrix_framedLinkingMatrix_of_subsingleton [Subsingleton {a // c a = true}] :
    (framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _) Subtype.val =
      Matrix.of fun a b : {a // c a = true} => if a = b then f a else 0 := by
  ext a b
  obtain rfl : a = b := Subsingleton.elim a b
  simp [framedLinkingMatrix]

/-- When `x` is the only marked component, the linking matrix of the marked components has one
positive eigenvalue if the framing of `x` is positive and none otherwise. -/
theorem posInertia_submatrix_of_forall_iff {x : D.Component} (hc : ∀ a, c a = true ↔ a = x) :
    (((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).posInertia = if 0 < f x then 1 else 0 := by
  have : Subsingleton {a // c a = true} :=
    ⟨fun a b => Subtype.ext (((hc a).1 a.2).trans ((hc b).1 b.2).symm)⟩
  rw [submatrix_framedLinkingMatrix_of_subsingleton D o f c,
    Matrix.posInertia_map_intCast_of_diag]
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨⟨x, (hc x).2 rfl⟩, h⟩, fun y => Subsingleton.elim _ _⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun a => h (by
      rw [← (hc a.1.1).1 a.1.2]
      exact a.2)⟩

/-- When `x` is the only marked component, the linking matrix of the marked components has one
negative eigenvalue if the framing of `x` is negative and none otherwise. -/
theorem negInertia_submatrix_of_forall_iff {x : D.Component} (hc : ∀ a, c a = true ↔ a = x) :
    (((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).negInertia = if f x < 0 then 1 else 0 := by
  have : Subsingleton {a // c a = true} :=
    ⟨fun a b => Subtype.ext (((hc a).1 a.2).trans ((hc b).1 b.2).symm)⟩
  rw [submatrix_framedLinkingMatrix_of_subsingleton D o f c,
    Matrix.negInertia_map_intCast_of_diag]
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨⟨x, (hc x).2 rfl⟩, h⟩, fun y => Subsingleton.elim _ _⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun a => h (by
      rw [← (hc a.1.1).1 a.1.2]
      exact a.2)⟩

end Marked

section Ten

variable {ζ : ℂˣ}

/-- At a root of unity `ζ` of order `10` the inverse of the twist factor `μ_1 = -ζ³` is `ζ²`. -/
theorem coe_twistFactor_one_zpow_neg_one_of_orderOf_eq_ten (h : orderOf ζ = 10) :
    ((twistFactor ζ 1 ^ (-1 : ℤ) : ℂˣ) : ℂ) = (ζ : ℂ) ^ 2 := by
  obtain ⟨e5, -⟩ := pow_five_of_orderOf_eq_ten h
  rw [zpow_neg_one, Units.val_inv_eq_inv_val, coe_twistFactor_one]
  exact inv_eq_of_mul_eq_one_right (by linear_combination -e5)

/-- The Kirby colour `ω₅ = 1 + ⟨e_1⟩ e_1` with the twist `ε = ±1`, on a circle around a strand:
at a root of unity `ζ` of order `10` its value at `-ζ⁴ - ζ⁻⁴` is `μ_1^(-ε)` times the bracket of
the unknot with framing `ε` coloured by `ω₅`, where `μ_1 = -ζ³` is the twist factor of the
core. -/
theorem eval_twistedColor_of_orderOf_eq_ten (h : orderOf ζ = 10) :
    (twistedColor ζ (Finset.range 2) 1).eval (-(ζ : ℂ) ^ 4 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4)
        = ((twistFactor ζ 1 ^ (-1 : ℤ) : ℂˣ) : ℂ) * colouredStabilizer ζ (Finset.range 2) 1 ∧
      (twistedColor ζ (Finset.range 2) (-1)).eval (-(ζ : ℂ) ^ 4 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4)
        = ((twistFactor ζ 1 : ℂˣ) : ℂ) * colouredStabilizer ζ (Finset.range 2) (-1) := by
  obtain ⟨e5, hΦ⟩ := pow_five_of_orderOf_eq_ten h
  obtain ⟨hδ, -, -, -⟩ := loop_of_orderOf_eq_ten h
  obtain ⟨hp, hn, -⟩ := colouredStabilizer_of_orderOf_eq_ten h
  have hμ := coe_twistFactor_one_zpow_neg_one_of_orderOf_eq_ten h
  have hzw : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hw : ((ζ⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 4 := by
    linear_combination (-(ζ : ℂ) ^ 4) * hzw + ((ζ⁻¹ : ℂˣ) : ℂ) * e5
  constructor
  · rw [twistedColor_range_two, hp, hμ, hδ, zpow_one, coe_twistFactor_one, hw]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    linear_combination ((ζ : ℂ) ^ 17 - (ζ : ℂ) ^ 16 - (ζ : ℂ) ^ 12 + (ζ : ℂ) ^ 11 + (ζ : ℂ) ^ 7
      - (ζ : ℂ) ^ 6 + (ζ : ℂ) ^ 5 - (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 2 + (ζ : ℂ)) * e5 + hΦ
  · rw [twistedColor_range_two, hn, hμ, hδ, coe_twistFactor_one, hw]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    linear_combination (-(ζ : ℂ) ^ 16 + (ζ : ℂ) ^ 15 + (ζ : ℂ) ^ 11 - (ζ : ℂ) ^ 10 - (ζ : ℂ) ^ 6
      + (ζ : ℂ) ^ 5 - (ζ : ℂ) ^ 4 + (ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 2 + (ζ : ℂ)) * e5 + hΦ

/-- The bracket at a root of unity `ζ` of order `10` of the standard code of the Hopf link with
the Kirby colour `ω₅` twisted by `ε = ±1` on the component through the dart `0` of the first
crossing and the core with `k` full twists on the other component: the bracket
`⟨(U_ε, ω₅)⟩` of the unknot with framing `ε` coloured by `ω₅` times `μ_1^(k - ε) δ`, the bracket
of the unknot with framing `k - ε`. -/
theorem multiBracketAt_hopf_of_orderOf_eq_ten (h : orderOf ζ = 10) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (k : ℤ) (p : LinkPoly.HomflyExample.hopf.Component → ℂ[X])
    (h0 : p (LinkPoly.HomflyExample.hopf.componentOf (LinkPoly.HomflyExample.hopfCrossing 0, 0))
      = twistedColor ζ (Finset.range 2) ε)
    (h1 : p (LinkPoly.HomflyExample.hopf.componentOf (LinkPoly.HomflyExample.hopfCrossing 0, 1))
      = C (((twistFactor ζ 1 ^ k : ℂˣ) : ℂ)) * X) :
    LinkPoly.multiBracketAt ζ LinkPoly.HomflyExample.hopf p
      = colouredStabilizer ζ (Finset.range 2) ε
        * (((twistFactor ζ 1 ^ (k - ε) : ℂˣ) : ℂ) * (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  obtain ⟨hpos, hneg⟩ := eval_twistedColor_of_orderOf_eq_ten h
  rw [LinkPoly.multiBracketAt_hopf_of_support_subset_one ζ p (by
    rw [h1]
    exact support_C_mul_X_subset _), h0, h1, eval_mul, eval_C, eval_X]
  rcases hε with rfl | rfl
  · rw [hpos, zpow_sub, zpow_one, Units.val_mul, zpow_neg_one]
    ring
  · rw [hneg, sub_neg_eq_add, zpow_add, zpow_one, Units.val_mul]
    ring

end Ten

end WRT
