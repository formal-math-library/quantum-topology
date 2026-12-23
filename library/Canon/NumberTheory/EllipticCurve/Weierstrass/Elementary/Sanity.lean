import Canon.NumberTheory.EllipticCurve.Weierstrass.Elementary
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

noncomputable section

namespace WeierstrassCurve

/-- `37` is prime, so `ZMod 37` is the field `𝔽₃₇` of Stein's Figure 6.2. -/
instance fact_prime_thirtySeven : Fact (Nat.Prime 37) :=
  ⟨by norm_num⟩

/-- Agreement with the source's condition: over a field, `y² = x³ + a x + b` is an elliptic curve
(Mathlib's `IsElliptic`, a unit discriminant) if and only if `−16 (4a³ + 27b²) ≠ 0`.
Catalogue: nt-def-elliptic-curve-5. -/
theorem isElliptic_short_iff {K : Type*} [Field K] (a b : K) :
    (short a b).IsElliptic ↔ -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0 := by
  rw [isElliptic_iff, Δ_of_isShortNF, isUnit_iff_ne_zero]
  exact Iff.rfl

/-- Test (Stein, Figure 6.1): `y² = x³ − 5x + 4` over `ℚ` is an elliptic curve, and the points
`(0, 2)` and `(1, 0)` satisfy its equation. Catalogue: nt-def-elliptic-curve-5. -/
theorem short_neg_five_four_test :
    (short (-5 : ℚ) 4).IsElliptic ∧ (short (-5 : ℚ) 4).toAffine.Equation 0 2 ∧
      (short (-5 : ℚ) 4).toAffine.Equation 1 0 := by
  refine ⟨⟨isUnit_iff_ne_zero.2 ?_⟩, ?_, ?_⟩
  · rw [Δ_of_isShortNF]
    norm_num [short]
  · norm_num [Affine.equation_iff, short]
  · norm_num [Affine.equation_iff, short]

/-- Test (Stein, Figure 6.2): `y² = x³ + x` over `𝔽₃₇` is an elliptic curve.
Catalogue: nt-def-elliptic-curve-5. -/
theorem short_one_zero_zmod_thirtySeven_isElliptic : (short (1 : ZMod 37) 0).IsElliptic :=
  ⟨isUnit_iff_ne_zero.2 (by rw [Δ_of_isShortNF]; decide)⟩

/-- Non-instance: the cuspidal cubic `y² = x³` over `ℚ` is not an elliptic curve.
Catalogue: nt-def-elliptic-curve-5. -/
theorem not_isElliptic_short_zero_zero : ¬ (short (0 : ℚ) 0).IsElliptic := by
  rw [isElliptic_short_iff]
  norm_num

/-- Test (Stein, Figure 6.2): `(2, 11)` is a point of `E(𝔽₃₇)` for `E : y² = x³ + x`, giving a
point of Mathlib's `E(𝔽₃₇)` other than the point at infinity `O = 0`.
Catalogue: nt-def-k-rational-points-of-an-elliptic-curve. -/
theorem exists_point_two_eleven_zmod_thirtySeven :
    ∃ h : (short (1 : ZMod 37) 0).toAffine.Nonsingular 2 11,
      (Affine.Point.some 2 11 h : (short (1 : ZMod 37) 0).toAffine.Point) ≠ 0 := by
  have := short_one_zero_zmod_thirtySeven_isElliptic
  refine ⟨Affine.equation_iff_nonsingular.1 ?_, Affine.Point.some_ne_zero _⟩
  rw [Affine.equation_iff]
  show (11 : ZMod 37) ^ 2 + 0 * 2 * 11 + 0 * 11 = 2 ^ 3 + 0 * 2 ^ 2 + 1 * 2 + 0
  decide

/-- Non-instance: on the cuspidal cubic `y² = x³` over `ℚ`, the solution `(0, 0)` of the equation is
singular, so it gives no point of Mathlib's `E(ℚ)` (whose affine points are the nonsingular
solutions). Catalogue: nt-def-k-rational-points-of-an-elliptic-curve. -/
theorem equation_zero_zero_and_not_nonsingular_short_zero_zero :
    (short (0 : ℚ) 0).toAffine.Equation 0 0 ∧ ¬ (short (0 : ℚ) 0).toAffine.Nonsingular 0 0 := by
  refine ⟨by norm_num [Affine.equation_iff, short], ?_⟩
  rw [Affine.nonsingular_iff]
  norm_num [short]

/-- Agreement with Algorithm 6.2.1 (Stein, §6.2) on `y² = x³ − 5x + 4` over `ℚ`: Mathlib's group
law gives `(1, 0) + (0, 2) = (3, 4)` (Steps 3–4 with `λ = −2`, `ν = 2`) and `(1, 0) + (1, 0) = O`
(Step 2). Catalogue: nt-con-elliptic-curve-group-law. -/
theorem short_neg_five_four_add :
    haveI := short_neg_five_four_test.1
    ∃ (h₁ : (short (-5 : ℚ) 4).toAffine.Nonsingular 1 0)
      (h₂ : (short (-5 : ℚ) 4).toAffine.Nonsingular 0 2)
      (h₃ : (short (-5 : ℚ) 4).toAffine.Nonsingular 3 4),
      Affine.Point.some 1 0 h₁ + Affine.Point.some 0 2 h₂ = Affine.Point.some 3 4 h₃ ∧
        Affine.Point.some 1 0 h₁ + Affine.Point.some 1 0 h₁ = 0 := by
  have := short_neg_five_four_test.1
  have h₃ : (short (-5 : ℚ) 4).toAffine.Equation 3 4 := by
    norm_num [Affine.equation_iff, short]
  refine ⟨Affine.equation_iff_nonsingular.1 short_neg_five_four_test.2.2,
    Affine.equation_iff_nonsingular.1 short_neg_five_four_test.2.1,
    Affine.equation_iff_nonsingular.1 h₃, ?_, ?_⟩
  · rw [Affine.Point.add_some (by norm_num [Affine.negY, short]), Affine.Point.some.injEq,
      Affine.slope_of_X_ne (by norm_num)]
    norm_num [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, short]
  · exact Affine.Point.add_self_of_Y_eq (by norm_num [Affine.negY, short])

/-- Agreement with Algorithm 6.2.1 (Stein, §6.2), tangent case, on `y² = x³ − 5x + 4` over `ℚ`:
Mathlib's group law gives `(0, 2) + (0, 2) = (25/16, −3/64)` (Step 3 with
`λ = (3x₁² + a)/(2y₁) = −5/4`, then Step 4 with `ν = 2`).
Catalogue: nt-con-elliptic-curve-group-law. -/
theorem short_neg_five_four_add_self :
    haveI := short_neg_five_four_test.1
    ∃ (h₁ : (short (-5 : ℚ) 4).toAffine.Nonsingular 0 2)
      (h₂ : (short (-5 : ℚ) 4).toAffine.Nonsingular (25 / 16) (-3 / 64)),
      Affine.Point.some 0 2 h₁ + Affine.Point.some 0 2 h₁ =
        Affine.Point.some (25 / 16) (-3 / 64) h₂ := by
  have := short_neg_five_four_test.1
  have h₂ : (short (-5 : ℚ) 4).toAffine.Equation (25 / 16) (-3 / 64) := by
    norm_num [Affine.equation_iff, short]
  refine ⟨Affine.equation_iff_nonsingular.1 short_neg_five_four_test.2.1,
    Affine.equation_iff_nonsingular.1 h₂, ?_⟩
  have hy : (2 : ℚ) ≠ (short (-5 : ℚ) 4).toAffine.negY 0 2 := by norm_num [Affine.negY, short]
  rw [Affine.Point.add_some fun h => hy h.2, Affine.Point.some.injEq,
    Affine.slope_of_Y_ne rfl hy]
  norm_num [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, short]

/-- `torsion(ℤ) = 0` and `torsion(ℤ/6) = ℤ/6`. Catalogue: nt-def-torsion-subgroup. -/
theorem torsion_int_eq_bot_and_torsion_zmod_six_eq_top :
    AddCommGroup.torsion ℤ = ⊥ ∧ AddCommGroup.torsion (ZMod 6) = ⊤ :=
  ⟨AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.1 inferInstance,
    AddCommGroup.torsion_eq_top_iff.2 isAddTorsion_of_finite⟩

/-- Characterisation: the rank of `E(K)/E(K)_tor` equals the `ℤ`-rank of `E(K)` itself (so it
counts the free part, not the torsion). Catalogue: nt-def-rank-of-an-elliptic-curve. -/
theorem mordellWeilRank_eq_rank {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) :
    W.mordellWeilRank = Module.rank ℤ W.toAffine.Point := by
  unfold mordellWeilRank
  exact rank_quotient_eq_of_le_torsion <| le_of_eq <| by
    rw [← Submodule.torsion_int, Submodule.toAddSubgroup_toIntSubmodule]

/-- Characterisation: the rank is `0` exactly when every point of `E(K)` has finite order.
Catalogue: nt-def-rank-of-an-elliptic-curve. -/
theorem mordellWeilRank_eq_zero_iff {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) : W.mordellWeilRank = 0 ↔ IsAddTorsion W.toAffine.Point := by
  unfold mordellWeilRank
  rw [rank_quotient_eq_of_le_torsion <| le_of_eq <| by
      rw [← Submodule.torsion_int, Submodule.toAddSubgroup_toIntSubmodule],
    Module.rank_eq_zero_iff_isTorsion, isAddTorsion_iff_isTorsion_int]

/-- Degenerate case: over a finite field `E(K)` is finite, hence torsion, so the rank is `0`; here
for `y² = x³ + x` over `𝔽₃₇`. Catalogue: nt-def-rank-of-an-elliptic-curve. -/
theorem mordellWeilRank_short_one_zero_zmod_thirtySeven :
    (short (1 : ZMod 37) 0).mordellWeilRank = 0 := by
  have : Finite (WithZero {xy : ZMod 37 × ZMod 37 //
      (short (1 : ZMod 37) 0).toAffine.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option _))
  have : Finite (short (1 : ZMod 37) 0).toAffine.Point :=
    Finite.of_equiv _ (Affine.nonsingularPointEquiv _).symm
  exact (mordellWeilRank_eq_zero_iff _).2 isAddTorsion_of_finite

/-- Characterisation: the conjecture says exactly that no natural number bounds the ranks of all
elliptic curves over `ℚ` (and not that a single curve has infinite rank).
Catalogue: nt-def-unboundedness-of-elliptic-curve-rank. -/
theorem ranksUnbounded_iff_not_bounded : RanksUnbounded ↔
    ¬ ∃ B : ℕ, ∀ a b : ℚ, (short a b).IsElliptic → (short a b).mordellWeilRank ≤ B := by
  constructor
  · rintro h ⟨B, hB⟩
    obtain ⟨a, b, he, hr⟩ := h (B + 1)
    have := hr.trans (hB a b he)
    norm_cast at this
    omega
  · intro h n
    by_contra hc
    push Not at hc
    exact h ⟨n, fun a b he => (hc a b he).le⟩

/-- Agreement with the source: the conjecture quantifies over curves `y² = x³ + a x + b` with
`−16 (4a³ + 27b²) ≠ 0`. Catalogue: nt-def-unboundedness-of-elliptic-curve-rank. -/
theorem ranksUnbounded_iff_discriminant : RanksUnbounded ↔ ∀ n : ℕ, ∃ a b : ℚ,
    -16 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0 ∧ (n : Cardinal) ≤ (short a b).mordellWeilRank := by
  simp only [RanksUnbounded, isElliptic_short_iff]

/-- Test (Stein, §6.6, `6` and `5` are congruent): `(−3, 9) ∈ E_6(ℚ)` (from the triangle
`(3, 4, 5)`) and `(−4, 6) ∈ E_5(ℚ)`.
Catalogue: nt-con-elliptic-curve-associated-to-a-congruent-number. -/
theorem congruentNumberCurve_six_five_points :
    (congruentNumberCurve (6 : ℚ)).toAffine.Equation (-3) 9 ∧
      (congruentNumberCurve (5 : ℚ)).toAffine.Equation (-4) 6 := by
  constructor <;> norm_num [Affine.equation_iff, congruentNumberCurve, short]

/-- Characterisation and degenerate case: `E_n` over `ℚ` is an elliptic curve exactly when
`n ≠ 0` (its discriminant is `64 n⁶`; `E_0 : y² = x³` is singular).
Catalogue: nt-con-elliptic-curve-associated-to-a-congruent-number. -/
theorem isElliptic_congruentNumberCurve_iff (n : ℚ) :
    (congruentNumberCurve n).IsElliptic ↔ n ≠ 0 := by
  rw [congruentNumberCurve, isElliptic_short_iff]
  constructor
  · rintro h rfl
    norm_num at h
  · intro hn h
    apply pow_ne_zero 6 hn
    linear_combination h / 64

end WeierstrassCurve
