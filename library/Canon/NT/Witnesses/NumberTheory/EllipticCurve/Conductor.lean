import Canon.NumberTheory.EllipticCurve.Conductor
import Canon.NumberTheory.EllipticCurve.Conductor.Sanity
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.NormNum.Prime

open Polynomial WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

namespace NT.Witnesses.NumberTheory.EllipticCurve.Conductor

/-- `431` is prime. -/
instance fact_prime_431 : Fact (Nat.Prime 431) := ⟨by norm_num⟩

/-- `y² + xy = x³ - 1` over `ℚ_431`. -/
noncomputable abbrev E431 : WeierstrassCurve ℚ_[431] := ex431.baseChange ℚ_[431]

/-- `E431` is the base change of its `ℤ_431`-model `y² + xy = x³ - 1`. -/
theorem E431_eq : E431 = (ex431Int.baseChange ℤ_[431]).baseChange ℚ_[431] := by
  simp only [E431, ex431, baseChange, WeierstrassCurve.map_map]
  congr 1

/-- `E431` is integral over `ℤ_431`. -/
instance isIntegral_E431 : E431.IsIntegral ℤ_[431] := ⟨⟨_, E431_eq⟩⟩

/-- The chosen integral model of `E431` is `y² + xy = x³ - 1` over `ℤ_431`. -/
theorem integralModel_E431 : E431.integralModel ℤ_[431] = ex431Int.baseChange ℤ_[431] :=
  map_injective (IsFractionRing.injective ℤ_[431] ℚ_[431])
    ((baseChange_integralModel_eq ℤ_[431] E431).trans E431_eq)

/-- `c₄ = 1` for `E431`. -/
theorem E431_c₄ : E431.c₄ = 1 := by
  rw [E431, baseChange, map_c₄, ex431_c₄, map_one]

/-- `Δ = -431` for `E431`. -/
theorem E431_Δ : E431.Δ = algebraMap ℤ_[431] ℚ_[431] (-431) := by
  rw [E431, baseChange, map_Δ, ex431_Δ]; simp; norm_cast

/-- `v(c₄) = 0` for `E431`. -/
theorem val_c₄_E431 :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[431]).valuation ℚ_[431] E431.c₄ = 1 := by
  rw [E431_c₄, map_one]

/-- `431` lies in the maximal ideal of `ℤ_431`. -/
theorem neg_431_mem : (-431 : ℤ_[431]) ∈ IsLocalRing.maximalIdeal ℤ_[431] := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, IsUnit.neg_iff, PadicInt.isUnit_iff]
  have := PadicInt.norm_p (p := 431)
  push_cast at this
  rw [this]; norm_num

/-- `v(Δ) > 0` for `E431`. -/
theorem val_Δ_E431 :
    (IsDiscreteValuationRing.maximalIdeal ℤ_[431]).valuation ℚ_[431] E431.Δ < 1 := by
  rw [E431_Δ]
  exact (valuation_lt_one_iff_mem _ _).mpr neg_431_mem

/-- `T² + T + 216` has no root mod `431`. -/
theorem no_root_zmod (r : ZMod 431) : r ^ 2 + r + 216 ≠ 0 := by
  intro h
  have h862 : (862 : ZMod 431) = 0 := by decide
  have hsq : IsSquare (-1 : ZMod 431) :=
    ⟨2 * r + 1, by linear_combination (-4 : ZMod 431) * h + h862⟩
  exact absurd (ZMod.exists_sq_eq_neg_one_iff.mp hsq) (by norm_num)

/-- The tangent polynomial of `E431` does not split over the residue field. -/
theorem not_splits_E431 : ¬ E431.HasSplitMultiplicativeReduction ℤ_[431] := by
  intro h
  have hs := h.splitMultiplicativeReduction
  rw [integralModel_E431] at hs
  have e : (C (ex431Int.baseChange ℤ_[431]).c₄ * X ^ 2 + C ((ex431Int.baseChange ℤ_[431]).a₁ *
      (ex431Int.baseChange ℤ_[431]).c₄) * X - C (54 * (ex431Int.baseChange ℤ_[431]).b₆ -
      3 * (ex431Int.baseChange ℤ_[431]).b₂ * (ex431Int.baseChange ℤ_[431]).b₄ +
      (ex431Int.baseChange ℤ_[431]).a₂ * (ex431Int.baseChange ℤ_[431]).c₄)).map
      (algebraMap ℤ_[431] (IsLocalRing.ResidueField ℤ_[431])) = X ^ 2 + X + C 216 := by
    simp [ex431Int, baseChange, c₄, b₂, b₄, b₆]
    rw [← C_mul, ← map_mul]; norm_num; exact map_ofNat _ 216
  rw [e] at hs
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by
    rw [show (X ^ 2 + X + C 216 : (IsLocalRing.ResidueField ℤ_[431])[X]).degree = 2 by
      compute_degree!]
    decide)
  have := congrArg PadicInt.residueField ha
  simp at this
  rw [map_ofNat] at this
  exact no_root_zmod _ this

/-- `y² + xy = x³ - 1` has non-split multiplicative reduction over `ℚ_431`: `431 ∣ Δ = -431`,
`c₄ = 1` is a unit, and the tangent slopes at the node, the roots of `T² + T + 216`, are not in
`𝔽_431` (discriminant `≡ -1`, `431 ≡ 3 mod 4`), so `L(E/ℚ_431, s) = (1 + 431^{-s})⁻¹`.
Catalogue: nt-def-split-non-split-multiplicative-reduction. -/
theorem hasNonsplitMultiplicativeReduction_E431 :
    E431.HasNonsplitMultiplicativeReduction ℤ_[431] where
  toHasMultiplicativeReduction :=
    { toIsMinimal := isMinimal_of_val_c₄ val_c₄_E431
      badReduction := val_Δ_E431
      multiplicativeReduction := val_c₄_E431 }
  nonsplit := not_splits_E431

end NT.Witnesses.NumberTheory.EllipticCurve.Conductor
