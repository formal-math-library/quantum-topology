/-
Exponents of line bundles on the stack of bundles.
-/
import Canon.Lemmas.Supplements.BasicLineBundle.SectionExponent

/-!
# The exponent of a line bundle on the stack of bundles

The frames of a line bundle over the bundles glued by words change by a cocycle. Its exponent at a
root depends on the line bundle alone, is additive in tensor products, and is not negative if the
line bundle has a non-zero section.

## Main definitions

* `Supplements.HasLineExponent D E i M n`: the line bundle `M` has the exponent `n` at the root `i`.

## Main results

* `Supplements.HasLineExponent.eq_of_iso`: isomorphic line bundles have the same exponents.
* `Supplements.HasLineExponent.tensor`, `Supplements.HasLineExponent.tensorPow`.
* `Supplements.HasLineExponent.nonneg`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions
open AlgebraicGeometry.Scheme.Modules (IsGenerator)
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra.CellDatum
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open scoped Polynomial

namespace Supplements

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum ℂ H ι X Y)
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  (E : C.toTwoChartCurve.Disc) (i : ι)
  (M : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ)))))

/-- The line bundle `M` on the stack of bundles has the **exponent** `n` at the root `i`: its frames
over the bundles glued by words change by a cocycle with this exponent. -/
def HasLineExponent (n : ℤ) : Prop :=
  ∃ (τ : D.WordCocycle C.toTwoChartCurve)
    (e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(M.obj (gluedBundle C (D.word w)), ⊤)), τ.IsFrame M e ∧ τ.HasExponent E i n

variable {M}

/-- Every line bundle has an exponent. -/
theorem exists_hasLineExponent (hM : M.IsLineBundle) : ∃ n, HasLineExponent D E i M n := by
  obtain ⟨τ, e, h⟩ := WordCocycle.exists_isFrame (D := D) (C := C) hM
  obtain ⟨n, hn⟩ := τ.exists_hasExponent E i
  exact ⟨n, τ, e, h, hn⟩

variable {D E i}

omit [Algebra.FinitePresentation ℂ H] in
/-- The exponents of products of powers of two cocycles. -/
theorem hasExponent_zpowMul {C : TwoChartCurve ℂ} {E : C.Disc} {τ τ' : D.WordCocycle C} {n n' : ℤ}
    (h : τ.HasExponent E i n) (h' : τ'.HasExponent E i n') (a b : ℤ) :
    (τ.zpowMul τ' a b).HasExponent E i (a * n + b * n') := fun hpz α β hαβ u₁ hu => by
  change τ.unit _ _ _ _ ^ a * τ'.unit _ _ _ _ ^ b = _
  rw [h hpz α β hαβ u₁ hu, h' hpz α β hαβ u₁ hu, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm n,
    mul_comm n']

namespace HasLineExponent

variable {M' : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}
  {n n' : ℤ}

/-- **Isomorphic line bundles have the same exponents.** -/
theorem eq_of_iso (h : HasLineExponent D E i M n) (h' : HasLineExponent D E i M' n')
    (φ : M ≅ M') : n = n' := by
  obtain ⟨τ, e, he, hτ⟩ := h
  obtain ⟨τ', e', he', hτ'⟩ := h'
  have hφ (y) : IsIso (φ.hom.app y) :=
    ⟨φ.inv.app y, congr(($φ.hom_inv_id).app y), congr(($φ.inv_hom_id).app y)⟩
  let e₁ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
    Γ(M'.obj (gluedBundle C (D.word w)), ⊤) := (φ.hom.app _).app ⊤ (e w)
  have he₁ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
      ∃ a : Rˣ, paramSmul a.1 (e' w) = e₁ w :=
    exists_paramSmul_eq (he'.isGenerator w) (isGenerator_app _ (he.isGenerator w))
  have hF : IsWordFunction (τ'.zpowMul τ 1 (-1)) fun R _ _ w => (he₁ w).choose.1 := by
    intro R R' _ _ _ _ f w w' u₀ u₁ hf
    have hf' : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H _ f (D.word w)) (D.word w') := by
      rwa [paramMap, map_word]
    have h1 : restrictSection M' (gluedMap C f hf') (e₁ w) =
        paramSmul (τ.unit (mapWord _ f w) w' u₀ u₁).1 (e₁ w') := by
      refine (restrictSection_naturality _ φ.hom _).trans ?_
      rw [he.restrict_eq f hf']
      exact Scheme.Modules.Hom.app_smul _ _ _
    rw [← (he₁ w).choose_spec, ← (he₁ w').choose_spec, restrictSection_paramSmul,
      ← mul_paramSmul] at h1
    have h2 := (congrArg (paramSmul _) (he'.restrict_eq f hf')).symm.trans h1
    have h3 := paramSmul_injective (he'.isGenerator w') ((mul_paramSmul _ _).trans h2)
    change _ * ((τ'.unit _ _ _ _ ^ (1 : ℤ) * τ.unit _ _ _ _ ^ (-1 : ℤ) : R'ˣ) : R') = _
    rw [zpow_one, zpow_neg_one, Units.val_mul, ← mul_assoc, h3, mul_right_comm, Units.mul_inv,
      one_mul]
  have h1 := hF.exponent_eq_zero (hasExponent_zpowMul hτ' hτ 1 (-1)) fun w => Units.isUnit _
  omega

/-- **The exponent of a tensor product.** -/
theorem tensor (h : HasLineExponent D E i M n) (h' : HasLineExponent D E i M' n') :
    HasLineExponent D E i (M.tensor M') (n + n') := by
  obtain ⟨τ, e, he, hτ⟩ := h
  obtain ⟨τ', e', he', hτ'⟩ := h'
  have h1 : (τ.zpowMul τ' 1 1).HasExponent E i (1 * n + 1 * n') := hasExponent_zpowMul hτ hτ' 1 1
  rw [one_mul, one_mul] at h1
  refine ⟨τ.zpowMul τ' 1 1, fun w => Scheme.Modules.tmul (e w) (e' w), ⟨fun w =>
    (he.isGenerator w).tmul (he'.isGenerator w), fun {R R'} _ _ _ _ f {w w' u₀ u₁} hf => ?_⟩, h1⟩
  refine (restrictSection_tmul _ _ _).trans ?_
  rw [he.restrict_eq f hf, he'.restrict_eq f hf]
  refine (tmul_paramSmul _ _ _ _).trans ?_
  change paramSmul _ _ = paramSmul _ _
  refine congrArg (paramSmul · _) ?_
  change _ = ((τ.unit _ _ _ _ ^ (1 : ℤ) * τ'.unit _ _ _ _ ^ (1 : ℤ) : R'ˣ) : R')
  rw [zpow_one, zpow_one, Units.val_mul]

/-- **The exponents of powers.** -/
theorem tensorPow (h : HasLineExponent D E i M n) (m : ℕ) :
    HasLineExponent D E i (M.tensorPow m) (m * n) := by
  obtain ⟨τ, e, he, hτ⟩ := h
  have h1 : (τ.zpowMul τ m 0).HasExponent E i (m * n + 0 * n) := hasExponent_zpowMul hτ hτ m 0
  rw [zero_mul, add_zero] at h1
  refine ⟨τ.zpowMul τ m 0, fun w => M.powSection (e w) m, ⟨fun w =>
    StackModule.isGenerator_powSection (he.isGenerator w) m,
      fun {R R'} _ _ _ _ f {w w' u₀ u₁} hf => ?_⟩, h1⟩
  rw [StackModule.restrictSection_powSection, he.restrict_eq f hf]
  refine (powSection_paramSmul _ _ _).trans ?_
  change paramSmul _ _ = paramSmul _ _
  refine congrArg (paramSmul · _) ?_
  change _ = ((τ.unit _ _ _ _ ^ (m : ℤ) * τ.unit _ _ _ _ ^ (0 : ℤ) : R'ˣ) : R')
  rw [zpow_zero, mul_one, zpow_natCast, Units.val_pow_eq_pow_val]

/-- **Exponents of line bundles with non-zero sections** are not negative. -/
theorem nonneg [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ X]
    [LieAlgebra.IsKilling ℂ (PointDerivation ℂ H)]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (hM : M.IsLineBundle)
    (h : HasLineExponent D E i M n) (hs : M.sections ≠ ⊥) : 0 ≤ n := by
  obtain ⟨τ, e, he, hτ⟩ := h
  exact not_lt.1 fun hn => hs (sections_eq_bot_of_hasExponent hD hM he hτ hn)

end HasLineExponent

end Supplements
