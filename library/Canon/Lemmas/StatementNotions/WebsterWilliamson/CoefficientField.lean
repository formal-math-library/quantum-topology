import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.EquivariantExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GeneratedEquivalence
import Canon.StatementNotions.WebsterWilliamson.Charts.RationalComplex

/-!
# Independence of the field of coefficients of the lattices

The category `RationalComplex S F E` has coefficients in the algebraic closure of the `ℓ`-adic
numbers, and the finite extension `E` is the field of coefficients of the lattices. The categories
for two fields are equivalent: every complex over a larger field is a direct summand of a complex
over a smaller one, after an extension of scalars to the algebraic closure.

## Main results

* `WebsterWilliamson.nonempty_rationalComplex_equivalence`
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson Opposite Idempotents

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack ScalarExtension

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {A O : Type} [CommRing A] [CommRing O] {ℓ : ℕ} [Algebra A O]
  [Module.Free A O] [Module.Finite A O] [HasFrobeniusForm A O]

instance : (extendComplex S F A O ℓ).Additive where
  map_add := ObjectProperty.hom_ext _ (scalarExtension S F A O).mapDerivedPlus.map_add

/-- The extension of scalars is linear over the smaller ring. -/
theorem extendComplex_map_smul {X Y : (constructibleComplex S F A ℓ).FullSubcategory} (r : A)
    (f : X ⟶ Y) : (extendComplex S F A O ℓ).map (r • f) =
      algebraMap A O r • (extendComplex S F A O ℓ).map f := by
  refine ((constructibleComplex S F O ℓ).ι ⋙ Plus.ι).map_injective ?_
  refine mapDerivedCategory_map_smul (fun M ↦ ?_)
    (((constructibleComplex S F A ℓ).ι ⋙ Plus.ι).map f)
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (LinearMap.ext fun φ ↦ LinearMap.ext fun (y : O) ↦ ?_)))
  let ψ := ModuleCat.CoextendScalars.equiv (algebraMap A O) (M.obj.obj p) φ ∘ₗ
    (scalarModuleEquiv A O).symm.toLinearMap
  change r • ψ y = ψ (y * algebraMap A O r)
  rw [mul_comm, ← Algebra.smul_def, map_smul]

end

variable (S F) [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The equivariant derived category does not depend on the field `E`. -/
theorem nonempty_rationalComplex_equivalence
    (E E' : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E'] : Nonempty (RationalComplex S F E ≌ RationalComplex S F E') := by
  have key (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] :
      Nonempty (Karoubi (ScalarExtension ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
        (constructibleComplex S F ℤ_[ℓ] ℓ).FullSubcategory) ≌ RationalComplex S F E) := by
    obtain ⟨d, hd, h⟩ := exists_comp_eq_smul_extendComplex S F ℤ_[ℓ] (IntegerRing E) ℓ
    have h' := isEquivalence_baseChange (A := AlgebraicClosure ℚ_[ℓ])
      (extendComplex S F ℤ_[ℓ] (IntegerRing E) ℓ) extendComplex_map_smul
      (Module.Free.chooseBasis ℤ_[ℓ] (IntegerRing E)) existsUnique_extendComplex
      ((map_ne_zero_iff (algebraMap _ (AlgebraicClosure ℚ_[ℓ]))
        (FaithfulSMul.algebraMap_injective _ _)).2 hd).isUnit h
    exact ⟨@Functor.asEquivalence _ _ _ _ _ h'⟩
  exact ⟨(key E).some.symm.trans (key E').some⟩

end WebsterWilliamson
