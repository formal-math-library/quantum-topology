import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ConstantSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.GlobalSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.RankOneSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyComparison

/-!
# Values of hypercohomology

The hypercohomology of an extension of scalars is given by the maps from the regular sheaf to the
original complex.

## Main results

* `WebsterWilliamson.exists_hypercohomology_equiv`: the hypercohomology of a complex with a lattice
  that is an extension of scalars.
* `WebsterWilliamson.exists_rankOneSheaf_equiv`: the hypercohomology of a constant sheaf of rank
  one.
-/

open CategoryTheory TensorProduct StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]

section

variable (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

/-- The maps from the regular sheaf are the derived functor of the global sections, with the same
Frobenius automorphism. -/
theorem exists_derivedPushforward_equiv (L : WeilComplex S F ℓ) (j : ℤ) :
    ∃ e : K ⊗[ℤ_[ℓ]] (derivedPushforward S F ℤ_[ℓ] j).obj L ≃ₗ[K] RegularCohomology K L j,
      ∀ x, e (frobeniusEnd K _ x) = cohomologyFrobenius K L j (e x) := by
  let _ := HasDerivedCategory.standard (Rep.{1} ℤ_[ℓ] (Multiplicative ℤ))
  obtain ⟨e, -, he⟩ := exists_shiftedHom_linearEquiv (G := pushforward S F ℤ_[ℓ]) (j := j)
    (e := regularSection S F ℓ) bijective_map_regularSection rfl map_valueEnd_regularSection
  let f := (e L).baseChange ℤ_[ℓ] K _ _
  have h : f.toLinearMap ∘ₗ cohomologyFrobenius K L j =
      frobeniusEnd K ((derivedPushforward S F ℤ_[ℓ] j).obj L) ∘ₗ f.toLinearMap := by
    ext x
    exact congrArg ((1 : K) ⊗ₜ[ℤ_[ℓ]] ·) (he L x)
  refine ⟨f.symm, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := f.surjective x
  exact (congrArg f.symm congr($h y).symm).trans
    ((f.symm_apply_apply _).trans (congrArg _ (f.symm_apply_apply y).symm))

variable {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] [Algebra O K] [IsScalarTower ℤ_[ℓ] O K]

/-- The extension of scalars in two steps, with the Frobenius automorphism multiplied by a unit. -/
theorem exists_baseChange_equiv {V : Rep.{1} ℤ_[ℓ] (Multiplicative ℤ)}
    {W : Rep.{1} O (Multiplicative ℤ)} (u : Oˣ) (i : W ≅ (repExtension ℤ_[ℓ] u).obj V) :
    ∃ e : K ⊗[O] W ≃ₗ[K] K ⊗[ℤ_[ℓ]] V,
      ∀ x, e (frobeniusEnd K W x) = algebraMap O K u • frobeniusEnd K V (e x) := by
  obtain ⟨e, he, -⟩ := exists_repExtension_equiv ℤ_[ℓ] K u
  let f := Representation.equivOfIso ((extendRep O K _).mapIso i)
  refine ⟨f.toLinearEquiv.trans (e V), fun x ↦ ?_⟩
  exact (congrArg (e V) (congr($(f.isIntertwining' (.ofAdd 1)) x))).trans (he V _)

/-- The derived functor of the global sections of a twisted extension of scalars. -/
theorem exists_derivedPushforward_twistedExtension_equiv (u : Oˣ) {L : WeilComplex S F ℓ}
    {M : DerivedCategory.Plus (WeilSheaf S F O)}
    (i : (twistedExtension S F ℤ_[ℓ] u).mapDerivedPlus.obj L ≅ M) (j : ℤ) :
    ∃ e : K ⊗[O] (derivedPushforward S F O j).obj M ≃ₗ[K] RegularCohomology K L j,
      ∀ x, e (frobeniusEnd K _ x) = algebraMap O K u • cohomologyFrobenius K L j (e x) := by
  obtain ⟨i'⟩ := nonempty_hypercohomology_twistedExtension_iso S F ℤ_[ℓ] u j
  obtain ⟨e, he⟩ := exists_baseChange_equiv K u
    ((derivedPushforward S F _ j).mapIso i.symm ≪≫ i'.app L)
  obtain ⟨e', he'⟩ := exists_derivedPushforward_equiv K L j
  exact ⟨e.trans e', fun x ↦ (congrArg e' (he x)).trans ((map_smul e' _ _).trans
    (congrArg _ (he' _)))⟩

end

variable [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- The hypercohomology of a complex that has as a lattice the extension of scalars of a complex,
with the geometric Frobenius automorphism multiplied by a unit `u`. -/
theorem exists_hypercohomology_equiv (u : (IntegerRing E)ˣ) {L : WeilComplex S F ℓ}
    (M : (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory)
    (i : (twistedExtension S F ℤ_[ℓ] u).mapDerivedPlus.obj L ≅ M.obj) (j : ℤ) :
    ∃ e : (hypercohomology S F E j).obj ((ofLattice S F E).obj M) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        RegularCohomology (AlgebraicClosure ℚ_[ℓ]) L j,
      ∀ x, e (((hypercohomology S F E j).obj ((ofLattice S F E).obj M)).ρ (.ofAdd 1) x) =
        algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) u •
          cohomologyFrobenius _ L j (e x) := by
  obtain ⟨e, he⟩ := exists_derivedPushforward_twistedExtension_equiv (AlgebraicClosure ℚ_[ℓ]) u i j
  let f := Representation.equivOfIso ((hypercohomologyLatticeIso S F E j).app M)
  exact ⟨f.toLinearEquiv.trans e, fun x ↦
    (congrArg e (congr($(f.isIntertwining' (.ofAdd 1)) x))).trans (he _)⟩

/-- The hypercohomology of a constant sheaf of rank one. -/
theorem exists_rankOneSheaf_equiv (u : (IntegerRing E)ˣ) (j : ℤ) :
    ∃ e : (hypercohomology S F E j).obj (rankOneSheaf S F u) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        RegularCohomology (AlgebraicClosure ℚ_[ℓ])
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf (S := S) F ℓ ∅ 0)) j,
      ∀ x, e (((hypercohomology S F E j).obj (rankOneSheaf S F u)).ρ (.ofAdd 1) x) =
        algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) u •
          cohomologyFrobenius _ _ j (e x) := by
  obtain ⟨i⟩ := nonempty_mapDerivedPlus_constantSheaf_iso (S := S) F ℓ u ∅ 0 (v := u) (by simp)
  exact exists_hypercohomology_equiv u ⟨_, _⟩ i j

end WebsterWilliamson
