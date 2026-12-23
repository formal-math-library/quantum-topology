import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PartOfWeight

/-!
# The exact sequences of hypercohomology

Distinguished triangles have exact sequences of hypercohomology groups. The groups of the different
degrees are related by shifts.

## Main definitions

* `WebsterWilliamson.hypercohomologyShiftIso`: a shift of the complex shifts the degrees.
-/

open CategoryTheory Functor

noncomputable section

namespace WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

section

variable {R : Type} [CommRing R]

instance (j : ℤ) : (derivedPushforward S F R j).IsHomological :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  letI := (pushforward S F R).rightDerivedPlusCommShift
  haveI := (pushforward S F R).isTriangulated_rightDerivedFunctorPlus
  inferInstanceAs (_ ⋙ _ : _ ⥤ _).IsHomological

instance : (derivedPushforward S F R 0).ShiftSequence ℤ :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  letI := (pushforward S F R).rightDerivedPlusCommShift
  .leftComp (.refl _) ℤ

instance : (Weil.derivedPushforward S F R 0).ShiftSequence ℤ :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  letI := (Weil.pushforward S F R).rightDerivedPlusCommShift
  .leftComp (.refl _) ℤ

end

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] (d j : ℤ)

/-- Distinguished triangles have exact sequences of hypercohomology groups. -/
instance : (hypercohomology S F E j).IsHomological := by
  have := flat_algebraicClosure (E := E)
  have := isHomological_comp (derivedPushforward S F (IntegerRing E) j)
    (extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) exact_map_extendRep
  have : (ofLattice S F E ⋙ hypercohomology S F E j).IsHomological :=
    .of_iso (hypercohomologyLatticeIso S F E j).symm
  exact ScalarExtension.isHomological_of_comp _

variable (S F E) in
/-- A shift of the complex shifts the degrees. -/
def hypercohomologyShiftIso :
    shiftFunctor _ d ⋙ hypercohomology S F E j ≅ hypercohomology S F E (d + j) :=
  ScalarExtension.karoubiShiftIso (hypercohomologyLatticeIso S F E j)
    (hypercohomologyLatticeIso S F E (d + j)) <| (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight ((constructibleComplex S F (IntegerRing E) ℓ).ι.commShiftIso d) _ ≪≫
        Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
          isoWhiskerRight ((derivedPushforward S F (IntegerRing E) 0).shiftIso d j (d + j) rfl) _)

variable (S F) in
/-- A shift of a complex of `ℓ`-adic Weil sheaves shifts the degrees. -/
def Weil.adicPushforwardShiftIso (R : Type) [CommRing R] :
    shiftFunctor _ d ⋙ adicPushforward S F R j ≅ adicPushforward S F R (d + j) :=
  letI : Localization.Lifting (AdicComplex.of S F R) (cohomologyProperty (nullSystem S F R)).trW
      (shiftFunctor _ d ⋙ derivedPushforward S F R j)
      (shiftFunctor _ d ⋙ adicPushforward S F R j) :=
    ⟨isoWhiskerRight ((AdicComplex.of S F R).commShiftIso d).symm (adicPushforward S F R j) ≪≫
      isoWhiskerLeft (shiftFunctor _ d) (adicPushforwardIso S F R j)⟩
  letI : Localization.Lifting (AdicComplex.of S F R) (cohomologyProperty (nullSystem S F R)).trW
      (derivedPushforward S F R (d + j)) (adicPushforward S F R (d + j)) :=
    ⟨adicPushforwardIso S F R (d + j)⟩
  Localization.liftNatIso (AdicComplex.of S F R) (cohomologyProperty (nullSystem S F R)).trW
    (shiftFunctor _ d ⋙ derivedPushforward S F R j) (derivedPushforward S F R (d + j)) _ _
      ((derivedPushforward S F R 0).shiftIso d j (d + j) rfl)

variable (S F E) in
/-- A shift of the complex shifts the degrees. -/
def Weil.hypercohomologyShiftIso [S.IsAlgebraic] :
    shiftFunctor _ d ⋙ hypercohomology S F E j ≅ hypercohomology S F E (d + j) :=
  ScalarExtension.karoubiShiftIso (ScalarExtension.extensionIso _ _)
    (ScalarExtension.extensionIso _ _) <| isoWhiskerRight
      (isoWhiskerRight ((constructibleComplex S F E).ι.commShiftIso d) (adicPushforward S F _ j) ≪≫
        isoWhiskerLeft (constructibleComplex S F E).ι (adicPushforwardShiftIso S F d j _))
      (extendRep _ _ _)

end WebsterWilliamson
