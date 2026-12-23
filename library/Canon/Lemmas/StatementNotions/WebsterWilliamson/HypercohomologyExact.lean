import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The exact sequences of hypercohomology

Distinguished triangles have exact sequences of hypercohomology groups.
-/

open CategoryTheory Idempotents Limits Pretriangulated

noncomputable section

/-- The composition of a homological functor with an exact functor is homological. -/
theorem WebsterWilliamson.isHomological_comp {C A B : Type*} [Category* C] [Category* A]
    [Category* B] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Abelian A] [Abelian B] (H : C ⥤ A)
    [H.IsHomological] (G : A ⥤ B) [G.Additive]
    (hG : ∀ X : ShortComplex A, X.Exact → (X.map G).Exact) : (H ⋙ G).IsHomological where
  exact T hT := hG _ (H.map_distinguished_exact T hT)

namespace WebsterWilliamson

/-- The extension of scalars for representations is exact, if the algebra is flat. -/
theorem exact_map_extendRep {R K G : Type} [CommRing R] [CommRing K] [Algebra R K]
    [Module.Flat R K] [Monoid G] (X : ShortComplex (Rep.{1} R G)) (hX : X.Exact) :
    (X.map (extendRep R K G)).Exact := by
  refine ((X.map _).exact_map_iff_of_faithful (forget₂ (Rep.{1} K G) (ModuleCat.{1} K))).1
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (Module.Flat.lTensor_exact K ?_))
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((X.exact_map_iff_of_faithful (forget₂ (Rep.{1} R G) (ModuleCat.{1} R))).2 hX)

namespace Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

instance {R : Type} [CommRing R] (j : ℤ) : (derivedPushforward S F R j).IsHomological :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  letI := (pushforward S F R).rightDerivedPlusCommShift
  haveI := (pushforward S F R).isTriangulated_rightDerivedFunctorPlus
  inferInstanceAs (_ ⋙ _ : _ ⥤ _).IsHomological

instance {R : Type} [CommRing R] (j : ℤ) : (adicPushforward S F R j).IsHomological :=
  have := Localization.essSurj_mapArrow (AdicComplex.of S F R)
    (cohomologyProperty (nullSystem S F R)).trW
  Functor.isHomological_of_localization (AdicComplex.of S F R) _ _ (adicPushforwardIso S F R j)

variable [S.IsAlgebraic] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] (j : ℤ)

variable (S F E) in
/-- The complex with coefficients in the algebraic closure of a constructible complex. -/
abbrev ofConstructible : (constructibleComplex S F E).FullSubcategory ⥤ RationalComplex S F E :=
  ScalarExtension.of _ _ _ ⋙ toKaroubi _

variable (S F E) in
/-- The hypercohomology of a constructible complex. -/
def hypercohomologyConstructibleIso :
    ofConstructible S F E ⋙ hypercohomology S F E j ≅ (constructibleComplex S F E).ι ⋙
      adicPushforward S F _ j ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _ :=
  ScalarExtension.extensionIso _ _

variable (S F E) in
/-- The hypercohomology of a complex with a given lattice. -/
def hypercohomologyLatticeIso :
    ofLattice S F E ⋙ hypercohomology S F E j ≅ (latticeComplex S F E).ι ⋙
      derivedPushforward S F _ j ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _ :=
  Functor.isoWhiskerLeft (constructibleOfLattice S F E) (hypercohomologyConstructibleIso S F E j) ≪≫
    Functor.isoWhiskerLeft (latticeComplex S F E).ι
      (Functor.isoWhiskerRight (adicPushforwardIso S F (IntegerRing E) j) (extendRep _ _ _))

/-- Distinguished triangles have exact sequences of hypercohomology groups. -/
instance : (hypercohomology S F E j).IsHomological := by
  have := flat_algebraicClosure (E := E)
  have := isHomological_comp (adicPushforward S F (IntegerRing E) j)
    (extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) exact_map_extendRep
  have : (ofConstructible S F E ⋙ hypercohomology S F E j).IsHomological :=
    .of_iso (hypercohomologyConstructibleIso S F E j).symm
  exact ScalarExtension.isHomological_of_comp _

end Weil

end WebsterWilliamson
