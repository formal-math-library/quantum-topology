import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.EigenvalueBounds
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LatticeEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkProducts

/-!
# Complexes with coefficients in the algebraic closure, on an open part

The restriction to an open part, extended by zero, and the sections with support outside the open
part are linear functors. So they have an extension to the complexes of Weil sheaves with
coefficients in the algebraic closure of the `ℓ`-adic numbers. This category contains the
equivariant derived category, and has no condition of finiteness.

## Main definitions

* `WebsterWilliamson.largeSupport E U`, `WebsterWilliamson.largeOpen E U`: the two functors.
* `WebsterWilliamson.toLarge S F E`: the inclusion of the equivariant derived category.
* `WebsterWilliamson.largeCohomology f j`: the stalks of the cohomology sheaves.
* `WebsterWilliamson.IsZeroAt P X`: the stalks of the complex `X` at the point `P` are zero.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace WebsterWilliamson

section Linear

variable {R A B : Type*} [CommRing R] [Category* A] [Category* B] [Preadditive A] [Preadditive B]
  [Linear R A] [Linear R B]

/-- A functor with a monomorphism to a linear functor is linear. -/
theorem linear_of_mono {F G : A ⥤ B} [G.Linear R] (τ : F ⟶ G) [∀ X, Mono (τ.app X)] :
    F.Linear R where
  map_smul f r := by
    rw [← cancel_mono (τ.app _), τ.naturality, G.map_smul, Linear.comp_smul, Linear.smul_comp,
      τ.naturality]

end Linear

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

section

variable (F) (O : Type) [CommRing O] (U : OpenPart S)

/-- The sections of a Weil sheaf with support outside `U`. -/
abbrev supportPart : WeilSystem S F O ⥤ WeilSystem S F O :=
  kernel (Adjunction.ofIsLeftAdjoint (restriction F U O)).unit

/-- The restriction of a Weil sheaf to `U`, extended by zero. -/
abbrev extendedPart : WeilSystem S F O ⥤ WeilSystem S F O :=
  restriction F U O ⋙ (restriction F U O).leftAdjoint

instance : (supportPart F O U).Linear O :=
  have (X : WeilSystem S F O) : Mono ((kernel.ι (Adjunction.ofIsLeftAdjoint
      (restriction F U O)).unit).app X) := inferInstance
  linear_of_mono (kernel.ι (Adjunction.ofIsLeftAdjoint (restriction F U O)).unit)

instance : (extendedPart F O U).Linear O :=
  have (X : WeilSystem S F O) : Mono ((Adjunction.ofIsRightAdjoint
    (restriction F U O)).counit.app X) := inferInstance
  linear_of_mono (Adjunction.ofIsRightAdjoint (restriction F U O)).counit

end

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

/-- The sections of a complex with support outside `U`. -/
abbrev largeSupport (U : OpenPart S) : LargeComplex S F E ⥤ LargeComplex S F E :=
  ScalarExtension.mapKaroubi _ _ (supportPart F (IntegerRing E) U).rightDerivedFunctorPlus

/-- The restriction of a complex to `U`, extended by zero. -/
abbrev largeOpen (U : OpenPart S) : LargeComplex S F E ⥤ LargeComplex S F E :=
  ScalarExtension.mapKaroubi _ _ (extendedPart F (IntegerRing E) U).rightDerivedFunctorPlus

section

variable (S F) [S.IsAlgebraic] [NeZero (ℓ : k)]

/-- The inclusion of the equivariant derived category into the category of all complexes of Weil
sheaves. -/
abbrev toLarge : RationalComplex S F E ⥤ LargeComplex S F E :=
  toLattices S F E ⋙ ScalarExtension.mapKaroubi _ _ (latticeComplex S F E).ι

instance : (toLarge S F E).CommShift ℤ := inferInstance

instance : (toLarge S F E).IsTriangulated := inferInstance

/-- The inclusion of the equivariant derived category, on complexes with a lattice. -/
def toLargeIso : ofLattice S F E ⋙ toLarge S F E ≅
    (latticeComplex S F E).ι ⋙ ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _ :=
  Functor.isoWhiskerRight (toLatticesIso S F E) (ScalarExtension.mapKaroubi _ _ _) ≪≫
    ScalarExtension.ofKaroubiIso _ _

end

variable {E}

/-- The stalks of the cohomology of a complex at a point. -/
abbrev largeCohomology {P : (lisseEtaleTopology S F).Point} {r : ℕ}
    (f : frobeniusPoint^[r] P ≅ P) (j : ℤ) : LargeComplex S F E ⥤
      Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℕ × Multiplicative ℕ) :=
  largeHomology E j ⋙ largeStalk E f

/-- The stalks of the complex at the point `P` are zero: they have no elements that the transition
maps fix. -/
def IsZeroAt (P : GeometricPoint S F) : ObjectProperty (LargeComplex S F E) := fun X ↦
  ∀ (r : ℕ) (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint), r ≠ 0 → ∀ (j : ℤ)
    (v : (largeCohomology f j).obj X), ((largeCohomology f j).obj X).ρ (1, .ofAdd 1) v = v → v = 0

end WebsterWilliamson
