import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionTransfer

/-!
# The complexes behind duality along a closed immersion

For a closed immersion `g : X ⟶ Y` the two complexes compared are modules over `D_X ⊗ g⁻¹D_Y`:
`D_{Y←X} ⊗ I_X`, the tensor product for the second action, and `Hom(D_{Y←X}, g⁻¹I_Y)` for the
first action, with `I_X` and `I_Y` the resolutions used by the dualities. The terms of both are
compared through `D_{X→Y} ⊗ -` for the first action.

## Main definitions

* `ClassicalLanglands.transferSecondTensor`, `ClassicalLanglands.transferFirstTensor`
* `ClassicalLanglands.transferDualityResolution`,
  `ClassicalLanglands.embeddingDualityResolution`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y)

/-- The tensor product with `D_{Y←X}` over the second action, with the first one carried along. -/
abbrev transferSecondTensor : SheafOfModules.{u} (biOperatorSheaf X) ⥤ SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback g.left.base)) :=
  RelativeBimodule.secondTensor (hasConstants_transferBimoduleLeft g)
    (isTensorPair_biOperators X) (hφ := (rfl : (firstFactor X).hom =
      firstFactorPresheaf X ≫ toBiOperatorSheaf X)) (hπ := (rfl : (secondFactor X).hom =
      secondFactorPresheaf X ≫ toBiOperatorSheaf X))

instance : (transferSecondTensor g).Additive := IsTensorPair.liftFunctor_additive ..

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The tensor product with `D_{X→Y}` over the first action, with the second one carried along. -/
abbrev transferFirstTensor : SheafOfModules.{u} (biOperatorSheaf Y) ⥤ SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback g.left.base)) :=
  (transferBimodule g).liftTensor (hasConstants_transferBimodule g)
    (φ := secondFactor Y) (ψ := firstFactor Y) (toE := toBiOperatorSheaf Y)
    (isTensorPair_biOperators Y).symm (hφ := (rfl : (secondFactor Y).hom =
      secondFactorPresheaf Y ≫ toBiOperatorSheaf Y)) (hψ := (rfl : (firstFactor Y).hom =
      firstFactorPresheaf Y ≫ toBiOperatorSheaf Y))

instance : (transferFirstTensor g).Additive := IsTensorPair.pullbackFunctor_additive ..

/-- Homomorphisms out of `D_{Y←X}` into inverse images, with the second action carried along. -/
abbrev transferBiRestriction : SheafOfModules.{u} (biOperatorSheaf Y) ⥤ SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback g.left.base)) :=
  RelativeBimodule.biRestriction (hasConstants_transferBimoduleLeft g)
    (isTensorPair_biOperators Y) (toE := toBiOperatorSheaf Y) (φ := firstFactor Y)
    (π := secondFactor Y) rfl rfl

instance : (transferBiRestriction g).Additive := by
  have := IsTensorPair.inverseImageFunctor_additive (f := g.left.base) (isTensorPair_biOperators Y)
    (toE := toBiOperatorSheaf Y) (φ := firstFactor Y) (π := secondFactor Y) rfl rfl
    (isTensorPair_pairPresheaf ((operatorConstants Y).pullback g.left.base)
      ((operatorConstants Y).pullback g.left.base))
    (toE' := toPairSheaf ((operatorConstants Y).pullback g.left.base)
      ((operatorConstants Y).pullback g.left.base))
    (φ' := pairFirst ((operatorConstants Y).pullback g.left.base)
      ((operatorConstants Y).pullback g.left.base))
    (π' := pairSecond ((operatorConstants Y).pullback g.left.base)
      ((operatorConstants Y).pullback g.left.base)) rfl rfl
  unfold transferBiRestriction RelativeBimodule.biRestriction
  infer_instance

/-- `D_{Y←X} ⊗ I_X`, for the second action. -/
def transferDualityResolution : CochainComplex (SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback g.left.base))) ℤ :=
  ((transferSecondTensor g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (dualityResolution X)

/-- `Hom(D_{Y←X}, g⁻¹I_Y)`, for the first action. -/
def embeddingDualityResolution : CochainComplex (SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback g.left.base))) ℤ :=
  ((transferBiRestriction g).mapHomologicalComplex (ComplexShape.up ℤ)).obj (dualityResolution Y)

/-- A right adjoint of a functor of sheaves of modules that keeps monomorphisms takes K-injective
complexes to K-injective complexes. -/
private theorem isKInjective_map_of_adjunction {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {R : Sheaf J RingCat.{u}}
    {S : Sheaf K RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}] {F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S}
    {G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} R} [G.Additive] (adj : F ⊣ G)
    (hF : F.PreservesMonomorphisms) {i : IsRightCancelAdd ℤ} {h : G.PreservesZeroMorphisms}
    (I : HomologicalComplex (SheafOfModules.{u} S) (@ComplexShape.up ℤ _ i _))
    (hI : CochainComplex.IsKInjective I) : CochainComplex.IsKInjective
      ((@Functor.mapHomologicalComplex _ _ _ _ _ _ _ G h (@ComplexShape.up ℤ _ i _)).obj I) := by
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels F
  have := Functor.preservesFiniteLimits_of_preservesHomology F
  have := Functor.preservesFiniteColimits_of_preservesHomology F
  exact Adjunction.isKInjective_map adj I

/-- `Hom(D_{Y←X}, g⁻¹I_Y)` is K-injective along a closed embedding with `D_{Y←X}` flat from the
right and tensor products killed by equations of `X`. -/
theorem isKInjective_embeddingDualityResolution
    (hf : Topology.IsClosedEmbedding g.left.base) (hflat : (transferBimoduleLeft g).IsStalkFlat)
    (hT : ∀ N, IsAnnihilated ((transferBimoduleLeft g).sheafTensorOnSheaves.obj N)) :
    (embeddingDualityResolution g).IsKInjective := by
  unfold embeddingDualityResolution
  refine isKInjective_map_of_adjunction (G := transferBiRestriction g)
    (RelativeBimodule.biImageAdjunction (hasConstants_transferBimoduleLeft g)
    (isTensorPair_biOperators Y) (toE := toBiOperatorSheaf Y) (φ := firstFactor Y)
    (π := secondFactor Y) rfl rfl hf hT) (RelativeBimodule.preservesMonomorphisms_biImage
    (hasConstants_transferBimoduleLeft g)
    (isTensorPair_biOperators Y) (toE := toBiOperatorSheaf Y) (φ := firstFactor Y)
    (π := secondFactor Y) rfl rfl hf hflat) _ inferInstance

end SatakePackage.ClassicalLanglands

end
