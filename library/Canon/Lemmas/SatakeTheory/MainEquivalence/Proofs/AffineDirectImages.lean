import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingInputs
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PerfectCoefficient
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineFamily

/-!
# Direct images to perfect Artin stacks

On a perfect Artin stack the structure sheaf is compact.  Direct images between perfect Artin stacks
preserve coproducts and satisfy the projection formula.  So do the direct images from affine
families of local systems.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main definition and results

* `SatakeTheory.MainEquivalence.colourAdjunction`: direct images in monoidal homotopy categories.
* `SatakeTheory.MainEquivalence.factorsFiniteSums_unitObject_of_isPerfectArtinStack`
* `SatakeTheory.MainEquivalence.isIso_projectionMap_of_isPerfectArtinStack`
* `SatakeTheory.MainEquivalence.preservesCoproducts_of_isPerfectArtinStack`
* `SatakeTheory.MainEquivalence.preservesCoproducts_push`: families of local systems.
* `SatakeTheory.MainEquivalence.factorsFiniteSums_unitObject_localSystems`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry InfinityCat SSet
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap

section Perfect

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- The structure sheaf of a perfect Artin stack is compact. -/
theorem factorsFiniteSums_unitObject_of_isPerfectArtinStack (hY : IsPerfectArtinStack Y) :
    factorsFiniteSums.{u} _ (unitObject Y) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm Y
  let : ExactPairing (𝟙_ (ColoursQCoh hm Y)) (𝟙_ (ColoursQCoh hm Y)) := exactPairingUnit
  exact Triangulated.factorsFiniteSums_of_fullyFaithful (F := toColours hm Y)
    ((factorsFiniteSums.{u} _).prop_of_iso e.symm (factorsFiniteSums_of_exactPairing hY _ (𝟙_ _)))

section Colours

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k)) {f : X ⟶ Y}

/-- Direct images of sheaves in the monoidal homotopy categories. -/
def colourAdjunction
    {S : StableHomotopy (isStableCategory_qcoh X) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (adj : hoPull f ⊣ S) :
    pullbackColourMap hm f ⊣ (toColours hm X).inv ⋙ S ⋙ toColours hm Y :=
  (((toColours hm Y).asEquivalence.symm.toAdjunction.comp adj).comp
    (toColours hm X).asEquivalence.toAdjunction).ofNatIsoLeft
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (toColours hm Y).inv (toColoursPull hm f) ≪≫
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (toColours hm Y).asEquivalence.counitIso _ ≪≫
              Functor.leftUnitor _)

/-- **The projection formula** between perfect Artin stacks. -/
theorem isIso_projectionMap_of_isPerfectArtinStack (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y) {S : ColoursQCoh hm X ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm f ⊣ S) (M : ColoursQCoh hm Y) (N : ColoursQCoh hm X) :
    IsIso (adj.projectionMap M N) := by
  obtain ⟨G, a, hG, -⟩ := exists_pushforward_perfect hm f hX hY
  exact Operators.isIso_projectionMap (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
    (isSymMonFunctor_pullback hm f) a hG adj M N

end Colours

/-- **Direct images between perfect Artin stacks** preserve coproducts. -/
theorem preservesCoproducts_of_isPerfectArtinStack (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y) {f : X ⟶ Y}
    {S : StableHomotopy (isStableCategory_qcoh X) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (adj : hoPull f ⊣ S) (J : Type u) : PreservesColimitsOfShape (Discrete J) S := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let T := toColours hm X
  let L := toColours hm Y
  let R := T.inv ⋙ S ⋙ L
  let a : pullbackColourMap hm f ⊣ R := colourAdjunction hm adj
  obtain ⟨ι, x, hx, hdet⟩ := exists_dualisable_generators hm hY
  have : R.Additive := a.right_adjoint_additive
  have : PreservesColimitsOfShape (Discrete J) R := by
    refine preservesCoproducts_of_compact.{u} a (fun p : ι × ℤ => (x p.1)⟦p.2⟧)
      (fun p n => ⟨⟨p.1, p.2 + n⟩, ⟨(shiftFunctorAdd _ p.2 n).app (x p.1)⟩⟩)
      (fun Z hZ => hdet Z fun l n => hZ ⟨l, n⟩) (fun p => ?_) (fun p => ?_) J
    · obtain ⟨P, ⟨_⟩⟩ := hx p.1 p.2
      exact factorsFiniteSums_of_exactPairing hY _ P
    · obtain ⟨P, ⟨_⟩⟩ := hx p.1 p.2
      let := Functor.Monoidal.mapExactPairing (pullbackColourMap hm f) ((x p.1)⟦p.2⟧) P
      exact factorsFiniteSums_of_exactPairing hX _ ((pullbackColourMap hm f).obj P)
  exact preservesColimitsOfShape_of_natIso (F := T ⋙ R ⋙ L.inv)
    (Functor.isoWhiskerRight T.asEquivalence.unitIso.symm (S ⋙ L ⋙ L.inv) ≪≫
      Functor.leftUnitor _ ≪≫ Functor.isoWhiskerLeft S L.asEquivalence.unitIso.symm ≪≫
        Functor.rightUnitor _)

end Perfect

section LocalSystems

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)] (hGd : HopfAlgebra.IsReductive k Hd)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)

include hGd hη

/-- **Direct images from affines to local systems** preserve coproducts. -/
theorem preservesCoproducts_push {R : Type u} [CommRing R] [Algebra k R]
    (F : AffineFamily (localSystems X BG) R) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) F.push :=
  have := hGd.1
  have ⟨_, hc⟩ := exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated k)
    ⟨_, F.isStronglyInitial_point⟩
  preservesCoproducts_of_isPerfectArtinStack (isPerfectArtinStack_of_isStronglyInitial hc)
    (isPerfectArtinStack_localSystems hGd hη) F.adj J

/-- **The structure sheaf of the stack of local systems** is compact. -/
theorem factorsFiniteSums_unitObject_localSystems :
    factorsFiniteSums.{u} _ (unitObject (localSystems X BG)) :=
  have := hGd.1
  factorsFiniteSums_unitObject_of_isPerfectArtinStack (isPerfectArtinStack_localSystems hGd hη)

end LocalSystems

end SatakeTheory.MainEquivalence
