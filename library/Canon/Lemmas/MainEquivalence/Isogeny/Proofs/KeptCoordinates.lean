import Canon.Lemmas.InfinityCat.ElementsBaseChange
import Canon.Lemmas.MainEquivalence.Isogeny.AlgebraData
import Canon.Lemmas.MainEquivalence.Isogeny.CoordinateSpace
import Canon.Lemmas.MainEquivalence.Isogeny.KeptPullback
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.DatumSheaves

/-!
# Restriction to colours of sheaves on the global Hecke spaces with a datum

Sheaves on a space over the global Hecke spaces restrict to sheaves on a space over the local ones,
when points of the latter under operations with a colour as output are points of the former.  So it
is for the points of affine space over the algebra of a chain.

## Main definitions

* `MainEquivalence.globalDatumSheaves.keepColours`: the restriction, with
  `MainEquivalence.globalDatumSheaves.fromChains_keepColours`.
* `MainEquivalence.keptCoordinates χ hχ n`: chains on discs with coordinates among all chains with
  coordinates.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands

noncomputable section

namespace MainEquivalence

section Data

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {M M₁ : SSet.{u + 1}} {g : M ⟶ (globalAutomorphicPoints χ hχ).left}
  {g₁ : M₁ ⟶ (automorphicPoints k H X).left}
  (α : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
    (g₁ ≫ automorphicPoints.toOperation k H X) ⟶ M)
  (hα : α ≫ g = keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl ≫
    globalAutomorphicPoints.keptColour χ hχ)

include hα in
theorem keptDatum_toOperation : α ≫ g ≫ globalAutomorphicPoints.toOperation χ hχ =
    pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hα).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (globalAutomorphicPoints.keptColour_toOperation χ hχ)).trans
      (pullback.lift_fst_assoc _ _ _ _))))

include hα in
theorem keptDatum_toAlgebras : α ≫ g ≫ globalAutomorphicPoints.toAlgebras χ hχ =
    pullback.snd _ _ ≫ g₁ ≫ automorphicPoints.toAlgebras k H X :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hα).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (globalAutomorphicPoints.keptColour_toAlgebras χ hχ)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)))))

/-- The dg points under operations with a colour as output. -/
def keptDatumDgPoints :
    pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
        (pullback.fst (g₁ ≫ automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          g₁ ≫ automorphicPoints.toOperation k H X) ⟶
      dgPointsOver (g ≫ globalAutomorphicPoints.toAlgebras χ hχ) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm) ≫ α)
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      rw [Category.assoc, keptDatum_toAlgebras α hα, pullback.lift_snd_assoc, Category.assoc,
        Category.assoc]
      exact congrArg (_ ≫ ·) pullback.condition)

theorem keptDatumDgPoints_operations : keptDatumDgPoints α hα ≫ globalDatumOperations g =
    pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}) := by
  refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  rw [keptDatum_toOperation α hα]
  exact pullback.lift_fst_assoc _ _ _ _

variable [CharZero k]

/-- The restriction to colours. -/
def globalDatumSheaves.keepColours : globalDatumSheaves g ⟶ datumSheaves g₁ :=
  correspondenceFamily.keep HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
    (keptDatumDgPoints α hα) (keptDatumDgPoints_operations α hα) (pullback.lift_snd _ _ _)

/-- Pullback commutes with the restriction to colours. -/
theorem globalDatumSheaves.fromChains_keepColours :
    fromChains g ≫ keepColours α hα =
      globalHeckeSheaves.keepColours χ hχ ≫ datumSheaves.fromChains g₁ := by
  refine (keep_comp_pullback _ _ _ _ _ _ _ _ _ (pullback.lift_snd _ _ _) ?_).symm
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (pullback.lift_fst _ _ _)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hα)))))).symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)).trans
      (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)))))
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
          (Category.assoc _ _ _))))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)))))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))).symm

end Data

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (n : ℕ)

section Coordinates

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (n : ℕ)

/-- The chains with coordinates under operations with a colour as output, as chains over colours
with coordinates. -/
def pairColourCoordinates : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
    ((coordinateSpace k H X n).hom ≫ automorphicPoints.toOperation k H X) ⟶
      (nerveElements (keptColourChains k H X ≫ nerveMap (RootedColourChain.toPoint k H X))
        (chainCoordinates k H X n)).left :=
  pullback.lift (keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl)
    (pullback.snd _ _ ≫ pullback.snd _ _) (by
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ automorphicPoints.toChains k H X)
        (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _)))

/-- The chains over colours with their coordinates. -/
def colourCoordinates : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
    ((coordinateSpace k H X n).hom ≫ automorphicPoints.toOperation k H X) ⟶
      nerve (RootedColourChain.toPoint k H X ⋙ chainCoordinates k H X n).Elements :=
  have := isIso_nerveElementsPrecomp (keptColourChains k H X) (RootedColourChain.toPoint k H X)
    (chainCoordinates k H X n)
  pairColourCoordinates k H X n ≫ inv (nerveElementsPrecomp (keptColourChains k H X)
    (RootedColourChain.toPoint k H X) (chainCoordinates k H X n)) ≫ pullback.snd _ _

/-- The chain over a colour of a chain with coordinates. -/
theorem colourCoordinates_π : colourCoordinates k H X n ≫ nerveMap (CategoryOfElements.π _) =
    keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl ≫ keptColourChains k H X := by
  have := isIso_nerveElementsPrecomp (keptColourChains k H X) (RootedColourChain.toPoint k H X)
    (chainCoordinates k H X n)
  have h := (IsIso.inv_comp_eq _).2 (nerveElementsPrecomp_fst (keptColourChains k H X)
    (RootedColourChain.toPoint k H X) (chainCoordinates k H X n)).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) pullback.condition.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) h))))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))

/-- The coordinates are kept. -/
theorem colourCoordinates_toPoint : colourCoordinates k H X n ≫
    nerveMap (elementsPrecomp (RootedColourChain.toPoint k H X) (chainCoordinates k H X n)) =
      pullback.snd _ _ ≫ pullback.snd _ _ := by
  have := isIso_nerveElementsPrecomp (keptColourChains k H X) (RootedColourChain.toPoint k H X)
    (chainCoordinates k H X n)
  have h := (IsIso.inv_comp_eq _).2 (nerveElementsPrecomp_snd (keptColourChains k H X)
    (RootedColourChain.toPoint k H X) (chainCoordinates k H X n)).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h)).trans
    (pullback.lift_snd _ _ _))

end Coordinates

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (n : ℕ)

/-- The coordinates of a chain over a colour, among those of all chains. -/
abbrev includeCoordinates : (RootedColourChain.toPoint k H X ⋙ chainCoordinates k H X n).Elements ⥤
    (globalCoordinates χ hχ n).Elements :=
  elementsPrecomp (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) (globalCoordinates χ hχ n)

/-- **The chains on discs with coordinates** among all chains with coordinates. -/
def keptCoordinates : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
    ((coordinateSpace k H X n).hom ≫ automorphicPoints.toOperation k H X) ⟶
      (globalCoordinateSpace χ hχ n).left :=
  pullback.lift (keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl ≫
      globalAutomorphicPoints.keptColour χ hχ)
    (colourCoordinates k H X n ≫ nerveMap (includeCoordinates χ hχ n)) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ?_))
      exact (congrArg (· ≫ nerveMap (CategoryTheory.Sum.inl_ _ (ScalarPoint k) ⋙
        Collage.inclRight (P := partMaps χ hχ))) (colourCoordinates_π k H X n).symm).trans
          ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm))

theorem keptCoordinates_hom : keptCoordinates χ hχ n ≫ (globalCoordinateSpace χ hχ n).hom =
    keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl ≫
      globalAutomorphicPoints.keptColour χ hχ :=
  pullback.lift_fst _ _ _

end MainEquivalence
