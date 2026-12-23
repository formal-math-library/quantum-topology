import Canon.Lemmas.MainEquivalence.Isogeny.AlgebraData

/-!
# Maps of the global Hecke spaces with a datum on the chains

A functor takes the chains of Hecke actions of one group with a datum, such as a point of affine
space over the algebra, to the chains of another group, over the operations and the algebras.  It
gives a map of the global Hecke spaces.

## Main definitions

* `MainEquivalence.globalCoordinateMap`: the map of the global Hecke spaces.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat
  LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {F : HeckeChain χ₁ hχ₁ ⥤ Type (u + 1)}
  {b : F.Elements ⥤ HeckeChain χ₂ hχ₂}
  (hb : b ⋙ HeckeChain.toBase χ₂ hχ₂ = CategoryOfElements.π F ⋙ HeckeChain.toBase χ₁ hχ₁)

/-- **The map of the global Hecke spaces with a datum** to those of another group. -/
def globalCoordinateMap : (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) F).left ⟶
    (globalAutomorphicPoints χ₂ hχ₂).left :=
  pullback.lift ((nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) F).hom ≫
      (globalAutomorphicPoints χ₁ hχ₁).hom)
    (pullback.snd _ _ ≫ nerveMap b) (((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) pullback.condition)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ nerveMap (HeckeChain.toBase χ₁ hχ₁)) pullback.condition).trans
          ((Category.assoc _ _ _).trans
            (congrArg (pullback.snd _ _ ≫ ·) (congrArg nerveMap hb).symm)))))

/-- It lies over the operations and the algebras. -/
theorem globalCoordinateMap_hom : globalCoordinateMap hb ≫ (globalAutomorphicPoints χ₂ hχ₂).hom =
    (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) F).hom ≫
      (globalAutomorphicPoints χ₁ hχ₁).hom :=
  pullback.lift_fst _ _ _

/-- Its chains are the images under the functor. -/
theorem globalCoordinateMap_toChains :
    globalCoordinateMap hb ≫ globalAutomorphicPoints.toChains χ₂ hχ₂ =
      pullback.snd _ _ ≫ nerveMap b :=
  pullback.lift_snd _ _ _

/-- The operation is kept. -/
theorem globalCoordinateMap_toOperation :
    globalCoordinateMap hb ≫ globalAutomorphicPoints.toOperation χ₂ hχ₂ =
      (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) F).hom ≫
        globalAutomorphicPoints.toOperation χ₁ hχ₁ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (globalCoordinateMap_hom hb)).trans
    (Category.assoc _ _ _))

/-- The algebra is kept. -/
theorem globalCoordinateMap_toAlgebras :
    globalCoordinateMap hb ≫ globalAutomorphicPoints.toAlgebras χ₂ hχ₂ =
      (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) F).hom ≫
        globalAutomorphicPoints.toAlgebras χ₁ hχ₁ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (globalCoordinateMap_hom hb)).trans
    (Category.assoc _ _ _))

/-- The operations of the dg points are kept. -/
theorem globalCoordinateMap_operations :
    dgPointsOverMap (globalCoordinateMap hb) (globalCoordinateMap_toAlgebras hb) ≫
        globalOperations χ₂ hχ₂ =
      globalDatumOperations (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) F).hom := by
  rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (globalCoordinateMap_toOperation hb)

end MainEquivalence
