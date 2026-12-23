import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.FirstClauses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.FinitePointsLocality

/-!
# Pairs of a point of a scheme and a point of a de Rham prestack generate

Let `V` be a scheme with derived stack `V̂` and `A` separated of finite type. Maps from
`V̂ × A_dR` into derived stacks are determined by the pairs, over an ordinary algebra, of a point
of `V` and a point of `A` over the reduced quotient.

## Main definitions

* `LanglandsStatement.RankOne.PairPoints`: these pairs.
* `LanglandsStatement.RankOne.pairPointsMap`: them among the points of the product.

## Main results

* `LanglandsStatement.RankOne.isLocalAlong_pairPointsMap`: they generate.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne _root_.LanglandsStatement

variable {k : Type u} [Field k] (V A : Over (Spec (CommRingCat.of k)))

/-- The points of `V` with a point of `A` over the reduced quotient. -/
abbrev PairPoints : Type (u + 1) :=
  (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V) ⋙
    discreteReduction k ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj A).Elements

namespace PairPoints

variable {V A}

/-- The point of `V`. -/
abbrev fstPoint : PairPoints V A ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj V).Elements :=
  CategoryOfElements.π _

/-- The algebra. -/
abbrev alg : PairPoints V A ⥤ CommAlgCat.{u} k :=
  fstPoint ⋙ CategoryOfElements.π _

/-- The point of `A` over the reduced quotient. -/
abbrev sndPoint : PairPoints V A ⥤ PointedPoints.Points (discreteReduction k) A :=
  elementsBaseMap _ _

/-- The algebra is that of the second point. -/
theorem nerveMap_sndPoint_alg :
    nerveMap (sndPoint (V := V) (A := A)) ≫
        nerveMap (PointedPoints.alg (Ψ := discreteReduction k) (X := A)) =
      nerveMap (alg (V := V) (A := A)) :=
  rfl

end PairPoints

/-- The points over ordinary algebras of a de Rham prestack are points over reduced quotients. -/
theorem isPullback_toDeRham :
    IsPullback (nerveMap (PointedPoints.alg (Ψ := discreteReduction k) (X := A)))
      (PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k))
      (animatedAlgebras.ofAlgebraFunctor k) (schemeDeRham A).obj.hom := by
  let N := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj A)
  have hbig := isPullback_nerve_elementsBaseMap (discreteReduction k)
    ((Scheme.schemePoints (CommRingCat.of k)).obj A)
  have hlow := (isPullback_fibreProduct N.pointsProjection (animatedAlgebras.reducedPiZero k)).flip
  rw [← ofAlgebraFunctor_reducedPiZero k] at hbig
  have e : PointedPoints.toDeRham (Ψ := discreteReduction k) (X := A)
      (ofAlgebraFunctor_reducedPiZero k) ≫ (fibreProduct N.pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ SemiCartesianMonoidalCategory.fst _ _ =
          nerveMap (elementsBaseMap _ _) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SemiCartesianMonoidalCategory.fst _ _)
      (SSet.Subcomplex.lift_ι _ _)).trans (CartesianMonoidalCategory.lift_fst _ _))
  rw [← e] at hbig
  exact IsPullback.of_bot hbig rfl hlow

variable {V A} {Q : Prestack k}

/-- The first points lie over the algebras. -/
theorem PairPoints.nerveMap_fstPoint_hom :
    nerveMap (PairPoints.fstPoint (V := V) (A := A)) ≫ ((schemeOrdinaryPoints k).obj V).hom =
      nerveMap (PairPoints.alg (V := V) (A := A)) ≫ animatedAlgebras.ofAlgebraFunctor k :=
  (Category.assoc (nerveMap (PairPoints.fstPoint (V := V) (A := A))) (nerveMap
    (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V)))
      (animatedAlgebras.ofAlgebraFunctor k)).symm

/-- The second points lie over the algebras. -/
theorem PairPoints.nerveMap_sndPoint_hom :
    (nerveMap (PairPoints.sndPoint (V := V) (A := A)) ≫
        PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)) ≫ (schemeDeRham A).obj.hom =
      nerveMap (PairPoints.alg (V := V) (A := A)) ≫ animatedAlgebras.ofAlgebraFunctor k :=
  (Category.assoc _ _ _).trans
    ((congrArg (nerveMap (PairPoints.sndPoint (V := V) (A := A)) ≫ ·)
      (PointedPoints.toDeRham_hom (ofAlgebraFunctor_reducedPiZero k))).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) PairPoints.nerveMap_sndPoint_alg)))

/-- Both points lie over the same algebras. -/
theorem PairPoints.comp_proj_eq (η : (schemeOrdinaryPoints k).obj V ⟶ Q.obj) :
    (nerveMap (PairPoints.fstPoint (V := V) (A := A)) ≫ η.left) ≫ Q.obj.hom =
      (nerveMap (PairPoints.sndPoint (V := V) (A := A)) ≫
        PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)) ≫ (schemeDeRham A).obj.hom :=
  (Category.assoc _ _ _).trans
    ((congrArg (nerveMap (PairPoints.fstPoint (V := V) (A := A)) ≫ ·) (Over.w η)).trans
      (PairPoints.nerveMap_fstPoint_hom.trans PairPoints.nerveMap_sndPoint_hom.symm))

/-- The pairs among the points of the product with a prestack that receives the points of `V`. -/
def pairPointsMap (η : (schemeOrdinaryPoints k).obj V ⟶ Q.obj) :
    Over.mk (nerveMap (PairPoints.alg (V := V) (A := A)) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (Prestack.prod Q (schemeDeRham A)).obj :=
  Over.homMk
    (pullback.lift (nerveMap PairPoints.fstPoint ≫ η.left)
      (nerveMap PairPoints.sndPoint ≫
        PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)) (PairPoints.comp_proj_eq η))
    ((pullback.lift_snd_assoc _ _ (PairPoints.comp_proj_eq η) _).trans
      PairPoints.nerveMap_sndPoint_hom)

/-- **The pairs generate** the product of the derived stack of `V` with `A_dR`. -/
theorem isLocalAlong_pairPointsMap [CharZero k] [LocallyOfFiniteType A.hom] [IsSeparated A.hom]
    (η : (schemeOrdinaryPoints k).obj V ⟶ Q.obj)
    (hη : SSet.IsUniversalMapTo IsDerivedStack η) (Z : Prestack k) (hZ : IsDerivedStack Z.obj) :
    SSet.IsLocalAlong (pairPointsMap (A := A) η) Z.obj := by
  let X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj V)
  let D := (schemeDeRham A).obj
  have h := (isPullback_nerve_elementsBaseMap
      (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V))
      (discreteReduction k ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj A)).paste_vert
    (isPullback_toDeRham A)
  let e := h.isoPullback
  let l : Over.mk (nerveMap (PairPoints.alg (V := V) (A := A)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶
      Over.mk (pullback.snd X.animatedPoints.hom D.hom ≫ D.hom) :=
    Over.homMk e.hom (by
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ D.hom) h.isoPullback_hom_snd)).trans ?_
      rfl)
  have hl : SSet.IsLocalAlong l Z.obj :=
    SSet.isLocalAlong_of_leftAnodyne _ (MorphismProperty.of_isIso _ e.hom) Z.property
  have hp := X.isLocalAlong_pairsMap_of_isUniversalMapTo (isEquivalence_toAnimated k)
    (fun _ => inferInstance) η hη Z.property
    (fun Y hY => isDerivedStack_mappingPrestack ⟨Y, hY⟩ Z hZ) (schemeDeRham A).property
    (D := D) (Over.homMk (nerveMap PointedPoints.incl ≫
        PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)) (by
      rw [Category.assoc, PointedPoints.toDeRham_hom]; rfl) :
      Over.mk (nerveMap (PointedPoints.incl (Ψ := discreteReduction k) (X := A)) ≫
        nerveMap PointedPoints.alg ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ D)
    (fun W hW => PointedPoints.isLocalAlong_incl (ofAlgebraFunctor_reducedPiZero k)
      (isEquivalence_toAnimated k) hW)
    (fun d => ⟨_, congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
      (nerveEquiv.symm_apply_apply _).symm⟩)
  have key : pairPointsMap (A := A) η =
      l ≫ (Over.homMk (V := (Prestack.prod Q (schemeDeRham A)).obj)
        (pairsMap η.left (Over.w η) D.hom) (pairsMap_hom η.left (Over.w η) D.hom) :
          Over.mk (pullback.snd X.animatedPoints.hom D.hom ≫ D.hom) ⟶ _) := by
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · refine (pullback.lift_fst _ _ _).trans ?_
      refine Eq.trans ?_ ((congrArg (e.hom ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _).symm)
      exact (congrArg (· ≫ η.left) h.isoPullback_hom_fst.symm).trans (Category.assoc _ _ _)
    · refine (pullback.lift_snd _ _ _).trans ?_
      refine Eq.trans ?_ ((congrArg (e.hom ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
        (Category.assoc _ _ _).symm)
      exact h.isoPullback_hom_snd.symm
  rw [key]
  exact hl.comp hp

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
