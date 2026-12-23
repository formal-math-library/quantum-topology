import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.Lifts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.Extension
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.ChainPoints

/-!
# The crystal family on pairs of tuples and points in reductions

Composing the map to chains of affine points with the modules of the crystals gives a family over
the resolved algebras and the positions.  It sends coCartesian maps of tuples, with any maps of
points, to coCartesian edges, and is a family at dg points of prestacks compared with the schemes.

## Main definitions and results

* `SatakeTheory.SmoothCrystalsLight.reductionPairs.family`, with `family_proj`: the family;
* `SatakeTheory.SmoothCrystalsLight.reductionPairs.isFamily_family`: it is a family at dg points;
* `SatakeTheory.SmoothCrystalsLight.reductionPairs.isCoCartesianEdge_family`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.diagramMappingSimplex SSet

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight.AffineCrystalPoint

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals _root_.AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] [CharZero k]
  {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- **A coCartesian map of tuples of D-modules gives a coCartesian edge**, along any map of
points. -/
theorem isCoCartesianEdge_family {z w : AffineCrystalPoint P} (θ : z ⟶ w)
    (hθ : (DModuleTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((DModuleTuple.proj.{u} (P := P)).map θ.point.tuple) θ.point.tuple) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((family P).app (op ⦋1⦌) (ComposableArrows.mk₁ θ)) := by
  have hF := DModuleTuple.isStronglyCocartesian_forget (P := P)
    (fun X hX => (inferInstance : Smooth (⟨X, hX⟩ : P.FullSubcategory).obj.hom)) θ.point.tuple
  exact @isCoCartesianEdge_affineFamily_of_isStronglyCocartesian _ _ _ _ _
    (IndexedCrystalPoint.crystal P (affineSchemes k)) (IndexedCrystalPoint.base P (affineSchemes k))
    (IndexedCrystalPoint.crystal_proj P _) _ _ θ
    (CrystalPoint.isStronglyCocartesian_crystalTuples_map
      ((IndexedCrystalPoint.toCrystalPoint P (affineSchemes k)).map θ) hF)

end SatakeTheory.RankOne.SmoothCrystalsLight.AffineCrystalPoint

namespace SatakeTheory.RankOne.SmoothCrystalsLight.reductionPairs

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The algebras of points in reductions. -/
def algebras {C : Type (u + 1)} [Category.{u} C] (G : C ⥤ Over (Spec (CommRingCat.of k))) :
    diagramMappingSimplex (ReductionPoint.diagram G) ⟶ nerve (CommAlgCat.{u} k) where
  app _ := ↾fun x => x.2 ⋙ ReductionPoint.forget _
  naturality _ _ _ := rfl

variable (k) in
/-- The resolved algebras of points in reductions, as a cocone. -/
def resolvedAlgebras {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ Over (Spec (CommRingCat.of k))) :
    ReductionPoint.diagram G ⟶ (CategoryTheory.Functor.const C).obj (DGAlgebra k) where
  app c := nerveMap (ReductionPoint.forget (G.obj c)) ≫ resolvedPoints k
  naturality _ _ _ := rfl

/-- The map of the cocone is the resolution of the algebras. -/
theorem desc_resolvedAlgebras {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ Over (Spec (CommRingCat.of k))) :
    desc (resolvedAlgebras k G) = algebras k G ≫ resolvedPoints k :=
  rfl

/-- A composite of maps of simplicial sets at a simplex. -/
theorem app_comp_of_eq {X Y Z : SSet.{u + 1}} (f : X ⟶ Y) (g : Y ⟶ Z) {d : SimplexCategoryᵒᵖ}
    (x : X.obj d) {y : Y.obj d} (h : f.app d x = y) : (f ≫ g).app d x = g.app d y :=
  congrArg (g.app d) h

/-- A chain of one map is determined by it. -/
theorem mk₁_hom {C : Type*} [Category C] (F : ComposableArrows C 1) :
    ComposableArrows.mk₁ F.hom = F :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (P : ObjectProperty (Over (Spec (CommRingCat.of k))))
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- **The crystal family at points in reductions.** -/
def family : (reductionPairs P : SSet.{u + 1}) ⟶ moduleFamily k :=
  toAffinePoint P ≫ AffineCrystalPoint.family P

omit [CharZero k] in
/-- The chains of affine points have the algebras and positions of the pairs. -/
theorem toAffinePoint_pairs :
    toAffinePoint P ≫ nerveMap (IndexedCrystalPoint.base P (affineSchemes k)) ≫
        (affinePairs k).hom =
      lift ((reductionPairs P).ι ≫ snd _ _ ≫ algebras k P.ι)
        ((reductionPairs P).ι ≫ fst _ _ ≫ operatorToNFin (DModuleTuple.proj (P := P))) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact congrArg (fun F : ComposableArrows (CommAlgCat.{u} k × FinPtd.{u + 1}) d.unop.len =>
    (F ⋙ CategoryTheory.Prod.fst _ _, F ⋙ CategoryTheory.Prod.snd _ _))
    (toAffinePoint_base P x)

/-- The family lies over the resolved algebras and the positions. -/
theorem family_proj :
    family P ≫ moduleFamilyProj k =
      lift ((reductionPairs P).ι ≫ snd _ _ ≫ algebras k P.ι ≫ resolvedPoints k)
        ((reductionPairs P).ι ≫ fst _ _ ≫ operatorToNFin (DModuleTuple.proj (P := P))) := by
  rw [family, Category.assoc, AffineCrystalPoint.family_proj,
    reassoc_of% (toAffinePoint_pairs P), lift_whiskerRight]
  simp only [Category.assoc]

/-- **CoCartesian maps of tuples give coCartesian edges**, along any maps of points. -/
theorem isCoCartesianEdge_family (e : (reductionPairs P : SSet.{u + 1}) _⦋1⦌)
    (he : (DModuleTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((DModuleTuple.proj.{u} (P := P)).map
        (show ComposableArrows (DModuleTuple P) 1 from e.1.1).hom)
      (show ComposableArrows (DModuleTuple P) 1 from e.1.1).hom) :
    IsCoCartesianEdge (moduleFamilyProj k) ((family P).app _ e) := by
  obtain ⟨⟨σ, ⟨d, t⟩⟩, hd⟩ := e
  change σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = d at hd
  subst hd
  rw [family, app_comp_of_eq (toAffinePoint P) (AffineCrystalPoint.family P)
    (d := op ⦋1⦌) _ (mk₁_hom (C := AffineCrystalPoint P) (chain σ t)).symm]
  exact AffineCrystalPoint.isCoCartesianEdge_family _ he

variable {F : P.FullSubcategory ⥤ Prestack k}
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

omit [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] in
/-- The algebras of the dg points of points in reductions are their resolved algebras. -/
theorem toPointsFamily_algebras :
    ReductionPoint.toPointsFamily η ≫ dgPointsAlgebras (F ⋙ Prestack.deRhamFunctor k) =
      resolvedAlgebras k P.ι :=
  NatTrans.ext (funext fun c => ReductionPoint.toDgPoints_algebra (η.app c))

/-- **The crystal family is a family at dg points of the de Rham prestacks.** -/
theorem isFamily_family :
    IsFamily (operatorToNFin (DModuleTuple.proj (P := P)))
      (ReductionPoint.toPointsFamily η ≫ dgPointsAlgebras (F ⋙ Prestack.deRhamFunctor k)) (𝟙 _)
      (moduleFamilyProj k) (𝟙 (reductionPairs P : SSet.{u + 1})) (family P) where
  comp := by
    rw [family_proj, toPointsFamily_algebras P η, Category.id_comp, pairsBase, Category.comp_id,
      desc_resolvedAlgebras]
  edge e he := isCoCartesianEdge_family P e (isStronglyCocartesian_of_degenerate _ _ he)

end SatakeTheory.RankOne.SmoothCrystalsLight.reductionPairs

end
