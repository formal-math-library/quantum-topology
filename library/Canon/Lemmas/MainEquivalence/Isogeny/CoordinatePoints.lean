import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.InfinityCat.ElementsBaseChange
import Canon.Lemmas.MainEquivalence.Isogeny.AlgebraData
import Canon.Lemmas.SatakeTheory.Existence.MiddleSpace
import Canon.Lemmas.SatakeTheory.Tori.Fibres.StackTuples

/-!
# Chains of modifications with a point of affine space

Let the prestack `Z` of a functor of commutative algebras be an affine space.  Chains with a point
of affine space over their algebra are then pairs of a chain and a point of `Z`.

## Main definitions

* `MainEquivalence.coordinatePoint χ hχ α`: the point of `Z` of a chain with coordinates.
* `MainEquivalence.coordinateDgPoint χ hχ α`: the same for dg points and the de Rham prestack.

## Main results

* `MainEquivalence.isPullback_coordinatePoint`, `MainEquivalence.exists_isPullback_coordinatePoint`
* `MainEquivalence.isPullback_coordinateDgPoint`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands
open DerivedGeometry.ClassicalPrestack (classicalPoints isPullback_classicalPoints)

noncomputable section

namespace MainEquivalence

/-- Maps of elements are equal when their maps of objects are. -/
theorem elements_hom_heq {C : Type*} [Category* C] {E : C ⥤ Type*} {x y x' y' : E.Elements}
    (hx : x = x') (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'} (h : HEq f.1 f'.1) : HEq f f' := by
  subst hx hy
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u} (α : affineCoordinates k n ≅ F ⋙ uliftFunctor.{u + 1})

/-- The algebra of a chain. -/
abbrev chainAlgebra : HeckeChain χ hχ ⥤ CommAlgCat.{u} k :=
  HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _

/-- Coordinates as points of a prestack in sets. -/
def coordinateElements : (affineCoordinates k n).Elements ⥤ F.Elements where
  obj x := ⟨x.1, (α.hom.app x.1 x.2).down⟩
  map f := ⟨f.1, congrArg ULift.down ((NatTrans.naturality_apply α.hom f.1 _).symm.trans
    (congrArg (α.hom.app _) f.2))⟩

omit [IsProper X.hom] in
/-- They are the same. -/
theorem isIso_nerveMap_coordinateElements : IsIso (nerveMap (coordinateElements α)) := by
  let G : F.Elements ⥤ (affineCoordinates k n).Elements :=
    { obj := fun x => ⟨x.1, α.inv.app x.1 ⟨x.2⟩⟩
      map := fun f => ⟨f.1, (NatTrans.naturality_apply α.inv f.1 _).symm.trans
        (congrArg (fun z => α.inv.app _ ⟨z⟩) f.2)⟩ }
  have h₁ : ∀ x, (coordinateElements α ⋙ G).obj x = x := fun x =>
    congrArg (Sigma.mk x.1) (α.hom_inv_id_app_apply x.1 x.2)
  have h₂ : ∀ x, (G ⋙ coordinateElements α).obj x = x := fun x =>
    congrArg (Sigma.mk x.1) (congrArg ULift.down (α.inv_hom_id_app_apply x.1 ⟨x.2⟩))
  exact ⟨nerveMap G, congrArg nerveMap (CategoryTheory.Functor.hext h₁ fun x y f =>
    elements_hom_heq (h₁ x) (h₁ y) HEq.rfl : coordinateElements α ⋙ G = 𝟭 _),
    congrArg nerveMap (CategoryTheory.Functor.hext h₂ fun x y f =>
      elements_hom_heq (h₂ x) (h₂ y) HEq.rfl : G ⋙ coordinateElements α = 𝟭 _)⟩

/-- The point of the prestack of a chain with coordinates. -/
def coordinatePoint :
    (globalCoordinateSpace χ hχ n).left ⟶ (ClassicalPrestack.ofFunctor F).points :=
  pullback.snd _ _ ≫ nerveMap (elementsPrecomp (chainAlgebra χ hχ) _ ⋙ coordinateElements α)

/-- **Chains with coordinates are pairs** of a chain and a point of the prestack. -/
theorem isPullback_coordinatePoint :
    IsPullback (globalCoordinateSpace χ hχ n).hom (coordinatePoint χ hχ α)
      (globalAutomorphicPoints.toAlgebras χ hχ ≫ animatedAlgebras.reducedPiZero k)
      (ClassicalPrestack.ofFunctor F).pointsProjection := by
  let F' := affineCoordinates k n
  let r := globalAutomorphicPoints.toChains χ hχ
  let J := chainAlgebra χ hχ
  have i₁ : IsIso (nerveElementsPrecomp r J F') := isIso_nerveElementsPrecomp r J F'
  have i₂ : IsIso (nerveMap (coordinateElements α)) := isIso_nerveMap_coordinateElements α
  have h₁ : IsPullback (globalCoordinateSpace χ hχ n).hom
      (pullback.snd _ _ ≫ nerveMap (elementsPrecomp J F')) (r ≫ nerveMap J)
        (nerveMap (CategoryOfElements.π F')) := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (@asIso _ _ _ _ (nerveElementsPrecomp r J F') i₁)
      (nerveElementsPrecomp_fst r J F') (nerveElementsPrecomp_snd r J F')
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap J) pullback.condition).trans
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm))
  have h₂ : r ≫ nerveMap J = globalAutomorphicPoints.toAlgebras χ hχ ≫
      animatedAlgebras.reducedPiZero k :=
    congrArg (· ≫ nerveMap (CategoryTheory.Prod.snd _ (CommAlgCat.{u} k)))
      (pullback.condition.symm : globalAutomorphicPoints.toChains χ hχ ≫
        nerveMap (HeckeChain.toBase χ hχ) = (globalAutomorphicPoints χ hχ).hom ≫ reducedHeckeChains)
  rw [← h₂]
  exact h₁.of_iso (Iso.refl _) (Iso.refl _) (@asIso _ _ _ _ (nerveMap (coordinateElements α)) i₂)
    (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.assoc _ _ _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)

include α in
/-- **Chains with coordinates are pairs** of a chain and a point of the de Rham prestack. -/
theorem exists_isPullback_coordinatePoint :
    ∃ c, IsPullback c (globalCoordinateSpace χ hχ n).hom (ClassicalPrestack.ofFunctor F).deRham.proj
      (globalAutomorphicPoints.toAlgebras χ hχ) := by
  have hZ := isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
    (animatedAlgebras.reducedPiZero k)
  have h := isPullback_coordinatePoint χ hχ α
  refine ⟨hZ.lift (coordinatePoint χ hχ α) ((globalCoordinateSpace χ hχ n).hom ≫
    globalAutomorphicPoints.toAlgebras χ hχ) (h.w.symm.trans (Category.assoc _ _ _).symm), ?_⟩
  exact IsPullback.of_right ((congrArg (IsPullback · _ _ _) (hZ.lift_fst _ _ _)).mpr h.flip)
    (hZ.lift_snd _ _ _) hZ

/-- The dg point of the de Rham prestack of a chain with coordinates. -/
def coordinateDgPoint :
    dgPointsOver ((globalCoordinateSpace χ hχ n).hom ≫ globalAutomorphicPoints.toAlgebras χ hχ) ⟶
      (Prestack.dgPoints (ClassicalPrestack.ofFunctor F).deRham : SSet.{u + 1}) :=
  (isPullback_classicalPoints (ClassicalPrestack.ofFunctor F)).lift
    (pullback.fst _ _ ≫ coordinatePoint χ hχ α) (pullback.snd _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (isPullback_coordinatePoint χ hχ α).w.symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ animatedAlgebras.reducedPiZero k)
        (pullback.condition.trans rfl)).trans (Category.assoc _ _ _)))

/-- **Dg points with coordinates are pairs.** -/
theorem isPullback_coordinateDgPoint :
    IsPullback (dgPointsOverMap (globalCoordinateSpace χ hχ n).hom rfl) (coordinateDgPoint χ hχ α)
      (pullback.snd _ _) (Prestack.dgPoints.algebra (ClassicalPrestack.ofFunctor F).deRham) := by
  have hZ := isPullback_classicalPoints (k := k) (.ofFunctor F)
  have h := (isPullback_dgPointsOverMap (a := globalAutomorphicPoints.toAlgebras χ hχ)
    (globalCoordinateSpace χ hχ n).hom rfl).flip.paste_horiz
      (isPullback_coordinatePoint χ hχ α).flip
  refine (IsPullback.of_right ?_ ((hZ.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
    hZ).flip
  refine (congrArg₂ (fun a b => IsPullback a _ _ b) (hZ.lift_fst _ _ _).symm ?_).mp h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ animatedAlgebras.reducedPiZero k)
    pullback.condition).trans (Category.assoc _ _ _))

end MainEquivalence
