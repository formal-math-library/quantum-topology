import Canon.Lemmas.MainEquivalence.Isogeny.CoordinateModules
import Canon.Lemmas.MainEquivalence.Kunneth.GlobalCoordinateMaps

/-!
# Chains with a datum over the module without labels

A functor takes the chains of Hecke actions of one group with a datum, such as a point of affine
space over the algebra, to the chains of another group, over the operations and the algebras.  Then
it takes those over the module without labels to such chains.

## Main definitions

* `MainEquivalence.levelElements E`: the chains with a datum of the points over the identity of the
  module without labels.
* `MainEquivalence.bunElementFunctor hb`: the functor over the module without labels.

## Main results

* `MainEquivalence.dgPointsOverMap_levelElements`: the chains that it gives there.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat
  LanglandsStatement SatakeTheory ClassicalLanglands

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂}

section Level

variable (E : HeckeChain χ₁ hχ₁ ⥤ Type (u + 1))

/-- The chains over the module without labels alone, with a datum. -/
abbrev IsBunElement : ObjectProperty E.Elements :=
  (HeckeChain.IsBunLevel χ₁ hχ₁).inverseImage (CategoryOfElements.π E)

/-- The points over the identity of the module without labels, with a datum. -/
abbrev bunIdentityElements : SSet.{u + 1} :=
  datumIdentityPoints χ₁ hχ₁ (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) E).hom

/-- Forgetting the datum keeps the chains. -/
theorem datumIdentityMap_toChains : datumIdentityMap χ₁ hχ₁
    (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) E).hom ≫ pullback.snd _ _ ≫
      pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ₁ hχ₁ = (pullback.snd _ _ ≫
        pullback.fst _ _ ≫ pullback.snd _ _) ≫ nerveMap (CategoryOfElements.π E) := by
  have h₁ : datumIdentityMap χ₁ hχ₁ (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁)
      E).hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ dgPointsOverMap _ rfl :=
    pullback.lift_snd _ _ _
  have h₂ : dgPointsOverMap (a := globalAutomorphicPoints.toAlgebras χ₁ hχ₁)
      (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) E).hom rfl ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) E).hom :=
    pullback.lift_fst _ _ _
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc (dgPointsOverMap _ _), h₂,
    Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ pullback.fst _ _ ≫ ·) pullback.condition

/-- The chains with a datum are over the module without labels alone. -/
theorem bunIdentityElements.isBunElement {d : SimplexCategoryᵒᵖ}
    (x : (bunIdentityElements E).obj d) (i : Fin (d.unop.len + 1)) : IsBunElement E
      (((pullback.snd _ _ ≫ pullback.fst _ _ ≫ pullback.snd _ _ :
        bunIdentityElements E ⟶ nerve E.Elements).app d x).obj i) :=
  (congrArg (fun c : ComposableArrows (HeckeChain χ₁ hχ₁) _ =>
    HeckeChain.IsBunLevel χ₁ hχ₁ (c.obj i)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (datumIdentityMap_toChains E) d) x)).mp
        (bunIdentityPoints.isBunLevel χ₁ hχ₁ ((datumIdentityMap χ₁ hχ₁ _).app d x) i)

/-- **The chains with a datum** of the points over the identity of the module without labels. -/
def levelElements : bunIdentityElements E ⟶ nerve (IsBunElement E).FullSubcategory where
  app d := ↾fun x => (IsBunElement E).lift ((pullback.snd _ _ ≫ pullback.fst _ _ ≫
    pullback.snd _ _ : bunIdentityElements E ⟶ nerve E.Elements).app d x)
      (bunIdentityElements.isBunElement E x)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have key : ∀ {n : ℕ} {c c' : ComposableArrows E.Elements n} (_ : c = c')
        (h : ∀ i, IsBunElement E (c.obj i)) (h' : ∀ i, IsBunElement E (c'.obj i)),
        (IsBunElement E).lift c h = (IsBunElement E).lift c' h' := by
      rintro n c _ rfl h h'
      rfl
    exact (key (ConcreteCategory.congr_hom ((pullback.snd _ _ ≫ pullback.fst _ _ ≫
      pullback.snd _ _ : bunIdentityElements E ⟶ nerve E.Elements).naturality θ) x)
      (bunIdentityElements.isBunElement E _)
      (fun i => bunIdentityElements.isBunElement E x (θ.unop.toOrderHom i))).trans rfl

end Level

variable {E : HeckeChain χ₁ hχ₁ ⥤ Type (u + 1)} {b : E.Elements ⥤ HeckeChain χ₂ hχ₂}
  (hb : b ⋙ HeckeChain.toBase χ₂ hχ₂ = CategoryOfElements.π E ⋙ HeckeChain.toBase χ₁ hχ₁)

/-- **The functor of chains over the module without labels alone.** -/
def bunElementFunctor : (IsBunElement E).FullSubcategory ⥤
    (HeckeChain.IsBunLevel χ₂ hχ₂).FullSubcategory :=
  (HeckeChain.IsBunLevel χ₂ hχ₂).lift ((IsBunElement E).ι ⋙ b) fun c =>
    have e := Functor.congr_obj hb c.obj
    ⟨(congrArg (fun t => t.1.src) e).trans c.property.1,
      (congrArg (fun t => t.1.tgt) e).trans c.property.2⟩

/-- **The chains of the images** of points over the identity of the module without labels. -/
theorem dgPointsOverMap_levelElements : (pullback.snd _ _ : bunIdentityElements E ⟶ _) ≫
    dgPointsOverMap (globalCoordinateMap hb) (globalCoordinateMap_toAlgebras hb) ≫
      pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ₂ hχ₂ =
        levelElements E ≫ nerveMap (bunElementFunctor hb ⋙ (HeckeChain.IsBunLevel χ₂ hχ₂).ι) := by
  have h : dgPointsOverMap (globalCoordinateMap hb) (globalCoordinateMap_toAlgebras hb) ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ globalCoordinateMap hb := pullback.lift_fst _ _ _
  rw [← Category.assoc (dgPointsOverMap _ _), h, Category.assoc, globalCoordinateMap_toChains]
  rfl

end MainEquivalence
