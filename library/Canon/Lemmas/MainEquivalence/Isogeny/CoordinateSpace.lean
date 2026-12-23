import Canon.Lemmas.SatakeTheory.Existence.Framed.FramedSpace

/-!
# Chains of modifications with a point of affine space

The local Hecke spaces times an affine space, in the de Rham form: a point is a chain of
modifications with a point of affine space over its algebra.  This is a datum on the chains.

## Main definitions

* `MainEquivalence.coordinateSpace k H X n`: the local Hecke spaces times affine space.
* `MainEquivalence.zeroCoordinates`: the chains with the point zero.

## Main results

* `MainEquivalence.isChainDatum_coordinateSpace`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory

noncomputable section

namespace MainEquivalence

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (n : ℕ)

/-- The points of affine space over the algebra of a chain. -/
def chainCoordinates : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1) where
  obj A := ULift.{u + 1} (Fin n → A.chain.algebra)
  map f := ↾fun z => ULift.up fun i => f.chain.map.hom (z.down i)

/-- **The local Hecke spaces times affine space.** -/
abbrev coordinateSpace : Over (automorphicPoints k H X).left :=
  nerveElements (automorphicPoints.toChains k H X) (chainCoordinates k H X n)

/-- A chain with the point zero. -/
def zeroElement : RootedChainPoint.{u, u + 1} k H X ⥤ (chainCoordinates k H X n).Elements where
  obj A := ⟨A, ULift.up 0⟩
  map f := ⟨f, ULift.ext _ _ (funext fun _ => map_zero _)⟩

/-- **The chains with the point zero.** -/
def zeroCoordinates : (automorphicPoints k H X).left ⟶ (coordinateSpace k H X n).left :=
  pullback.lift (𝟙 _) (automorphicPoints.toChains k H X ≫ nerveMap (zeroElement k H X n))
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem zeroCoordinates_hom : zeroCoordinates k H X n ≫ (coordinateSpace k H X n).hom = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- **A point of affine space is a datum on the chains.** -/
theorem isChainDatum_coordinateSpace : IsChainDatum (coordinateSpace k H X n).hom := by
  refine ⟨leftFibrations_elementsOver _ _, fun K t b _ hb =>
    isConstantAlong_nerveElements fun y => ?_⟩
  let z := (homotopyEdge t y).edge
  let c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 :=
    (automorphicPoints.toChains k H X).app _ z
  let P : ComposableArrows (OperationWithAlgebra k) 1 → Prop := fun d => IsIso d.hom.2
  have h₂ : ((automorphicPoints k H X).hom.app _ z).2 = (animatedAlgebras k).σ 0 (b.app _ y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋1⦌)) _).trans
      (NatTrans.naturality_apply b (SimplexCategory.σ 0).op y)
  have hP : P ((reducedChains (k := k)).app _ ((automorphicPoints k H X).hom.app _ z)) := by
    have e := NatTrans.naturality_apply (animatedAlgebras.reducedPiZero k) (SimplexCategory.σ 0).op
      (b.app _ y)
    exact (congrArg (fun d : ComposableArrows (CommAlgCat.{u} k) 1 => IsIso d.hom)
      ((congrArg ((animatedAlgebras.reducedPiZero k).app _) h₂).trans e)).mpr (isIso_hom_σ _)
  have hc : IsIso c.hom.chain.map :=
    (congrArg P (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := reducedChains (k := k))
        (g := nerveMap (RootedChainPoint.toBase k H X))) _) z)).mp hP
  have hbij : Function.Bijective c.hom.chain.map.hom :=
    ConcreteCategory.bijective_of_isIso c.hom.chain.map
  refine ⟨fun v v' h => ULift.ext _ _ (funext fun i => hbij.1
    (congrFun (congrArg ULift.down h) i)), fun v => ?_⟩
  choose w hw using fun i => hbij.2 (v.down i)
  exact ⟨⟨w⟩, ULift.ext _ _ (funext hw)⟩

end MainEquivalence
