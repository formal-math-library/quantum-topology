import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.FramedChains
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianClasses

/-!
# Chains with a frame and the Grassmannian

Chains over the identity of a colour of Hecke kind with a frame are points of the Beilinson–Drinfeld
Grassmannian.  So chains with a frame over a map of such colours give points of two Grassmannians.
Along a universal arrow of half-twisted sheaves over the map the restrictions to both pull back to
crystals of one class.

## Main definitions and results

* `SatakeTheory.LocalHecke.toGrassmannian`: chains over an identity with a frame.
* `SatakeTheory.LocalHecke.framedGrassmannian`: chains with a frame along a map of operations.
* `SatakeTheory.LocalHecke.pullbackClass_framedGrassmannian_eq`: universal arrows.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj)

noncomputable section

namespace SatakeTheory

/-- The frame of a part goes to the frame of the whole. -/
theorem StartFrame.hom_comp_of_push_eq {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (s : StartFrame A) {f : ChainPoint.Hom A B}
    {hf : KeepsStart f.operation} {t : StartFrame B} (h : s.push f hf = t) :
    t.hom ≫ (ChainPoint.pushTorsor f (hf.start_le_lift s.isConnected.isHecke)).hom =
      functionsTestHom X (ChainPoint.pushDiscHom f (Set.subset_univ _)) ≫ s.hom := by
  subst h
  exact s.push_hom f hf

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) (n : ℕ)

/-- The point of the Grassmannian of a chain over the identity of a colour with a frame. -/
def framedPoint (b : (framedChains hL (FactorisationOperation.identity (heckeColour.{u} n))).obj) :
    RootedGrassmannianPoint k H X n :=
  ⟨b.1.1, b.1.2, b.2.hom, b.2.hom_proj⟩

/-- A map of chains with frames as a map of points of the Grassmannian. -/
def framedPointMap
    {b c : (framedChains hL (FactorisationOperation.identity (heckeColour.{u} n))).obj}
    (φ : b ⟶ c) : RootedGrassmannianPoint.Hom (framedPoint hL n b) (framedPoint hL n c) :=
  ⟨φ.1.1, fiber_map_fst (RootedChainPoint.toBase k H X) φ.1,
    b.2.hom_comp_of_push_eq (hf := keepsStart_of_fiber hL φ.1 b.2.isConnected.isHecke) φ.2⟩

/-- **Chains over the identity of a colour with a frame** are points of the Grassmannian. -/
def toGrassmannian : (framedChains hL (FactorisationOperation.identity
      (heckeColour.{u} n))).toBasedCategory ⥤ᵇ (grassmannianGerbe k H X n).toBasedCategory where
  obj b := ⟨framedPoint hL n b, Grassmannian.hasBaseChanges_point hH _⟩
  map φ := ObjectProperty.homMk (framedPointMap hL n φ)
  map_id _ := ObjectProperty.hom_ext _ (RootedGrassmannianPoint.Hom.ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (RootedGrassmannianPoint.Hom.ext rfl)
  w := CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- Forgetting the frame. -/
theorem toGrassmannian_comp_grassmannianChains :
    (toGrassmannian hL hH n).comp (grassmannianChains hL n) = elementsProj _ _ := rfl

variable {n} {ρ : FactorisationOperation.{u + 1}}
  {o : ρ ⟶ FactorisationOperation.identity (heckeColour.{u} n)} (ho : KeepsStart o)

/-- **Chains with a frame as points of the Grassmannian**, along a map of operations that keeps the
first bundle. -/
def framedGrassmannian : (framedChains hL ρ).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H X n).toBasedCategory :=
  (framedTransport hL ho).comp (toGrassmannian hL hH n)

section Classes

open Prestack (sheafClass pullbackClass pullbackClass_pullbackClass)
open SSet.Truncated (HomotopyCategory)

variable [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))

/-- The class of the restriction to the Grassmannian, on chains with a frame. -/
theorem pullbackClass_framedGrassmannian (M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    (hx : (twistedIndex k H X).obj (HomotopyCategory.mk M) =
      FactorisationOperad.single (heckeColour.{u} n)) :
    pullbackClass (ClassicalPrestack.deRhamMap (framedGrassmannian hL hH ho))
        (sheafClass (grassmannianRestriction M.1 hM)) =
      pullbackClass (ClassicalPrestack.deRhamMap (elementsProj _ _) ≫ (chainsIso hL ρ).hom)
        (pullbackClass (pointTransport hL o) (crystalClass hL hx (alone (heckeColour.{u} n)))) := by
  refine (congrArg _ (LocalHecke.sheafClass_grassmannianRestriction hL M hM hx)).trans
    ((pullbackClass_pullbackClass _ _ _).trans
      (Eq.trans ?_ (pullbackClass_pullbackClass _ _ _).symm))
  refine congrArg (fun g => pullbackClass g _) ?_
  have e : ClassicalPrestack.deRhamMap (framedGrassmannian hL hH ho) ≫
      ClassicalPrestack.deRhamMap (grassmannianChains hL n) = ClassicalPrestack.deRhamMap
        (elementsProj _ _) ≫ ClassicalPrestack.deRhamMap (localTransport hL o) := rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (chainsIso hL _).hom) e).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (ClassicalPrestack.deRhamMap (elementsProj _ _) ≫ ·)
    (Iso.hom_inv_id_assoc _ _).symm

include hA in
/-- **Along a universal arrow over a map of colours** the restrictions to the Grassmannians have one
class on the chains with a frame over the map. -/
theorem pullbackClass_framedGrassmannian_eq {m : ℕ}
    {f : FactorisationOperad.single (heckeColour.{u} n) ⟶
      FactorisationOperad.single (heckeColour m)}
    (hf : InfinityCat.positionMap FactorisationOperad.toFinPtd f (alone (heckeColour.{u} n)) =
      some (alone (heckeColour.{u} m)))
    (h : KeepsStart (toInputPosition hf))
    (h' : KeepsStart (toOutputPosition f (alone (heckeColour.{u} m))))
    {M N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {θ : HomotopyCategory.mk M ⟶ HomotopyCategory.mk N}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} m))) :
    pullbackClass (ClassicalPrestack.deRhamMap (framedGrassmannian hL hH h))
        (sheafClass (grassmannianRestriction M.1 hM)) =
      pullbackClass (ClassicalPrestack.deRhamMap (framedGrassmannian hL hH h'))
        (sheafClass (grassmannianRestriction N.1 hN)) := by
  have hx := IsHomLift.domain_eq (twistedIndex k H X) f θ
  have hy := IsHomLift.codomain_eq (twistedIndex k H X) f θ
  exact (pullbackClass_framedGrassmannian hL hH h M hM hx).trans ((congrArg _
    (pullbackClass_crystalClass_alone hL hH hA hf hθ hx hy).symm).trans
      (pullbackClass_framedGrassmannian hL hH h' N hN hy).symm)

end Classes

end LocalHecke

end SatakeTheory
