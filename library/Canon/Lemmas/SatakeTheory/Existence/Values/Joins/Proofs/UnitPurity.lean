import Canon.Lemmas.SatakeTheory.Existence.Duals.TransportedValues
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitTransport
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.TwistedPerversity
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureUnits

/-!
# Joins of units are pure on the Grassmannians

Let the crystal of the value at the unit of a functor of one label be the unit on chains, and let
the value be half-twisted.  Then the restrictions of joins of units to the Beilinson–Drinfeld
Grassmannians are pure along the diagonals.

## Main results

* `SatakeTheory.OneLabelFunctor.isDiagonallyPure_of_isValueJoin_unit`
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperad (single)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}
  {U : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) (steps 1))}
  (i : F.toFunctor.obj (𝟙_ C) ≅ ((hasColourStrata_sheafTransport
    (localLabelledSpace hL hH) hq).realisation.incl (steps 1)).obj U)
  (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom)
  (hU : IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ U.as.as))
  (hF : halfTwisted k H X (F.toFunctor.obj (𝟙_ C)))

include hi hU hF

/-- **Joins of units are pure along the diagonals** of the Grassmannians. -/
theorem isDiagonallyPure_of_isValueJoin_unit {n m : ℕ} {f : steps m ⟶ single (heckeColour.{u} n)}
    {M : (localHeckeSheaves k H X) _⦋0⦌} (hJ : F.IsValueJoin (fun _ => 𝟙_ C) f
      (HomotopyCategory.mk M)) (hM : M.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n))) :
    IsDiagonallyPure k H X n (hoObj (grassmannianRestriction M hM)) := by
  intro a b hab
  let R := (hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq).realisation
  let x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (single (heckeColour.{u} n))) :
      SSet.{u + 1}) _⦋0⦌ := ⟨M, (vertex_mem_fibre_iff _ _ _).2 hM⟩
  have hJ' : F.IsValueJoin (fun _ => 𝟙_ C) f ((R.incl _).obj (hoObj x)) := hJ
  obtain ⟨A, ⟨j⟩, hA⟩ := hJ'.exists_transport
  have hFU : halfTwisted k H X ((R.incl (steps 1)).obj U) := (isTupleClass_halfTwisted hH).image
    (.of_isIso (indexFunctor _) (𝟙 (steps 1)) i.hom) hF
  have hT : halfTwisted k H X ((R.incl (steps m)).obj A) :=
    (isTupleClass_halfTwisted hH).tuple (R.obj_incl A) (fun b => R.isStronglyCocartesian _ A)
      fun b => by
        obtain ⟨e⟩ := hA b i hi
        exact (isStrataClass_halfTwisted hH hq).of_iso e.symm hFU
  have hA' (r) : IsChainUnit hL hH ((colourCrystal hL hH (steps m) r).app _ A.as.as) := by
    obtain ⟨e⟩ := hA r i hi
    exact .of_positionMap hq (hU.of_iso ((colourCrystalHo hL hH (steps 1)
      (0 : Fin 1)).mapIso e.symm))
  have hx : IsChainUnit hL hH ((colourCrystal hL hH (single (heckeColour.{u} n))
      (0 : Fin 1)).app _ x) :=
    (IsChainUnit.sheafTransport hq f (0 : Fin 1) hT hA').of_iso
      ((colourCrystalHo hL hH (single (heckeColour.{u} n)) (0 : Fin 1)).mapIso j)
  have hx' : IsHalfTwisted x.1 := (isStrataClass_halfTwisted hH hq).of_iso j
    ((isStrataClass_halfTwisted hH hq).transport f A hT)
  exact isPure_unit hH hab
    (mem_zeroCrystals_grassmannianRestriction hL hH (x := x) hM
      ((OneLabel.mem_zeroCrystals_iff (M := hoObj _)).2 hx.zeroOver))
    (nonempty_unitSection_grassmannianRestriction_iso hL hH (x := x) hM
      (sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
        (hx.pullbackClass_eq.trans (sheafClass_structureSheaf _).symm))))
    (negatedCrystals_grassmannianRestriction hL hH (x := x) hM hx')

end SatakeTheory.OneLabelFunctor

end
