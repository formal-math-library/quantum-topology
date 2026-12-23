import Canon.Lemmas.SatakeTheory.Existence.Duals.TransportedValues
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitMaps

/-!
# Joins of units for a functor of one label

Let the crystal of the value at the unit of a functor of one label with values in sheaves on the
local Hecke spaces be the unit on chains.  Then joins of units over one colour have no maps to the
inverse shift of a sheaf with a bound at the trivial chains, and none to such a sheaf that is
supported where two labels agree.

## Main results

* `SatakeTheory.OneLabelFunctor.hom_shift_eq_zero_of_isValueJoin`: shifts.
* `SatakeTheory.OneLabelFunctor.hom_eq_zero_of_isValueJoin`: sheaves on a diagonal.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra SSet DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  InfinityCat
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory.OneLabelFunctor

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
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
  {m : ℕ} {W : FactorisationOperad.{u + 1}} {f : steps m ⟶ W}
  {J : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) W)}
  (hJ : F.IsValueJoin (fun _ => 𝟙_ C) f (((hasColourStrata_sheafTransport
    (localLabelledSpace hL hH) hq).realisation.incl W).obj J))

include hi hU hJ

/-- **Joins of units are transports of units.** -/
theorem exists_isChainUnit : ∃ A : StableHomotopy (isStableCategory_fibreQCat
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) (steps m)),
    Nonempty ((sheafTransport hq f).obj A ≅ J) ∧
      ∀ r, IsChainUnit hL hH ((colourCrystal hL hH (steps m) r).app _ A.as.as) := by
  obtain ⟨A, hA, h⟩ := hJ.exists_transport
  refine ⟨A, hA, fun r => .of_positionMap hq ?_⟩
  obtain ⟨e⟩ := h r i hi
  exact hU.of_iso ((colourCrystalHo hL hH (steps 1) (0 : Fin 1)).mapIso e.symm)

variable {s : Fin W.index.card} (hs : ∀ s', s' = s)
  {N : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) W)} (hN : trivialCoaisle hL hH W N)

include hs hN

/-- **Maps from joins of units to inverse shifts** of sheaves with a bound at the trivial chains are
zero. -/
theorem hom_shift_eq_zero_of_isValueJoin (φ : J ⟶ N⟦(-1 : ℤ)⟧) : φ = 0 := by
  obtain ⟨A, ⟨j⟩, hA⟩ := exists_isChainUnit i hi hU hJ
  have := subsingleton_hom_shift_of_isChainUnit hq hs hA hN (f := f)
  exact (cancel_epi j.hom).1 (Subsingleton.elim _ _)

/-- **Maps from joins of units to sheaves on a diagonal** with a bound at the trivial chains are
zero. -/
theorem hom_eq_zero_of_isValueJoin {a b : (W.colour s).Label} (hab : a ≠ b)
    (hN' : IsSupportedOnDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z)) a b N)
    (φ : J ⟶ N) : φ = 0 := by
  obtain ⟨A, ⟨j⟩, hA⟩ := exists_isChainUnit i hi hU hJ
  have := subsingleton_hom_of_isSupportedOnDiagonal hq hs hA hN hab hN' (f := f)
  exact (cancel_epi j.hom).1 (Subsingleton.elim _ _)

end SatakeTheory.OneLabelFunctor

end
