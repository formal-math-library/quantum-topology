import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementFibre
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.OperationCrystals

/-!
# Crystals on chains with elements

Let a functor of sets be given on the chains of modifications with roots.  Sheaves on the points of
the local Hecke spaces with an element, over a tuple of colours, are families of crystals on the
chains with an element over its colours.  Transport along an operator is a tensor product of
pullbacks followed by the left adjoint of a pullback.

## Main definitions and results

* `SatakeTheory.elementIso`: the points with an element are the chains with an element.
* `SatakeTheory.elementCrystal`: the crystal at a colour.
* `SatakeTheory.exists_elementTransport`: the formula for transport.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1))

include hL in
/-- Points with an element move along maps of operations and algebras. -/
theorem leftFibrations_elementPoints :
    leftFibrations (lift (elementOperation F) (elementAlgebras F)) := by
  rw [← comp_lift]
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_elementsOver _ _)
    (leftFibrations_localPoints hL)

/-- **The points with an element** over an operation are the chains with an element. -/
@[reducible] def elementIso (ρ : FactorisationOperation.{u + 1}) :
    (elementFibre hL F ρ).deRham ≅ operationPrestack (elementOperation F) (elementAlgebras F)
      (leftFibrations_elementPoints hL F) ρ :=
  operationFibreIso (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F))
    (isPullback_elementChains F) _ ρ

variable [CharZero k]

/-- Pullback of crystals along transport of chains with an element, on homotopy categories. -/
@[reducible] def elementPullbackHo {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
    StableHomotopy (Prestack.isStableCategory_qcoh (elementFibre hL F σ).deRham) ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (elementFibre hL F ρ).deRham) :=
  StableHomotopy.map _ _ (dmodPullback (elementTransport hL F o))

variable [InnerFibration (sheafFamily.proj (elementOperation F) (elementAlgebras F))]

/-- **The crystal at a colour** of a family of sheaves on points with an element. -/
@[reducible] def elementCrystal (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    (fibre (sheafFamily.proj (elementOperation F) (elementAlgebras F)) (nerveEquiv.symm Y) :
      SSet.{u + 1}) ⟶ Prestack.QCoh (elementFibre hL F (colourIdentity Y r)).deRham :=
  OperationFibre.colourCrystal
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F))
    (isPullback_elementChains F) (leftFibrations_elementPoints hL F) Y r

/-- The crystal at a colour, on homotopy categories. -/
@[reducible] def elementCrystalHo (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    StableHomotopy (isStableCategory_fibreQCat (elementOperation F) (elementAlgebras F) Y) ⥤
    StableHomotopy
      (Prestack.isStableCategory_qcoh (elementFibre hL F (colourIdentity Y r)).deRham) :=
  StableHomotopy.map _ _ (elementCrystal hL F Y r)

variable {F} in
/-- **Transport of crystals on chains with an element** along an operator: the crystal at an output
is the tensor product of the pullbacks of the crystals at the inputs to the chains over the
operation, followed by the left adjoint of pullback from the chains over the output. -/
theorem exists_elementTransport
    (hq : IsCoCartesianFibration (sheafFamily.proj (elementOperation F) (elementAlgebras F)))
    {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z)
    (hA : ∀ r, Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (elementTransport hL F (toOutputIdentity r f)))) (r : Fin Z.index.card) :
    ∃ (n : ℕ) (i : Fin n → Fin Y.index.card)
      (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some r ↔
        a ∈ Set.range i) (x : _) (pr : _) (b : _) (t : _), StrictMono i ∧
      IsPointwiseTensorOf (Prestack.qcohProj (elementFibre hL F ⟨Y, Z, f, r⟩).deRham)
        (fun j => elementCrystal hL F Y (i j) ≫
          dmodPullback (elementTransport hL F (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩))))
            x pr b t ∧
      ∃ (L : _ ⥤ _) (_ : L ⊣ elementPullbackHo hL F (toOutputIdentity r f)),
        Nonempty (sheafTransport hq f ⋙ elementCrystalHo hL F Z r ≅
          StableHomotopy.map _ (Prestack.isStableCategory_qcoh _) b ⋙ L) :=
  OperationFibre.exists_crystalTransport
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F))
    (isPullback_elementChains F) (leftFibrations_elementPoints hL F) hq f hA r

end SatakeTheory

end
