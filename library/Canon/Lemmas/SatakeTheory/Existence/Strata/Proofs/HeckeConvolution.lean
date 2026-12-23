import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport

/-!
# Convolution of crystals on the local Hecke spaces

For a connected reductive group on a smooth projective curve the crystals on the local Hecke spaces
are a coCartesian fibration over the operators, and transport along an operation is convolution: the
crystals at the inputs are pulled back to the chains of modifications over the operation, their
tensor product is taken, and the left adjoint of pullback takes it to the chains over the output.

## Main results

* `SatakeTheory.LocalHecke.exists_convolution`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)

namespace SatakeTheory.LocalHecke

/-- **Transport in the family of crystals on the local Hecke spaces is convolution.**  For a
connected reductive group on a smooth projective curve the crystals `localHeckeSheaves k H X` are a
coCartesian fibration over the operators.  Transport along an operation `f` takes them, at every
output `c`, to the tensor product of the pullbacks of the crystals at the inputs to the chains over
the operation, followed by the left adjoint of pullback from the chains over the output. -/
theorem exists_convolution {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hH : HopfAlgebra.IsReductive k H) :
    ∃ (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
      (hq : @IsCoCartesianFibration (localHeckeSheaves k H X) _
        (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X)))
      (_ : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))),
      ∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) (c : Fin Z.index.card),
        ∃ (n : ℕ) (i : Fin n → Fin Y.index.card)
          (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c ↔
            a ∈ Set.range i) (x : _) (pr : _) (b : _) (t : _), StrictMono i ∧
          IsPointwiseTensorOf (Prestack.qcohProj (localFibre hL ⟨Y, Z, f, c⟩).deRham)
            (fun j => colourCrystal hL hH Y (i j) ≫
              dmodPullback (localTransport hL (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))) x pr b t ∧
          ∃ (L : _ ⥤ _) (_ : L ⊣ transportPullbackHo hL (toOutputIdentity c f)),
            Nonempty (sheafTransport hq f ⋙ colourCrystalHo hL hH Z c ≅
              StableHomotopy.map _ (Prestack.isStableCategory_qcoh _) b ⋙ L) :=
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  ⟨(leftFibrations_chains hH).1, hq, hq.1, fun f c => exists_crystalTransport _ hH hq f c⟩

end SatakeTheory.LocalHecke
