import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairDiscs
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TransportedUnits

/-!
# The unit among the crystals of a tuple

The sheaf of a tuple of colours has a crystal at each of them.  It is the unit when the crystal of
the sheaf of this colour alone is.

## Main results

* `SatakeTheory.IsChainUnit.of_isStronglyCocartesian`: the crystal at a colour of a tuple is the unit
  when that of the colour is.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands SSet LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.HeckeActionOperad Simplicial
open SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap dmodPullback)
open DerivedGeometry.Prestack (pullbackClass sheafClass QCoh pullbackClass_sheafClass
  sheafClass_eq_iff)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H} [InnerFibration (automorphicFamily.proj k H X)]
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {r : Fin Y.index.card} {c : Fin Z.index.card}

/-- The crystal at a colour is the unit when that at the output of an operation with this input is,
if the labels are kept. -/
private theorem isChainUnit_of_output (hc : ∀ c', c = c')
    (hf : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some c ↔ i = r)
    (ho : IsBijectivePart (toInputIdentity ((hf r).2 rfl)))
    (ho' : Function.Injective (pullbackClass (deRhamMap (ofFunctorMap (restrictTuples X
      (toInputIdentity ((hf r).2 rfl))))))) {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ) (hx : (twistedIndex k H X).obj x = Y)
    (hy : (twistedIndex k H X).obj y = Z)
    {D : (QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hD : sheafClass D = pullbackClass (chainsIso hL (colourIdentity Y r)).hom
      (crystalClass hL hx r))
    {E : (QCoh (localFibre hL (colourIdentity Z c)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hE : sheafClass E = pullbackClass (chainsIso hL (colourIdentity Z c)).hom
      (crystalClass hL hy c)) (h : IsChainUnit hL hH E) : IsChainUnit hL hH D := by
  have e : sheafClass ((dmodPullback (localTransport hL (toOutputIdentity c f))).app _ E) =
      sheafClass ((dmodPullback (localTransport hL (toInputIdentity ((hf r).2 rfl)))).app _ D) :=
    (pullbackClass_sheafClass _ _).symm.trans ((congrArg _ hE).trans
      ((pullbackClass_outputIdentity hL hH hc hf hθ hx hy).trans
        ((congrArg _ hD.symm).trans (pullbackClass_sheafClass _ _))))
  obtain ⟨i⟩ := sheafClass_eq_iff.1 e
  exact .of_transport ho ho' ((h.transport (toOutputIdentity c f) fun w hw =>
    mem_agreeing_of_output hL (fun a => (hf a).1) hw).of_iso i)

/-- **The crystal at a colour of a tuple is the unit** when that of the sheaf at this colour is. -/
theorem _root_.SatakeTheory.IsChainUnit.of_isStronglyCocartesian
    (hZ : FactorisationOperad.single (Y.colour r) = Z) (hf : positionMap Y r ≫ eqToHom hZ = f)
    {x y : TwistedHo k H X} {θ : x ⟶ y} (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hx : (twistedIndex k H X).obj x = Y) (hy : (twistedIndex k H X).obj y = Z)
    {D : (QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hD : sheafClass D = pullbackClass (chainsIso hL (colourIdentity Y r)).hom
      (crystalClass hL hx r))
    {E : (QCoh (localFibre hL (colourIdentity Z c)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hE : sheafClass E = pullbackClass (chainsIso hL (colourIdentity Z c)).hom
      (crystalClass hL hy c)) (h : IsChainUnit hL hH E) : IsChainUnit hL hH D := by
  subst hZ
  obtain rfl : positionMap Y r = f := (Category.comp_id _).symm.trans hf
  have hc (c') : c = c' := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl := hc (0 : Fin 1)
  have key (c : Prestack.SheafClasses
      (ClassicalPrestack.ofFunctor (colourTuples X (Y.colour r))).deRham) :
      pullbackClass (deRhamMap (ofFunctorMap (restrictTuples X (toInputIdentity
        ((positionMap_eq_some_iff Y r r).2 rfl))))) c = c := pullbackClass_based_id c
  exact isChainUnit_of_output hc (positionMap_eq_some_iff Y r)
    (isBijectivePart_toInputIdentity Y r _) (fun a b e => (key a).symm.trans (e.trans (key b)))
      hθ hx hy hD hE h

end SatakeTheory.MainEquivalence

end
