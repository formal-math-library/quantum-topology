import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TransportedUnits
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SeparateClasses

/-!
# Classes of half-twisted sheaves at the trivial chains

A half-twisted sheaf over a tuple of colours has a crystal at the trivial chains of each colour.
Its class at the output of an operation whose chains are those at the output is the product of the
classes at the inputs, restricted along the operation.

## Main definitions and results

* `SatakeTheory.LocalHecke.trivialClass`: the class at the trivial chains.
* `SatakeTheory.LocalHecke.sheafClass_trivialCrystal`: it is the class of the crystal there.
* `SatakeTheory.LocalHecke.trivialClass_eq_prod`: strongly cocartesian arrows.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry.Prestack InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke Simplicial
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap)
open LanglandsStatement.FactorisationOperation (heckeInputs)

namespace SatakeTheory.LocalHecke

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  {Y Z : FactorisationOperad.{u + 1}}

/-- The class of a half-twisted sheaf at the trivial chains over a colour of its tuple. -/
def trivialClass {x : TwistedHo k H X} (hx : (twistedIndex k H X).obj x = Y)
    (r : Fin Y.index.card) : SheafClasses (ofFunctor (colourTuples X (Y.colour r))).deRham :=
  pullbackClass (deRhamMap (trivialFibre hL hH (colourIdentity Y r)))
    (pullbackClass (chainsIso hL (colourIdentity Y r)).hom (crystalClass hL hx r))

/-- **The class of the crystal at the trivial chains** of a half-twisted sheaf. -/
theorem sheafClass_trivialCrystal {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (h : M.1 = x.1) (hM : (twistedIndex k H X).obj (HomotopyCategory.mk M) = Y)
    (r : Fin Y.index.card) :
    sheafClass ((trivialCrystal hL hH Y r).app _ x) = trivialClass hL hH hM r :=
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  (pullbackClass_sheafClass _ _).symm.trans
    (congrArg _ (sheafClass_colourCrystal_eq hL hH h hM r))

variable {f : Y ⟶ Z} {c : Fin Z.index.card}

/-- The chains over an operation with at most one Hecke input are those at its output. -/
theorem isBijectivePart_toOutputIdentity
    (h : (heckeInputs (⟨Y, Z, f, c⟩ : FactorisationOperation.{u + 1})).Subsingleton) :
    IsBijectivePart (toOutputIdentity c f) :=
  isBijectivePart_of_inputs (fun ha hb _ _ => h ha hb) (fun _ _ h => h) Function.bijective_id id
    (inputsBelow_toOutputPart _)

/-- **Strongly cocartesian arrows multiply the classes at the trivial chains**, when the chains over
the operation are those at the output. -/
theorem trivialClass_eq_prod (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
    (hc : ∀ c', c = c') {n : ℕ} {input : Fin n → Fin Y.index.card} (hi : StrictMono input)
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c ↔
      a ∈ Set.range input) (ho : IsBijectivePart (toOutputIdentity c f))
    {x y : TwistedHo k H X} {θ : x ⟶ y} (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hx : (twistedIndex k H X).obj x = Y) (hy : (twistedIndex k H X).obj y = Z) :
    trivialClass hL hH hy c = ∏ i, pullbackClass (deRhamMap (ofFunctorMap (restrictTuples X
      (toInputIdentity ((h (input i)).2 ⟨i, rfl⟩))))) (trivialClass hL hH hx (input i)) := by
  let ρ : FactorisationOperation.{u + 1} := ⟨Y, Z, f, c⟩
  have key {σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) (s) :
      pullbackClass (deRhamMap (trivialFibre hL hH ρ)) (pullbackClass (chainsIso hL ρ).hom
        (pullbackClass (pointTransport hL o) s)) =
          pullbackClass (deRhamMap (ofFunctorMap (restrictTuples X o)))
            (pullbackClass (deRhamMap (trivialFibre hL hH σ))
              (pullbackClass (chainsIso hL σ).hom s)) := by
    rw [pullbackClass_pullbackClass _ (pointTransport hL o), chainsIso_pointTransport,
      ← pullbackClass_pullbackClass]
    exact pullbackClass_trivialFibre o _
  have e := congrArg (fun s => pullbackClass (deRhamMap (trivialFibre hL hH ρ))
    (pullbackClass (chainsIso hL ρ).hom s))
      (pullbackClass_crystalClass hL hH hA hc hi h ho hθ hx hy)
  refine (pullbackClass_based_id _).symm.trans ((key (toOutputIdentity c f) _).symm.trans
    (e.trans ((congrArg _ (map_prod _ _ _)).trans ((map_prod _ _ _).trans ?_))))
  exact Finset.prod_congr rfl fun i _ => key _ _

end SatakeTheory.LocalHecke

end
