import Canon.Lemmas.LanglandsTheory.RanTuples.FiniteSubsets
import Canon.Lemmas.LanglandsTheory.SegalLocal.InputRuns
import Canon.Lemmas.MainEquivalence.Commutators.LabelledJoins
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RootPairs
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RunRoots
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.ChainSlices
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CrystalClasses

/-!
# The crystals of two colours that are joined

Two half-twisted sheaves for one label each are joined at different labels, in one of two orders.
This file has the letters for their crystals on the chains over the join, and for the relative
determinant of one of the two steps.

## Main definitions

* `SatakeTheory.MainEquivalence.labelledJoin`: the operation.
* `SatakeTheory.MainEquivalence.rootedRunLine`: relative determinants on chains with roots.
* `SatakeTheory.MainEquivalence.colourCrystals`: the crystals of half-twisted sheaves, with
  `SatakeTheory.MainEquivalence.joinMember` and `SatakeTheory.MainEquivalence.joinValue` on the chains
  over a join.
* `SatakeTheory.MainEquivalence.CarriesJoin`: chains at which the join is the product.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  InfinityCat LanglandsSpectral SatakeTheory.LocalHecke Simplicial FactorisationOperad
  LanglandsTheory.Hecke
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (wholeObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

/-- The labels of the two colours are different. -/
theorem areJointlySurjective_pair :
    AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1 :=
  fun j => match j with
    | 0 => .inl ⟨0, rfl⟩
    | 1 => .inr ⟨0, rfl⟩

/-- Two colours with one label each, joined in a given order at different labels. -/
abbrev labelledJoin (o : Equiv.Perm (Fin 2)) : FactorisationOperation.{w} :=
  ⟨pairColours 0 0, single (.whole 1 true), joinPair areJointlySurjective_pair o, (0 : Fin 1)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

/-- The relative determinants of a run, on the chains with roots over an operation. -/
def rootedRunLine {ρ : FactorisationOperation.{u + 1}} (D : RootSet ρ) :
    StackLine (localFibre hL ρ) :=
  (runLine (invertible_runDet_chainPoint hH) (LanglandsTheory.exists_runPushMap hH)
    chainBase_exists_lift chainBase_existsUnique_factor D).pullback (localForget hL ρ)

/-- The relative determinants on the chains of one step. -/
abbrev stepLine : StackLine (localFibre hL (colourIdentity (wholeObj.{u} 0) (0 : Fin 1))) :=
  rootedRunLine hL hH (LanglandsTheory.inputRun (x := (0 : Fin 1)) ⟨rfl, rfl⟩)

/-- The relative determinants of the first of two colours, on the chains over their join. -/
abbrev firstLine (o : Equiv.Perm (Fin 2)) : StackLine (localFibre hL (labelledJoin o)) :=
  rootedRunLine hL hH (LanglandsTheory.inputRun (x := (0 : Fin 2)) ⟨rfl, rfl⟩)

/-- The chains over a join, as chains at one of the two colours. -/
abbrev joinInput (o : Equiv.Perm (Fin 2)) (a : Fin 2) :
    labelledJoin.{u + 1} o ⟶ colourIdentity (pairColours 0 0) a :=
  toInputIdentity (f := joinPair areJointlySurjective_pair o) (r := a) (s := (0 : Fin 1)) rfl

/-- The chains over a join, as chains at the output. -/
abbrev joinOutput (o : Equiv.Perm (Fin 2)) :
    labelledJoin.{u + 1} o ⟶ colourIdentity (wholeObj.{u} 1) (0 : Fin 1) :=
  toOutputIdentity (0 : Fin 1) (joinPair areJointlySurjective_pair o)

/-- Inverse images of crystals along transport of chains. -/
abbrev chainPullback {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
    sheafColours (localFibre hL σ).deRham ⥤ sheafColours (localFibre hL ρ).deRham :=
  colourPullback (ClassicalPrestack.deRhamMap (localTransport hL o))

variable [InnerFibration (automorphicFamily.proj k H X)]

/-- The crystals of half-twisted sheaves over a tuple of colours, at one of them. -/
def colourCrystals (Y : FactorisationOperad.{u + 1}) (a : Fin Y.index.card) :
    (twistedIndex k H X).Fiber Y ⥤ sheafColours (localFibre hL (colourIdentity Y a)).deRham :=
  have := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have := isEquivalence_fibreToFiber (automorphicFamily.proj k H X) (nerveEquiv.symm Y)
  (fibreToFiber (automorphicFamily.proj k H X) (nerveEquiv.symm Y)).inv ⋙
    mapHo (fibreMap (p := automorphicFamily.proj k H X)
      (q := sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (automorphicFamily k H X).ι rfl (nerveEquiv.symm Y) ≫
      colourCrystal hL hH Y a) ⋙ toSheafColours _

/-- The crystals of a pair of half-twisted sheaves at one of its colours, on the chains over a
join. -/
def joinMember (o : Equiv.Perm (Fin 2)) (a : Fin 2) :
    (twistedIndex k H X).Fiber (pairColours.{u + 1} 0 0) ⥤
      sheafColours (localFibre hL (labelledJoin o)).deRham :=
  colourCrystals hL hH (pairColours 0 0) a ⋙ chainPullback hL (joinInput o a)

/-- The crystals at the output of a join, on the chains over the join. -/
def joinValue (o : Equiv.Perm (Fin 2)) : (twistedIndex k H X).Fiber (wholeObj.{u} 1) ⥤
    sheafColours (localFibre hL (labelledJoin o)).deRham :=
  colourCrystals hL hH (wholeObj.{u} 1) (0 : Fin 1) ⋙ chainPullback hL (joinOutput o)

/-- At the chain `w` the join of a pair is the product of its crystals: the maps from the outer part
of `w` to that of a chain over an algebraically closed field come from maps of chains, unless one of
the crystals vanishes. -/
def CarriesJoin (o : Equiv.Perm (Fin 2)) (x : (twistedIndex k H X).Fiber (pairColours.{u + 1} 0 0))
    (w : (localFibre hL (labelledJoin.{u + 1} o)).obj) : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {z : (localFibre hL (labelledJoin o)).obj},
    (z.1.chain.algebra ≅ CommAlgCat.of k K) →
      (∀ a, ¬ _root_.MainEquivalence.VanishesAt (toSkeleton ((joinMember hL hH o a).obj x)) z) →
      ∀ t : (chainMaps hL ((localTransport hL (joinOutput o)).obj w)).obj
        ((localTransport hL (joinOutput o)).obj z),
        t ∈ Set.range ((chainImage hL (joinOutput o) w).app z)

end SatakeTheory.MainEquivalence

end
