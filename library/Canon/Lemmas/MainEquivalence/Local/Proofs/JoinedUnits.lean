import Canon.Lemmas.LanglandsTheory.RanTuples.FiniteSubsets
import Canon.Lemmas.MainEquivalence.Local.Proofs.LocalColours
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitTransport
import Canon.Lemmas.SatakeTheory.Tori.Proofs.MovedColours
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeUnits

/-!
# Satake functors at the trivial representations over several labels

The trivial representations over all tuples of colours are carried to each other by all operations.
So the value of a Satake functor at the one over a colour with several labels is a join of units,
which is the unit.

## Main results

* `SatakeTheory.MainEquivalence.isChainUnit_unitRepresentations_whole`: the unit over several labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsTheory Simplicial Opposite
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke

namespace SatakeTheory.MainEquivalence

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  [InnerFibration (automorphicFamily.proj k H X)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {A : Type u} [CommRing A] [HopfAlgebra k A]
  {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k A ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The value at the trivial representations over several labels is the unit.** -/
theorem isChainUnit_unitRepresentations_whole (hS : IsSatakeMap P Pd η S) {n : ℕ}
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (wholeObj.{u} n)) :
        SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 = (S.app _ ((unitRepresentations X BG).app (op ⦋0⦌)
      (nerveEquiv.symm (wholeObj.{u} n)))).1) :
    IsChainUnit hL hH ((colourCrystal hL hH (wholeObj.{u} n) (0 : Fin 1)).app _ x) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have := quasicategory_localHeckeSheaves (X := X) hH
  let R := localRealisation hL hH hq
  let U := unitRepresentations X BG ≫ S ≫ (automorphicFamily k H X).ι
  have hU : U ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (unitRepresentations X BG ≫ ·)
      ((Category.assoc _ _ _).trans hS.1.choose)).trans (unitRepresentations_proj X BG))
  have hU' (e : (nerve FactorisationOperad.{u + 1}) _⦋1⦌) : IsCoCartesianEdge (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) (U.app _ e) :=
    Tori.isCoCartesianEdge_representation_ι hH hS.1 _ (isCoCartesianEdge_unitRepresentations X BG e)
  let v (Y : FactorisationOperad.{u + 1}) : (fibre (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨U.app _ (nerveEquiv.symm Y), (vertex_mem_fibre_iff _ _ _).2
      (ConcreteCategory.congr_hom (NatTrans.congr_app hU (op ⦋0⦌)) _)⟩
  have h : IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ (v (steps 1))) := by
    have hy : (twistedIndex k H X).obj (HomotopyCategory.mk (S.app _
        ((unitRepresentations X BG).app (op ⦋0⦌) (ComposableArrows.mk₀ (steps 1))))) = steps 1 :=
      congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app hU (op ⦋0⦌))
        (ComposableArrows.mk₀ (steps 1)))
    obtain ⟨e⟩ := sheafClass_eq_iff.1 ((sheafClass_colourCrystal_eq hL hH (x := v (steps 1)) rfl hy
      (0 : Fin 1)).trans (sheafClass_stepCrystals hL ⟨_, hy⟩).symm)
    exact (isChainUnit_unitRepresentations hL hH hS.hasSatakeValues (y := ⟨_, hy⟩)
      rfl).of_iso e.symm
  have key {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) :
      Nonempty ((sheafTransport hq f).obj (hoObj (v Y)) ≅ hoObj (v Z)) :=
    ⟨(R.exists_iso_of_isStronglyCocartesian _ (R.isStronglyCocartesian f _) _
      (IsCoCartesianEdge.isStronglyCocartesian_homMk (e := (nerve.edgeMk f).map U) (hU' _) f
        (ConcreteCategory.congr_hom (NatTrans.congr_app hU (op ⦋1⦌)) _))).choose⟩
  obtain rfl : x = v (wholeObj n) := Subtype.ext hx
  obtain ⟨j⟩ := key (joinSteps n (Equiv.refl _))
  have hv : IsHalfTwisted (v (steps (n + 1))).1 := (vertex_mem_fullSubcomplex_iff _).1
    (S.app _ ((unitRepresentations X BG).app (op ⦋0⦌) (nerveEquiv.symm (steps (n + 1))))).2
  refine (IsChainUnit.sheafTransport hq (joinSteps n (Equiv.refl _)) (0 : Fin 1)
    (A := hoObj (v (steps (n + 1)))) hv fun r => .of_positionMap hq ?_).of_iso
      ((colourCrystalHo hL hH (wholeObj.{u} n) (0 : Fin 1)).mapIso j)
  obtain ⟨i⟩ := key (SatakeTheory.positionMap (steps (n + 1)) r)
  exact h.of_iso ((colourCrystalHo hL hH (steps 1) (0 : Fin 1)).mapIso i.symm)

end SatakeTheory.MainEquivalence

end
