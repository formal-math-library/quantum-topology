import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.LanglandsTheory.HalfTwist.HeckeWitness
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.AutomorphicLift

/-!
# Points over a colour of Hecke kind

Every chain over the identity of a colour of Hecke kind occurs over the one part of this colour.

## Main definitions

* `SatakeTheory.heckeIdentity n`: the identity of the colour.

## Main results

* `SatakeTheory.exists_partPoint`: the point.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement LanglandsTheory
open LanglandsSpectral (localOperations localAlgebras)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The identity of a colour of Hecke kind with one cluster. -/
abbrev heckeIdentity (n : ℕ) : FactorisationOperation.{u + 1} :=
  (SubOperation.toOperation (heckeTuple n)).obj ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩

/-- A chain over the reduced components of a dg algebra is the chain of a point over this algebra.
-/
theorem exists_partPoint (n : ℕ) (R : (DGAlgebra k) _⦋0⦌) (P : RootedChainPoint.{u, u + 1} k H X)
    (hP : (RootedChainPoint.toBase k H X).obj P = (heckeIdentity n,
      ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ R) :
        ComposableArrows _ 0).left)) :
    ∃ v : (partPoints (localOperations k H X) (heckeTuple n)) _⦋0⦌,
      (pullback.snd _ _ ≫ localAlgebras k H X :
        partPoints (localOperations k H X) _ ⟶ _).app _ v = R ∧
      (pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X :
        partPoints (localOperations k H X) _ ⟶ _).app _ v = ComposableArrows.mk₀ P := by
  obtain ⟨w, hw₁, hw₂⟩ := exists_pullback_app (r₁ := reducedChains (k := k))
    (r₂ := nerveMap (RootedChainPoint.toBase k H X)) (n := 0)
    (ComposableArrows.mk₀ (heckeIdentity n), (toAnimated k).app _ R) (ComposableArrows.mk₀ P)
    (ComposableArrows.ext₀ hP.symm)
  obtain ⟨w', hw'₁, hw'₂⟩ := exists_pullback_app (r₁ := automorphicPoints.toAlgebras k H X)
    (r₂ := toAnimated k) w R (congrArg Prod.snd hw₁)
  obtain ⟨v, -, hv₂⟩ := exists_pullback_app
    (r₁ := nerveMap (SubOperation.toOperation (heckeTuple n))) (r₂ := localOperations k H X)
    (ComposableArrows.mk₀ ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩) w'
    (Eq.trans (ComposableArrows.ext₀ rfl)
      ((congrArg (fun t => (automorphicPoints.toOperation k H X).app _ t) hw'₁).trans
        (congrArg Prod.fst hw₁)).symm)
  exact ⟨v, (congrArg (fun t => (localAlgebras k H X).app _ t) hv₂).trans hw'₂,
    (congrArg (fun t => (automorphicPoints.toChains k H X).app _ t)
      ((congrArg (fun t => (pullback.fst (automorphicPoints.toAlgebras k H X)
        (toAnimated k)).app _ t) hv₂).trans hw'₁)).trans hw₂⟩

end SatakeTheory
