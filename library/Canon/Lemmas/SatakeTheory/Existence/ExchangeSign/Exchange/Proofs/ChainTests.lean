import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.AutomorphicLift
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.Proofs.NegatedClasses

/-!
# Chains with roots as test points of the local Hecke space

Chains with roots over the parts of their operations are dg points of the local Hecke space, with
the values of the chains under maps of operations.

## Main results

* `SatakeTheory.exists_chainTests`: the dg points of chains with roots over the parts of their
  operations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits ClassicalLanglands InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory LanglandsSpectral

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **Chains with roots are test points** of the local Hecke space. -/
theorem exists_chainTests (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) :
    ∃ (P : OperationTest (chainOperation k H X) ⥤ RootedChainPoint.{u, u + 1} k H X)
      (m : Comma.fst (chainOperation k H X) (𝟭 _) ⋙ Comma.fst _ _ ⟶ P)
      (G : (nerve (OperationTest (chainOperation k H X)) : SSet.{u + 1}) ⟶
        dgPointsOver (automorphicPoints.toAlgebras k H X)),
      G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _) ∧
      G ≫ LocalHecke.localAlgebras k H X = nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
        ReducedTest.algebras (RootedChainPoint.toBase k H X) ∧
      G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P ∧
      ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
        ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm :=
  exists_reducedTests (fun a _ f => exists_isHomLift_of_leftFibrations hL a f)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)

end SatakeTheory
