import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedGerbe
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SmallMappingSpaces

/-!
# Chains without the colour, with a tuple of points

A chain on which no colour acts, with a tuple of points at further labels, is a bundle with a root
and the tuple.  So over reduced algebras it comes from one over an algebra of finite type.

## Main results

* `SatakeTheory.CoarseFunctor.isPointEquivalence_pairEnds`
* `SatakeTheory.CoarseFunctor.exists_descended_droppedPairs`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori LanglandsTheory.BunPicard
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd prodLift
  FiberProductPoint)
open LanglandsStatement.HeckeActionOperad (heckeMap)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ) {s : ℕ} (e : Fin (n + 1) → Fin s)

/-- The root at the start and the tuple of points. -/
abbrev pairEnds : (droppedPairs L n e).toBasedCategory ⥤ᵇ (rootedTuples L s).toBasedCategory :=
  (HeckeKernel.fiberProductMapFst (startFunctor L (projectionOperation.{u} n))
    (fiberProductSnd _ _) (stepTuple X (actionLabels.{u} e))).comp
    (prodLift ((fiberProductFst (fiberProductSnd _ _) _).comp (fiberProductFst _ _))
      (fiberProductSnd (fiberProductSnd _ _) _))

/-- **They determine the chain.** -/
theorem isPointEquivalence_pairEnds : IsPointEquivalence (pairEnds L n e) := by
  have hi : IsIdle (projectionOperation.{u} n) :=
    Set.eq_empty_of_forall_notMem fun _ h => nomatch h.1
  have := hi.faithful_startFunctor (L := L)
  have := hi.full_startFunctor (L := L)
  exact (IsPointEquivalence.fiberProductMapFst (.of_full_faithful (reachesPoints_startFunctor L _))
    _ _).comp (isPointEquivalence_prodPair _)

section Descent

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Chains with a tuple of points over reduced algebras descend** to algebras of finite type. -/
theorem exists_descended_droppedPairs (hH : HopfAlgebra.IsReductive k H)
    (x : (droppedPairs L n e).obj) (hx : IsReduced ((droppedPairs L n e).p.obj x)) :
    ∃ v : (droppedPairs L n e).obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k ((droppedPairs L n e).p.obj v) ∧
        IsReduced ((droppedPairs L n e).p.obj v) := by
  have hF := isPointEquivalence_pairEnds L n e
  let y : (rootedTuples L s).obj := (pairEnds L n e).obj x
  have hy : IsReduced ((rootedTuples L s).p.obj y) := ((pairEnds L n e).w_obj x).symm ▸ hx
  obtain ⟨a, φ, ha, hφ⟩ := (HasDescent.prod (hasDescent_squareRootGerbe hH L y.fst)
    (hasDescent_pointsStack X (ULift.{u} (Fin s)) y.snd (y.base_eq ▸ hy))).exists_point
  obtain ⟨v, μ, hμ⟩ := hF.2 a
  obtain ⟨m, -⟩ := (hF.1 v x).2 (μ ≫ φ)
  have hv : (rootedTuples L s).p.obj a = (droppedPairs L n e).p.obj v :=
    (IsHomLift.domain_eq (rootedTuples L s).p (𝟙 _) μ).symm.trans ((pairEnds L n e).w_obj v)
  exact ⟨v, ⟨m⟩, hv ▸ ha, hv ▸ isReduced_of_injective ((rootedTuples L s).p.map φ).hom.toRingHom hφ⟩

end Descent

end SatakeTheory.CoarseFunctor

end
