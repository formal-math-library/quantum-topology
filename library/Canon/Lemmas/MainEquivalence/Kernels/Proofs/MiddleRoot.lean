import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepPairs

/-!
# The bundle between two steps

The second of the three bundles of a chain of two steps is the last one of its first step and the
first one of its second step, with its root.

## Main definitions

* `SatakeTheory.MainEquivalence.middleRoot`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory.Hecke
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- The second of three bundles is the first one of the second step and the last one of the
first. -/
theorem start_lift_secondStep (e : Fin 1 → Fin (0 + 1)) :
    (GlobalCut.start _).lift (secondStep.{u} e) = (finish _).lift (firstStep.{u} e) :=
  cut_ext_twoSteps e
    (iff_of_true ((mem_lift_secondStep e _ 0).2 (Or.inl rfl)) ((mem_lift_firstStep e _ 0).2
      ((mem_actingInputs_keptStep e 0).2 rfl)))
    (iff_of_false (fun h => ((mem_lift_secondStep e _ 1).1 h).elim (by decide) fun h => h.elim)
      fun h => absurd ((mem_actingInputs_keptStep e 1).1 ((mem_lift_firstStep e _ 1).1 h))
        (by decide))

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) (e : Fin 1 → Fin (0 + 1))

/-- **The bundle between two steps** is the last one of the first step and the first one of the
second. -/
def middleRoot : (rootedCurveTransport L (secondStep e)).comp (rootFunctor L (GlobalCut.start _)) ⟶
    (firstChain e L).comp (rootFunctor L (finish _)) :=
  invTransformation (partRoot L rfl) ≫ partRoot L (start_lift_secondStep e) ≫
    invTransformation (BasedCategory.whiskerRight (firstPartHom e L) (rootFunctor L _)) ≫
      BasedCategory.whiskerLeft (firstPart e L)
        (invTransformation (partRoot L (finish_eq_lift (toKeptStep e) fun _ => rfl)) ≫
          partRoot L (finish_eq_lift (toFirstStep e) fun _ => rfl))

end SatakeTheory.MainEquivalence

end
