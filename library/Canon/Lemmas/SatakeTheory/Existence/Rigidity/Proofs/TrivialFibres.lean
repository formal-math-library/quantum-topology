import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.NaturalOver
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.ColourTuples
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TrivialChains
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# The trivial chains over one operation

The chains of trivial bundles with the roots of square one over an operation are a section of the
chains with roots over their tuples of points.  Transport along maps of operations keeps them.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions and results

* `SatakeTheory.trivialFibre`: the trivial chains over an operation;
* `SatakeTheory.natOver_trivialFibre`: they are natural in the operation;
* `SatakeTheory.nonempty_trivialFibre_transport`: transport keeps them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra SSet
  LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap)
open LanglandsStatement.FactorisationOperation (colour)
open SatakeTheory.LocalHecke (localFibre localTransport)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)

/-- **The trivial chains with roots over an operation**, on the tuples of its output. -/
def trivialFibre (ρ : FactorisationOperation.{u + 1}) :
    (ofFunctor (colourTuples X (colour ρ))).toBasedCategory ⥤ᵇ
      (localFibre hL ρ).toBasedCategory where
  toFunctor := Functor.Fiber.inducedFunctor (F := operationElements X ρ ⋙ trivialChains X hH) rfl
  w := rfl

variable {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ)

/-- Trivial chains are natural in the operation. -/
theorem natOver_trivialFibre :
    NatOver (hlift := exists_isHomLift_of_leftFibrations hL)
      (hfac := existsUnique_factor_of_leftFibrations hL) f (trivialFibre hL hH ρ)
      ((ofFunctorMap (restrictTuples X f)).comp (trivialFibre hL hH σ)) := by
  refine ⟨fun z => (trivialChains X hH).map (toRestrictTuples f z), fun z => ⟨rfl, rfl, rfl, ?_⟩,
    fun z w φ => ?_⟩
  · exact Prod.ext ((Category.id_comp _).trans (Category.comp_id f)).symm rfl
  · refine ((trivialChains X hH).map_comp _ _).symm.trans
      ((congrArg (trivialChains X hH).map ?_).trans ((trivialChains X hH).map_comp _ _))
    exact CategoryOfElements.ext _ _ _ (Prod.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **Transport keeps trivial chains.** -/
theorem nonempty_trivialFibre_transport :
    Nonempty ((trivialFibre hL hH ρ).comp (localTransport hL f) ⟶
      (ofFunctorMap (restrictTuples X f)).comp (trivialFibre hL hH σ)) :=
  ((NatOver.transport _ f).factor (natOver_trivialFibre hL hH f)
    (Category.comp_id f)).nonempty_hom

end SatakeTheory

end
