import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingTransport
import Canon.Lemmas.SatakeTheory.LocalHecke.StepNodes

/-!
# Chains whose two end bundles agree

Over an operation with one input of Hecke kind the bundles at all cuts of a chain agree once those
at the start and at the end do.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsTheory LanglandsTheory.Hecke SSet
open LanglandsStatement.FactorisationOperation (colour heckeInputs)
open LanglandsTheory.UnitLocus (CutsExtend)
open SatakeTheory.LocalHecke

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ : FactorisationOperation.{u + 1}}

/-- The bundles of a chain with one step agree when those at its ends do. -/
theorem agreeing_endNodes_subset (hρ : (heckeInputs ρ).Subsingleton)
    (h : (colour ρ).isHecke = true) :
    agreeing hL {(ChainPoint.startNode h, ChainPoint.endNode h)} ⊆ agreeing hL Set.univ := by
  rintro ⟨A, rfl⟩ hA
  refine (mem_agreeing_univ_iff hL).2 fun D => (isIdleRun_iff_cutsExtend D).2 ?_
  have hD := inputs_before hρ D
  refine (CutsExtend.of_inputs_eq hD).trans ((hA _ rfl).trans (CutsExtend.of_inputs_eq ?_))
  exact (carrier_eq_heckeInputs hρ D).symm.trans ((congrArg (· ∪ D.carrier) hD).trans
    (Set.empty_union _)).symm

end SatakeTheory

end
