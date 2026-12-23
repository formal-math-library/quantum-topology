/-
The upgrade of formal primitives to primitives among the states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Primitive

/-!
# Formal primitives and states

The homotopies of the two parts of the boundary exist, so a state of bounded order with a formal
primitive has a primitive among those states.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.exists_mem_boundedOrderStates_primitive`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PolarisedManifold n}
  {V : Interaction n P.M ι} (W : ResidualSpace P) (hn : n ≠ 0) (hcme : V.SatisfiesCME)
  (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData) (h3 : ∀ t, 3 ≤ V.arity t)

include hn hcme hV hhidden h3

/-- **A state with a formal primitive has a primitive among the states.** -/
theorem exists_mem_boundedOrderStates_primitive
    {ζ y : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hζ : ζ ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg) (hd : HasDegree (-1) ζ)
    (hy : y ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation)
    (h : IsFormalImage (W.master V) ζ y) :
    ∃ ξ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation,
      HasDegree (-1) ξ ∧ IsFormalImage (W.master V) ξ y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine exists_mem_boundedOrderStates_primitive_of_homotopy W (fun inA => Classical.choice
    (exists_sideHomotopy P.boundaryOrientation ?_)) hn hcme hV hhidden h3 hζ hd hy h
  cases inA
  exacts [P.isClopen_aPart.compl, P.isClopen_aPart]

end QuantisationTheory.BVBFV.RegularPrimitive

end
