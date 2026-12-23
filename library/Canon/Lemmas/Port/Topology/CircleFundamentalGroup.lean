import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# The fundamental group of the circle and of spaces homotopy equivalent to it
-/

noncomputable section

/-- The fundamental group of the circle is infinite cyclic. -/
theorem Circle.nonempty_fundamentalGroup_mulEquiv_int' :
    Nonempty (FundamentalGroup Circle 1 ≃* Multiplicative ℤ) := by
  let f : ℤ →+ AddSubgroup.zmultiples (2 * Real.pi) :=
    (zmultiplesHom ℝ (2 * Real.pi)).codRestrict _ fun n ↦ ⟨n, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h ↦ ?_, fun ⟨r, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩⟩
    have h' : a • (2 * Real.pi) = b • (2 * Real.pi) := congrArg Subtype.val h
    simpa [Real.pi_ne_zero] using h'
  let e := Circle.isAddQuotientCoveringMap_exp.toMultiplicative.fundamentalGroupEquiv
    (x := (1 : Circle)) ⟨0, Circle.exp_zero⟩
  let u : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ ≃*
      Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    ⟨MulOpposite.opEquiv.symm, fun a b ↦ mul_comm _ _⟩
  exact ⟨(e.trans u).trans (AddEquiv.ofBijective f hf).toMultiplicative.symm⟩

/-- A homotopy equivalence induces an isomorphism of fundamental groups. -/
theorem ContinuousMap.HomotopyEquiv.nonempty_fundamentalGroup_mulEquiv' {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (e x)) :=
  ⟨MulEquiv.ofBijective (FundamentalGroup.map e.toFun x)
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective _ _)⟩
