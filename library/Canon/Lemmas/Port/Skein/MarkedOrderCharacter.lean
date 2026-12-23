import Canon.Lemmas.Port.Manifold.Open.Immersion
import Canon.Lemmas.Port.Notions.Manifold.Surface.Marked
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Sequences
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Canon.Lemmas.Port.Manifold.SmoothDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.DualNumber

/-!
# A character of the Muller algebra that sees the order of ends

On a surface whose marked points are on the boundary, two ends at one marked point always make a
positive frame in exactly one order. So the twist of a link has the parity of the number of pairs
of ends at one point with different heights. Over the dual numbers modulo two, with `v = 1 + ε`,
the state sum times `v` to the number of pairs of simultaneous ends is therefore a character of
the Muller algebra: it separates the orders of two ends at one marked point.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Port.MarkedSurface

variable {S : MarkedSurface}

/-! ### Inward velocities -/

/-- Two linearly independent vectors make a positive frame in one of the two orders. -/
lemma isPositiveFrame_or_swap {x : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v, w]) :
    IsPositiveFrame x v w ∧ ¬IsPositiveFrame x w v ∨
      ¬IsPositiveFrame x v w ∧ IsPositiveFrame x w v := by
  unfold IsPositiveFrame
  generalize S.orientation.orient x = o
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero, isPositiveFrame_rayOfNeZero]
  set c := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have hswap : (fun i => ![w, v] (Fin.cast c i)) =
      (fun i => ![v, w] (Fin.cast c i)) ∘ Equiv.swap (Fin.cast c.symm 0) (Fin.cast c.symm 1) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast c.symm j = i := ⟨Fin.cast c i, by simp⟩
    fin_cases j <;> simp
  have hne : f (fun i => ![v, w] (Fin.cast c i)) ≠ 0 := by
    have hli := h.comp (Fin.cast c) (Fin.cast_injective c)
    let B := basisOfLinearIndependentOfCardEqFinrank' _ hli (Fintype.card_fin _)
    have := (f.map_basis_ne_zero_iff B).2 hf
    simpa [B, Function.comp_def] using this
  rw [hswap, f.map_swap _ (by simp [Fin.ext_iff])]
  rcases hne.lt_or_gt with h' | h'
  · exact .inr ⟨h'.not_gt, by linarith⟩
  · exact .inl ⟨h', by linarith⟩

namespace MullerAlgebra

open TrivSqZeroExt

/-- `1 + t ε` in the dual numbers modulo two. -/
def dualPower (t : ZMod 2) : DualNumber (ZMod 2) := inl 1 + inr t

end MullerAlgebra

end Port.MarkedSurface
