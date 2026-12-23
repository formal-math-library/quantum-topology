/-
The states of the two ends of the U-turn of the half-plane and their order on the boundary.
-/
import Canon.Skein.MullerBasis
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.VerticalTangle

/-!
# The stated ends of the U-turn

The boundary line of the half-plane `x₀ ≥ 0` runs in the direction of decreasing `x₁`, so the
boundary point `(0, u)` comes before the boundary point `(0, v)` when `v < u`.  The U-turn of the
half-plane has one end over `(0, 0)` and one end over `(0, 1)`, each with its state.

## Main results

* `Skein.HalfPlaneBoundary.boundaryPrecedes_bpt`: the point `(0, u)` comes before `(0, v)` when
  `v < u`.
* `Skein.HalfPlaneBoundary.bpt_zero_mem_uTurnTangle_ends`,
  `Skein.HalfPlaneBoundary.bpt_one_mem_uTurnTangle_ends`: the two ends of the U-turn, with their
  states.
* `Skein.HalfPlaneBoundary.eq_or_eq_of_mem_uTurnTangle_ends`: the state of an end of the
  U-turn is read off from the boundary point under it.
-/

open scoped Manifold ContDiff

namespace Skein.HalfPlaneBoundary

/-- On the boundary line of the half-plane with its standard orientation, the point `(0, u)`
comes before the point `(0, v)` when `v < u`. -/
theorem boundaryPrecedes_bpt {u v : ℝ} (h : v < u) :
    BoundaryPrecedes halfPlaneOrientation (bpt u) (bpt v) := by
  refine ⟨stretch ((u - v) / 2) ((u + v) / 2), isOrientedHalfDisc_stretch (by linarith) _,
    bpt 1, bpt_mem_standardHalfDisc (by norm_num), bpt (-1),
    bpt_mem_standardHalfDisc (by norm_num), bpt_val_zero 1, bpt_val_zero (-1), ?_, ?_, ?_⟩
  · rw [bpt_val_one, bpt_val_one]
    norm_num
  · rw [stretch_bpt]
    exact congrArg bpt (by ring)
  · rw [stretch_bpt]
    exact congrArg bpt (by ring)

section UTurn

variable {L : Type*} {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L)

/-- The end of the U-turn tangle over the boundary point `(0, 0)`, at the height `h₀`, has the
label `ε₀`. -/
theorem bpt_zero_mem_uTurnTangle_ends : (bpt 0, h₀) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 ε₀ := by
  rw [uTurnTangle_ends]
  refine ⟨bpt_val_zero 0, Or.inl ⟨rfl, bpt_val_one 0, ?_⟩⟩
  rw [sub_self, abs_zero]
  norm_num

/-- The end of the U-turn tangle over the boundary point `(0, 1)`, at the height `h₁`, has the
label `ε₁`. -/
theorem bpt_one_mem_uTurnTangle_ends : (bpt 1, h₁) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 ε₁ := by
  rw [uTurnTangle_ends]
  refine ⟨bpt_val_zero 1, Or.inr ⟨rfl, bpt_val_one 1, ?_⟩⟩
  rw [sub_self, abs_zero]
  norm_num

/-- An end of the U-turn tangle with the label `l` lies over the boundary point `(0, 0)` and
`l` is the label `ε₀`, or it lies over the boundary point `(0, 1)` and `l` is the label `ε₁`. -/
theorem eq_or_eq_of_mem_uTurnTangle_ends {l : L} {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 l) :
    (ε₀ = l ∧ p.1.1 1 = 0) ∨ (ε₁ = l ∧ p.1.1 1 = 1) := by
  rw [uTurnTangle_ends] at hp
  rcases hp.2 with ⟨e, h, -⟩ | ⟨e, h, -⟩
  · exact Or.inl ⟨e, h⟩
  · exact Or.inr ⟨e, h⟩

end UTurn

end Skein.HalfPlaneBoundary
