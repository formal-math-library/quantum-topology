/-
Fibred vertices with mirrors have odd elements.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Model
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Code

/-!
# Odd elements of fibred vertices

A vertical model with a reflection and every horizontal model have odd elements, so neither is
the only vertex of a code of a closed piece.

## Main results

* `LowDimensionalTopology.Fibred.IsVerticalModel.parity_ne_one`,
  `LowDimensionalTopology.Fibred.IsHorizontalVertex.parity_ne_one`.
-/

open LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology.Fibred

variable {G : Type} [Group G] {X : MarkedVertex G}

/-- **A vertical model with a reflection has an odd element.** -/
theorem IsVerticalModel.parity_ne_one {c : VerticalCode} {e : c.Group ≃* G}
    (h : IsVerticalModel c X e) {j : Fin c.numCircles} (hj : 0 < c.len j) : X.parity ≠ 1 :=
  fun hp => by
    have e1 := h.parity (vMirror ⟨j, ⟨0, hj⟩⟩)
    rw [hp, MonoidHom.one_apply, MirrorGroup.parity_mirror] at e1
    exact absurd e1 (by decide)

/-- **A horizontal model has an odd element.** -/
theorem IsHorizontalVertex.parity_ne_one {ε : Bool} {g n : ℕ} {es ms : List ℕ}
    {e : G ≃* HorizontalGroup ε g n} (h : IsHorizontalVertex X ε g n es ms e) : X.parity ≠ 1 :=
  fun hp => by
    have e1 := h.parity (e.symm (horizontalMirror 0))
    rw [hp, MonoidHom.one_apply, e.apply_symm_apply, parity_horizontalMirror] at e1
    exact absurd e1 (by decide)

end LowDimensionalTopology.Fibred
