import Canon.Lemmas.Supergeometry.Line.PointSpinor
import Canon.Lemmas.Supergeometry.Line.TimeSquare

/-!
# The time near the point zero of the line

## Main results

* `Supermanifold.eventually_isSquare_pointObject`: on the positive side the time is a square.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace Supermanifold

/-- On the positive side of the point zero of the line the time is a square. -/
theorem eventually_isSquare_pointObject {c : LineChart pointObject.total}
    (hc : c ∈ pointObject.atlas) (y : pointObject.total.space) :
    ∀ᶠ x in 𝓝 y, x ∈ pointObject.plus → ∃ (W : Opens pointObject.total.space) (h : W ≤ c.domain),
      x ∈ W ∧ IsSquare (((1 : ℤˣ) : ℤ) • pointObject.total.restrict h c.coords.time) := by
  refine .of_forall fun x hx => ?_
  have hxc : x ∈ c.domain := by
    obtain rfl := hc
    trivial
  refine c.exists_isSquare hxc ?_
  have h : c.time x = lineTime (W := (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) x :=
    (dif_pos hxc).trans (evalAt_time_pointObject hc ⟨x, hxc⟩)
  rw [h, Units.val_one, Int.cast_one, one_mul]
  exact hx

end Supermanifold

end
