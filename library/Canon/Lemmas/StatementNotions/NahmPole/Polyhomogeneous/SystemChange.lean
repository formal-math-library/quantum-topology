/-
First order systems on coordinates related by a change that keeps the boundary.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.FullExpansion

/-!
# Changes of first order systems at the boundary

Two systems `∑ a ∂ + b` and `∑ a' ∂ + b'` are related by a map `T` of the coordinates and a family
`Λ` of changes of the unknown when `Λ (u' ∘ T)` solves the first as `u'` solves the second.

## Main definitions

* `KapustinWitten.systemOp a b U`: the system applied to `U`.
* `KapustinWitten.IsSystemChange`: the relation of two systems.

## Main results

* `KapustinWitten.IsSystemChange.systemOp_eq_zero`: a solution gives a solution.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {a a' : Fin 4 → Coord → H →L[ℝ] H} {b b' : Coord → H →L[ℝ] H} {T : Coord → Coord}
  {Λ : Coord → H →L[ℝ] H} {V V' : Set Coord}

/-- The system `∑ a ∂ + b` applied to a function. -/
def systemOp (a : Fin 4 → Coord → H →L[ℝ] H) (b : Coord → H →L[ℝ] H) (U : Coord → H) (z : Coord) :
    H :=
  ∑ μ, a μ z (fderiv ℝ U z (Pi.single μ 1)) + b z (U z)

/-- `Λ (u' ∘ T)` satisfies `∑ a ∂ + b` as `u'` satisfies `∑ a' ∂ + b'`. -/
structure IsSystemChange (a : Fin 4 → Coord → H →L[ℝ] H) (b : Coord → H →L[ℝ] H)
    (a' : Fin 4 → Coord → H →L[ℝ] H) (b' : Coord → H →L[ℝ] H) (T : Coord → Coord)
    (Λ : Coord → H →L[ℝ] H) (V V' : Set Coord) : Prop where
  /-- The map of the coordinates keeps the boundary. -/
  map : IsBoundaryMap V V' T
  /-- The change of the unknown is smooth up to the boundary. -/
  contDiffOn : ContDiffOn ℝ ∞ Λ (V ∩ closedUpperPart)
  /-- The systems correspond. -/
  change : ∀ z ∈ V ∩ upperPart, ∃ Φ : H →L[ℝ] H, ∀ U', ContDiffOn ℝ ∞ U' (V' ∩ upperPart) →
    systemOp a b (fun y => Λ y (U' (T y))) z = Φ (systemOp a' b' U' (T z))

namespace IsSystemChange

variable (h : IsSystemChange a b a' b' T Λ V V')
include h

/-- A solution gives a solution. -/
theorem systemOp_eq_zero {U' : Coord → H} (hU : ContDiffOn ℝ ∞ U' (V' ∩ upperPart))
    (h0 : ∀ w ∈ V' ∩ upperPart, systemOp a' b' U' w = 0) {z : Coord} (hz : z ∈ V ∩ upperPart) :
    systemOp a b (fun y => Λ y (U' (T y))) z = 0 := by
  obtain ⟨Φ, hΦ⟩ := h.change z hz
  rw [hΦ U' hU, h0 _ (h.map.mapsTo_upperPart hz), map_zero]

end IsSystemChange

end KapustinWitten
