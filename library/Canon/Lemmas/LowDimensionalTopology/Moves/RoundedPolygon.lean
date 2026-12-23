/-
Plane diagrams drawn by polygons with smoothly rounded corners.
-/
import Canon.Diagram.PlaneIsotopy
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.LowDimensionalTopology.Moves.CornerArc
import Canon.Lemmas.Reidemeister.PolyCurve

/-!
# Rounded polygons

A configuration `v : κ × ZMod m → E` of closed polygons gives closed curves of period `m`: near
the vertex of number `K` the curve is the rounded corner between the two edges at that vertex, and
elsewhere it runs along the edges.  A plane diagram is a rounding of a configuration in space if,
for all sufficiently small roundings, it is plane isotopic to the vertical projection of the
rounded polygons.

## Main definitions and results

* `LowDimensionalTopology.roundedCurve`: the rounded polygons as closed curves.
* `LowDimensionalTopology.roundedCurve_eq_polyCurve`: away from the vertices they are the polygons.
* `LowDimensionalTopology.IsRoundingOf`: the diagrams they give.
* `LowDimensionalTopology.IsRoundingOf.planeIsotopic`: two roundings are plane isotopic.
-/

open Set Reidemeister
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed polygon `i` with corners rounded at scale `ε`, as a curve of period `m`.  On the
interval of length one centred at the integer `K` it is the rounded corner at the vertex
`(i, K)`. -/
def roundedCurve (ε : ℝ) (v : κ × ZMod m → E) (i : κ) (x : ℝ) : E :=
  cornerArc ε (v (i, (round x : ℤ))) (v (i, (round x : ℤ)) - v (i, ((round x - 1 : ℤ) : ZMod m)))
    (v (i, ((round x + 1 : ℤ) : ZMod m)) - v (i, (round x : ℤ))) (x - round x)

/-- Away from the vertices a rounded polygon is the polygon. -/
theorem roundedCurve_eq_polyCurve {ε : ℝ} (hε : 0 < ε) (v : κ × ZMod m → E) (i : κ) {x : ℝ}
    (hx : ε ≤ |x - round x|) : roundedCurve ε v i x = polyCurve v i x := by
  have hr := abs_sub_round x
  rw [abs_le] at hr
  rcases le_total 0 (x - round x) with h | h
  · rw [abs_of_nonneg h] at hx
    rw [roundedCurve, cornerArc_of_ge hε hx,
      show x = ((round x : ℤ) : ℝ) + (x - round x) by ring,
      polyCurve_intCast_add v i (round x) ⟨h, by linarith⟩, edgePoint_eq_add]
    simp [cyclicNext]
  · rw [abs_of_nonpos h] at hx
    have e : x = (((round x - 1 : ℤ)) : ℝ) + (x - round x + 1) := by push_cast; ring
    rw [roundedCurve, cornerArc_of_le hε (by linarith), e,
      polyCurve_intCast_add v i (round x - 1) ⟨by linarith, by linarith⟩, edgePoint_eq_add', ← e]
    simp [cyclicNext, smul_sub, sub_smul]
    abel

variable {k : ℕ}

/-- The diagram `D` is a rounding of the polygons `v`: for every small enough `ε > 0` the polygons
rounded at scale `ε`, run through in `2π`, form a link with a diagram plane isotopic to `D`. -/
def IsRoundingOf (D : Diagram.PlaneDiagram k)
    (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (D' : Diagram.PlaneDiagram k),
      (∀ i t, L i t = roundedCurve ε v i (t * (m / (2 * Real.pi)))) ∧ D'.IsProjectionOf L ∧
        D.PlaneIsotopic D'

/-- A diagram plane isotopic to a rounding is a rounding. -/
theorem IsRoundingOf.of_planeIsotopic {D D' : Diagram.PlaneDiagram k}
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (h : IsRoundingOf D v)
    (hiso : D'.PlaneIsotopic D) : IsRoundingOf D' v := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨L, E, hL, hE, hDE⟩ := h ε hε
  exact ⟨L, E, hL, hE, hiso.trans hDE⟩

/-- Two roundings of the same polygons are plane isotopic. -/
theorem IsRoundingOf.planeIsotopic {D D' : Diagram.PlaneDiagram k}
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (h : IsRoundingOf D v)
    (h' : IsRoundingOf D' v) : D.PlaneIsotopic D' := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  obtain ⟨ε₁, hε₁, h'⟩ := h'
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min hε₀ hε₁)
  obtain ⟨L, E, hL, hE, hDE⟩ := h ε ⟨hε, hlt.trans_le (min_le_left _ _)⟩
  obtain ⟨L', E', hL', hE', hDE'⟩ := h' ε ⟨hε, hlt.trans_le (min_le_right _ _)⟩
  have hLL : ∀ i t, L i t = L' i t := fun i t => (hL i t).trans (hL' i t).symm
  have hEE : E = E' := hE.diagram_eq
    ⟨fun i t => by rw [hE'.1 i t, hLL],
      fun i j s t hst hne => by rw [hLL, hLL]; exact hE'.2 i j s t hst hne⟩
  exact hDE.trans (hEE ▸ hDE'.symm)

end LowDimensionalTopology
