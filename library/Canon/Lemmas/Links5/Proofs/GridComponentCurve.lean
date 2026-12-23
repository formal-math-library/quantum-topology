/-
The closed curve along a component of a planar grid diagram, in its two placements.
-/
import Canon.Lemmas.Published5.GridComponentCurve
import Canon.Other.Proofs.Lemmas.Floer.Grid.Link

/-!
# The closed curve along a component of a grid diagram, in its two placements

`Published5.GridDiagram.componentCurve` runs through the centres `(i + 1/2, j + 1/2)` of the
squares of a planar grid diagram and starts in a given column.
`Canon.GridDiagram.componentCurve` has the centres of the squares at `(i, j)` and starts in a
chosen column of the component.  The two curves differ by the translation of space by
`(1/2, 1/2, 0)` and by nothing else when they start in the same column; for another first column
the parameter is shifted as well.

## Main results

* `Links5.gridDiagramEquiv`: the two presentations of the planar grid diagrams of positive grid
  number are the same data.
* `Links5.componentCurve_out`: from the chosen column, the curves differ by the translation.
* `Links5.exists_componentCurve_eq`: from any column of the component, they differ by the
  translation and a shift of the parameter.
-/

namespace Links5

variable {n : ℕ}

/-- The planar grid diagrams of positive grid number in their two presentations. -/
def gridDiagramEquiv (hn : 0 < n) : Canon.GridDiagram n ≃ Grid.Diagram n where
  toFun G := ⟨G.O, G.X, G.O_ne_X⟩
  invFun G := ⟨G.O, G.X, G.O_ne_X, hn⟩

variable (G : Canon.GridDiagram n)

@[simp]
theorem gridDiagramEquiv_O : (gridDiagramEquiv G.pos G).O = G.O := rfl

@[simp]
theorem gridDiagramEquiv_X : (gridDiagramEquiv G.pos G).X = G.X := rfl

/-- The link leads to the same next column in both presentations. -/
@[simp]
theorem gridDiagramEquiv_next : (gridDiagramEquiv G.pos G).next = G.componentPerm := rfl

/-- Half a square to the right and half a square up. -/
noncomputable def halfSquare : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 1 / 2, 0]

/-- The curve that starts in the column `b` is the strand from this column, moved by half a
square to the right and up; the strand passes one column in each unit of time, so its parameter is
multiplied by the number of columns of the component. -/
theorem componentCurve_eq_strand (b : Fin n) (t : ℝ) :
    Published5.GridDiagram.componentCurve (gridDiagramEquiv G.pos G) b t =
      G.strand b (Function.minimalPeriod G.componentPerm b * t) + halfSquare := by
  set s := (Function.minimalPeriod G.componentPerm b : ℝ) * t with hs
  have hD : 2 * (Function.minimalPeriod (gridDiagramEquiv G.pos G).next b : ℝ) * t = 2 * s := by
    rw [hs, mul_assoc, gridDiagramEquiv_next]
  have hsin : Real.sin (Real.pi * (2 * s)) = Real.sin (2 * Real.pi * s) := by ring_nf
  have h1 := Int.floor_le (2 * s)
  have h2 := Int.lt_floor_add_one (2 * s)
  have hfloor (q : ℤ) (h : (2 * q : ℝ) ≤ 2 * s) (h' : 2 * s < 2 * q + 2) : ⌊s⌋ = q :=
    Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rcases Int.even_or_odd' ⌊2 * s⌋ with ⟨q, hq | hq⟩ <;> rw [hq] at h1 h2 <;> push_cast at h1 h2
  · have hf := hfloor q h1 (by linarith)
    have h3 : Real.smoothTransition (2 * Int.fract s - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by rw [Int.fract, hf]; linarith)
    have h4 : 2 * Int.fract s = 2 * s - 2 * q := by rw [Int.fract, hf]; ring
    rw [Published5.GridDiagram.componentCurve_of_even _ b q (by rw [hD, hq]), hD, hsin,
      Canon.GridDiagram.strand, Canon.GridDiagram.columnAt, hf, h3, h4, halfSquare]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_ring']
    ring
  · have hf := hfloor q (by linarith) (by linarith)
    have h3 : Real.smoothTransition (2 * Int.fract s) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [Int.fract, hf]; linarith)
    have h4 : 2 * Int.fract s - 1 = 2 * s - 2 * q - 1 := by rw [Int.fract, hf]; ring
    have h5 : (G.componentPerm ^ (q + 1)) b = G.componentPerm ((G.componentPerm ^ q) b) := by
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    rw [Published5.GridDiagram.componentCurve_of_odd _ b q (by rw [hD, hq]), hD, hsin,
      Canon.GridDiagram.strand, Canon.GridDiagram.columnAt, hf, h3, h4, halfSquare]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_ring', h5]
    ring

/-- **The curves from the chosen column of a component** differ by half a square in each
direction. -/
theorem componentCurve_out (c : G.Component) (t : ℝ) :
    Published5.GridDiagram.componentCurve (gridDiagramEquiv G.pos G) (Quotient.out c) t =
      G.componentCurve c t + halfSquare :=
  componentCurve_eq_strand G _ t

/-- **The curves along a component** differ by half a square in each direction and by a shift of
the parameter, whatever the first column is. -/
theorem exists_componentCurve_eq (b : Fin n) :
    ∃ a : ℝ, ∀ t, Published5.GridDiagram.componentCurve (gridDiagramEquiv G.pos G) b t =
      G.componentCurve (G.component b) (t + a) + halfSquare := by
  obtain ⟨m, -, hm⟩ := (G.component_eq_iff.1
    (Quotient.out_eq (G.component b) : G.component _ = _)).exists_pow_eq'
  set b' : Fin n := Quotient.out (G.component b)
  have hp : Function.minimalPeriod G.componentPerm b =
      Function.minimalPeriod G.componentPerm b' := by
    rw [← hm, ← Equiv.Perm.iterate_eq_pow]
    exact Function.minimalPeriod_apply_iterate (G.componentPerm.injective.mem_periodicPts b') m
  have h0 : (Function.minimalPeriod G.componentPerm b' : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (G.minimalPeriod_pos b').ne'
  refine ⟨m / Function.minimalPeriod G.componentPerm b', fun t => ?_⟩
  rw [componentCurve_eq_strand, hp, Canon.GridDiagram.componentCurve, mul_add,
    mul_div_cancel₀ _ h0]
  have h := G.strand_add_int b' (Function.minimalPeriod G.componentPerm b' * t) m
  rw [zpow_natCast, hm, Int.cast_natCast] at h
  rw [h]

end Links5
