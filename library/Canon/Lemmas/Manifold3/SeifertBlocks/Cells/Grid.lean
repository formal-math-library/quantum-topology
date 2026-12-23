/-
The grids on the boundary tori of Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Staircase

/-!
# Grids on the boundary tori

The ends of the pants are numbered afresh in the cyclic order of the seams of the cells: the
outer end first, then the end `3/4`, then the end `0`, with the node `0` of the outer circle at
`-2`.  The point `(x, y)` of the grid with `N` steps is at `2π x / N` along the circle and at
`2π y / N` along the fibre, and in the coordinates of its solid torus `t = 2π (α x - β y) / N` up
to a shift.

* `Manifold3.SeifertBlocks.holedPants`: the pants between the three boundary circles.
* `Manifold3.SeifertBlocks.endIndex`, `Manifold3.SeifertBlocks.endShift`: the new numbering.
* `Manifold3.SeifertBlocks.gridCircle`, `Manifold3.SeifertBlocks.gridPoint`: the grids.
* `Manifold3.SeifertBlocks.endSlope`: the slope of a solid torus.
* `Manifold3.SeifertBlocks.capPoint`: a solid torus in the coordinates of its grid, with
  `Manifold3.SeifertBlocks.gridPoint_eq_capPoint`.
-/

open scoped Manifold ContDiff
open Real Set Metric

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- The pants between their boundary circles: the disc of radius `2` without the open discs of
radius `1/4` around `0` and `3/4`. -/
def holedPants : Set ℂ :=
  {z | ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - ((3 / 4 : ℝ) : ℂ)‖}

/-- The holed pants lie in the pants. -/
theorem holedPants_subset_domain : holedPants ⊆ domain := by
  intro z hz
  refine ⟨mem_ball_zero_iff.2 (by linarith [hz.1]), ?_⟩
  rintro (rfl | hz')
  · have := hz.2.1
    norm_num at this
  · rw [mem_singleton_iff] at hz'
    have := hz.2.2
    rw [hz', sub_self, norm_zero] at this
    norm_num at this

/-- The end with the number `i` in the cyclic order of the seams. -/
def endIndex : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The angle of the node `0` of the end `i`. -/
def endShift : Fin 3 → ℝ := ![π, 0, 0]

/-- The boundary circle `i` of the pants with `N` steps to a turn. -/
def gridCircle (N : ℕ) (i : Fin 3) (x : ℝ) : ℂ :=
  ring (endIndex i) 0 (2 * π * x / N + endShift i)

/-- The grid on the boundary torus `i` with `N` steps to each turn. -/
def gridPoint (B : SeifertBlocks o α β a b) (N : ℕ) (i : Fin 3) (x : ℝ × ℝ) : M :=
  B.pants (2 * π * x.2 / N, gridCircle N i x.1)

/-- The slope of the solid torus at the end `i`. -/
def endSlope (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) (i : Fin 3) :
    Gauge.SeifertTorsion.Slope where
  α := α (endIndex i)
  β := β (endIndex i)
  a := a (endIndex i)
  b := b (endIndex i)
  det := B.det _
  β_pos := hβ _

/-- The solid torus at the end `i` in the coordinates of its grid. -/
def capPoint (B : SeifertBlocks o α β a b) (i : Fin 3) (x : ℝ × ℂ) : M :=
  B.torus (endIndex i) (x.1 + (α (endIndex i) : ℝ) * endShift i,
    x.2 * Complex.exp (((-((a (endIndex i) : ℝ) * endShift i) : ℝ) : ℂ) * Complex.I))

/-- The solid tori in the coordinates of the grids are continuous. -/
theorem continuous_capPoint (B : SeifertBlocks o α β a b) (i : Fin 3) :
    Continuous (B.capPoint i) :=
  (B.contMDiff_torus _).continuous.comp (by fun_prop)

/-- The grid in the coordinates of the solid torus. -/
theorem gridPoint_eq_capPoint (B : SeifertBlocks o α β a b) (N : ℕ) (i : Fin 3) (x : ℝ × ℝ) :
    B.gridPoint N i x = B.capPoint i
      (2 * π * ((α (endIndex i) : ℝ) * x.1 - (β (endIndex i) : ℝ) * x.2) / N,
        Complex.exp (((2 * π * ((b (endIndex i) : ℝ) * x.2 - (a (endIndex i) : ℝ) * x.1) / N : ℝ) :
          ℂ) * Complex.I)) := by
  have hdet : (α (endIndex i) : ℝ) * b (endIndex i) - β (endIndex i) * a (endIndex i) = 1 := by
    exact_mod_cast B.det _
  rw [gridPoint, gridCircle, capPoint, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have h := B.torus_exp (endIndex i) (2 * π * ((α (endIndex i) : ℝ) * x.1 -
      (β (endIndex i) : ℝ) * x.2) / N + (α (endIndex i) : ℝ) * endShift i) 0
    (2 * π * ((b (endIndex i) : ℝ) * x.2 - (a (endIndex i) : ℝ) * x.1) / N +
      -((a (endIndex i) : ℝ) * endShift i))
  rw [Complex.ofReal_zero, zero_add] at h
  rw [h]
  refine congrArg B.pants (Prod.ext ?_ (congrArg (ring (endIndex i) 0) ?_))
  · linear_combination -(2 * π * x.2 / N) * hdet
  · linear_combination -(2 * π * x.1 / N + endShift i) * hdet

end Manifold3.SeifertBlocks
