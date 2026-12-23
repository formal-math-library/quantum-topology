/-
Cores of framed links which are standard at a crossing in a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.ChartFacts

/-!
# Cores which are standard at a crossing

Let `p : M → F` be a map from an oriented three-manifold with fibre charts
(`Skein.Fibred.IsFibreChart`).  A system of core curves is standard at a crossing of its shadows
in a fibre chart `φ` when the two branches through the crossing are, in `φ`, the two cores of the
standard crossing of the skein relation, run through at constant speeds, and nothing else of the
curves lies over a square about the crossing.  Every family of bands on such cores can then be
made the standard crossing in the cube of the chart, and the two smoothings of the crossing are
read in the same chart.

## Main definitions and results

* `Skein.Fibred.IsStandardCores`: the core system `c` is standard at a crossing in the fibre
  chart `φ`.
* `Skein.Fibred.IsFibreChart.isOrientedBall`: a fibre chart is an oriented coordinate ball.
* `Skein.Fibred.IsFibreChart.injective_mfderiv`: the differential of a fibre chart is injective.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The core system `c` is **standard at a crossing** in the fibre chart `φ` over the chart `e`
of the base: the curve `c i₁`, run through from the parameter `t₁` with speed `c₁`, is the upper
strand `x ↦ φ (x, 0, hill x)` of the standard crossing for `-4 ≤ x ≤ 4`; the curve `c i₂`, from
`t₂` with speed `c₂`, is the lower strand `y ↦ φ (0, y, -hill y)` for `-4 ≤ y ≤ 4`; and every
point of the curves whose shadow lies over the square `|x| ≤ 4`, `|y| ≤ 4` of the chart is a
point of one of these two strands. -/
structure IsStandardCores (o : Manifold.Orientation I M) (p : M → F) {n : ℕ}
    (c : Fin n → ℝ → M) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 3) → M) (i₁ i₂ : Fin n) (t₁ c₁ t₂ c₂ : ℝ) : Prop where
  /-- The chart is a fibre chart. -/
  chart : IsFibreChart o p e φ
  /-- The speed on the upper strand is not zero. -/
  speed_over : c₁ ≠ 0
  /-- The speed on the lower strand is not zero. -/
  speed_under : c₂ ≠ 0
  /-- The upper strand of the crossing is a piece of the curve `c i₁`. -/
  strand_over : ∀ x ∈ Icc (-4 : ℝ) 4, c i₁ (t₁ + c₁ * x) = φ !₂[x, 0, hill x]
  /-- The lower strand of the crossing is a piece of the curve `c i₂`. -/
  strand_under : ∀ y ∈ Icc (-4 : ℝ) 4, c i₂ (t₂ + c₂ * y) = φ !₂[0, y, -hill y]
  /-- The points of the curves over the square are the points of the two strands. -/
  column : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), |q 0| ≤ 4 → |q 1| ≤ 4 → p (c i s) = p (φ q) →
    (q 1 = 0 ∧ c i s = φ !₂[q 0, 0, hill (q 0)]) ∨ (q 0 = 0 ∧ c i s = φ !₂[0, q 1, -hill (q 1)])

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A fibre chart is an oriented coordinate ball. -/
theorem IsFibreChart.isOrientedBall (h : IsFibreChart o p e φ) : IsOrientedBall o φ :=
  ⟨h.contMDiff, h.preserves, h.injective.injOn⟩

/-- The differential of a fibre chart is injective. -/
theorem IsFibreChart.injective_mfderiv (h : IsFibreChart o p e φ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ q) := by
  obtain ⟨B, hB, -⟩ := h.preserves q
  intro v w hvw
  exact B.injective (by rw [hB, hB]; exact hvw)

end Skein.Fibred
