import Canon.Manifold3.GromovNorm.Proofs.SimplexBound
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Basic

/-!
# The volume of a straight tetrahedron

A straight simplex with four vertices in hyperbolic 3-space has volume at most `v₃`: the
coordinates of the forms of its points are non-negative combinations of those of its vertices, so
`Manifold3.GromovThurston.volume_hull_le_v3` applies.

## Main results

* `Manifold3.Straighten.exists_lorentzPoint_straightPoint`: straight simplices in the coordinates
  of Hermitian forms.
* `Manifold3.Straighten.volume_range_straightSimplex_le_v3`: the bound.
-/

open Set MeasureTheory Hyperbolic Hyperbolic.UpperHalfSpace Canon.UpperHalfSpace3

noncomputable section

namespace Manifold3.Straighten

/-- The linear change from the coordinates of the hyperboloid to the coordinates of Hermitian
forms. -/
def formLinear : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun X := ![X 0 + X 3, X 0 - X 3, X 1, X 2]
  map_add' X Y := by funext k; fin_cases k <;> simp <;> ring
  map_smul' c X := by funext k; fin_cases k <;> simp <;> ring

/-- The form of a point is the image of its point of the hyperboloid. -/
theorem lorentzPoint_toOther (p : Hyperbolic.UpperHalfSpace) :
    lorentzPoint (toOther p) = formLinear (toHyperboloid p) := by
  have hp := p.t_pos
  rw [lorentzPoint_eq]
  funext k
  fin_cases k <;> simp [formLinear, toHyperboloid, Complex.normSq_apply] <;> field_simp <;> ring

variable {ι : Type*} [Fintype ι]

/-- The form of a point of a straight simplex is a non-negative combination of the forms of the
vertices. -/
theorem exists_lorentzPoint_straightPoint (v : ι → Hyperbolic.UpperHalfSpace)
    (w : stdSimplex ℝ ι) :
    ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧
      lorentzPoint (toOther (straightPoint v w)) = ∑ i, t i • lorentzPoint (toOther (v i)) := by
  have hX := weightedSum_mem_futureCone v w
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 ≤ r ∧
      toHyperboloid (straightPoint v w) = r • weightedSum v w :=
    ⟨_, inv_nonneg.2 (Real.sqrt_nonneg _), toHyperboloid_rayPoint hX⟩
  refine ⟨fun i => r * w i, fun i => mul_nonneg hr (stdSimplex.zero_le w i), ?_⟩
  rw [lorentzPoint_toOther, hr']
  simp [weightedSum, lorentzPoint_toOther, Finset.smul_sum, smul_smul]

/-- The points of a straight simplex form a compact set. -/
theorem isCompact_range_straightSimplex (v : ι → Hyperbolic.UpperHalfSpace) :
    IsCompact (range (straightSimplex v)) :=
  isCompact_range (straightSimplex v).continuous

/-- The points of a straight simplex form a measurable set. -/
theorem measurableSet_range_straightSimplex (v : ι → Hyperbolic.UpperHalfSpace) :
    MeasurableSet (range (straightSimplex v)) :=
  (isCompact_range_straightSimplex v).isClosed.measurableSet

/-- A straight tetrahedron has volume at most `v₃`. -/
theorem volume_range_straightSimplex_le_v3 (v : Fin 4 → Hyperbolic.UpperHalfSpace) :
    volume (range (straightSimplex v)) ≤ ENNReal.ofReal Hyperbolic.v3 := by
  refine GromovThurston.volume_hull_le_v3 (w := fun k => lorentzPoint (toOther (v k)))
    (fun k => (lorentzPoint_mem _).1) (measurableSet_range_straightSimplex v) ?_
  rintro _ ⟨w, rfl⟩
  exact exists_lorentzPoint_straightPoint v w

end Manifold3.Straighten
