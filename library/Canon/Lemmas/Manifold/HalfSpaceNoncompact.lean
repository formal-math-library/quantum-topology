/-
The model half-space `ℝⁿ × [0, ∞)` is not compact.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The model half-space is not compact

The model space `ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)`, the half-space
`ℝⁿ × [0, ∞)`, is not compact (`EuclideanHalfSpace.not_compactSpace_modelProd`): the coordinate
of its half-line factor is continuous and unbounded.
-/

namespace EuclideanHalfSpace

/-- The coordinate of the half-line factor of the model half-space `ℝⁿ × [0, ∞)` is
continuous. -/
theorem continuous_coord_modelProd (n : ℕ) :
    Continuous fun x : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1) =>
      x.2.1 (0 : Fin 1) :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_subtype_val.comp continuous_snd)

/-- The model half-space `ℝⁿ × [0, ∞)` is not compact: its last coordinate is unbounded. -/
theorem not_compactSpace_modelProd (n : ℕ) :
    ¬ CompactSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) := by
  intro h
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_coord_modelProd n)).bddAbove
  have h0 : (0 : ℝ) ≤ (EuclideanSpace.single (0 : Fin 1) (max C 0 + 1) :
      EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [PiLp.single_eq_same]
    positivity
  have h1 := hC ⟨(((0 : EuclideanSpace ℝ (Fin n)),
    (⟨EuclideanSpace.single (0 : Fin 1) (max C 0 + 1), h0⟩ : EuclideanHalfSpace 1)) :
      ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)), rfl⟩
  have h2 : max C 0 + 1 ≤ C := by
    have h3 : (EuclideanSpace.single (0 : Fin 1) (max C 0 + 1) : EuclideanSpace ℝ (Fin 1)) 0 ≤ C :=
      h1
    rwa [PiLp.single_eq_same] at h3
  linarith [le_max_left C 0]

end EuclideanHalfSpace
