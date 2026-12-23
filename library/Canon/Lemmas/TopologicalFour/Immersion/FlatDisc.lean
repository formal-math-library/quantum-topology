/-
The flat disc in `D² × ℝ²` and the tube around its boundary twisted once.
-/
import Canon.TopologicalFour.Immersion.ClosedDisc
import Canon.Lemmas.TopologicalFour.Immersion.OverFourHalfSpace
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The flat disc

The product `D² × ℝ²`, charted over the half-space of dimension four, with its flat disc `D² × 0`,
the map `(x, v) ↦ (x, x v)`, which twists the tube around the boundary circle once, the identity
shifted along the fibre, and the identity pushed into the interior off the core.
-/

open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.FlatDisc

/-- The flat model `D² × ℝ²`, a 4-manifold with boundary `S¹ × ℝ²`. -/
abbrev Flat : Type := OverFourHalfSpace (ClosedDisc × EuclideanSpace ℝ (Fin 2))

/-- The identity, as a parametrisation of the flat model. -/
def param : (ClosedDisc × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮(𝓡∂ 2).prod (𝓡 2), 𝓡∂ 4⟯ Flat :=
  OverFourHalfSpace.diffeomorph (ClosedDisc × EuclideanSpace ℝ (Fin 2))

/-- The flat disc. -/
def core (x : ClosedDisc) : Flat := param (x, 0)

theorem isBoundaryPoint_param (p : ClosedDisc × EuclideanSpace ℝ (Fin 2)) :
    (𝓡∂ 4).IsBoundaryPoint (param p) ↔ (𝓡∂ 2).IsBoundaryPoint p.1 := by
  refine (OverFourHalfSpace.isBoundaryPoint_diffeomorph_iff _ p).trans ?_
  change p ∈ ((𝓡∂ 2).prod (𝓡 2)).boundary _ ↔ p.1 ∈ (𝓡∂ 2).boundary ClosedDisc
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨fun hp => hp.1, fun hp => ⟨hp, trivial⟩⟩

/-- The identification of `ℝ²` with `ℂ`. -/
def toC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The tube twisted once along the boundary. -/
def twisted (p : ClosedDisc × EuclideanSpace ℝ (Fin 2)) : Flat :=
  param (p.1, toC.symm (p.1.val * toC p.2))

/-- A nonzero vector of the fibre. -/
def shift : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The identity shifted along the fibre. -/
def shifted (p : ClosedDisc × EuclideanSpace ℝ (Fin 2)) : Flat :=
  param (p.1, p.2 + shift)

/-- The factor by which the tube is pushed into the interior. -/
def pushFactor (v : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - min ‖v‖ 1 / 2

theorem pushFactor_mem_Icc (v : EuclideanSpace ℝ (Fin 2)) :
    pushFactor v ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have h0 : 0 ≤ min ‖v‖ 1 := le_min (norm_nonneg v) zero_le_one
  have h1 := min_le_right ‖v‖ 1
  constructor <;> rw [pushFactor] <;> linarith

/-- The identity pushed into the interior off the core. -/
def pushedIn (p : ClosedDisc × EuclideanSpace ℝ (Fin 2)) : Flat :=
  param (ClosedDisc.mk (pushFactor p.2 * p.1.val) (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (by linarith [(pushFactor_mem_Icc p.2).1])]
    exact mul_le_one₀ (pushFactor_mem_Icc p.2).2 (norm_nonneg _) p.1.norm_val_le), p.2)

/-- The boundary circle of the disc is compact. -/
instance compactSpace_boundary :
    CompactSpace {x : ClosedDisc // (𝓡∂ 2).IsBoundaryPoint x} := by
  have h : IsClosed {x : ClosedDisc | (𝓡∂ 2).IsBoundaryPoint x} := by
    simp_rw [ClosedDisc.isBoundaryPoint_iff]
    exact isClosed_eq ClosedDisc.continuous_val.norm continuous_const
  exact isCompact_iff_compactSpace.1 h.isCompact

end TopologicalFour.FlatDisc

end
