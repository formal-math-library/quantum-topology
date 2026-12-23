import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SmoothBall
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Sides of regular levels

The side `0 ≤ h` of a smooth function, with regular, connected zero level; the property that
smooth spheres in an open set bound smooth balls there; and germs along the zero levels of
diffeomorphisms that respect the sides.

## Main definitions

* `Canon.Chartwise.IsRegularSide`, `Canon.Chartwise.SpheresBoundBalls`,
  `Canon.Chartwise.IsSideGerm`
-/

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']

/-- The set `0 ≤ h` of a smooth function is compact and connected, and its edge `h = 0` is a
regular connected level. -/
structure IsRegularSide (h : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  regular : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0
  isCompact : IsCompact {x | 0 ≤ h x}
  isConnected_zeros : IsConnected {x | h x = 0}
  isConnected : IsConnected {x | 0 ≤ h x}

/-- Every sphere in the set that is a regular zero set of a smooth function on an open set bounds a
smooth ball in the set. -/
def SpheresBoundBalls (O : Set N) : Prop :=
  ∀ (U : Set N) (f : N → ℝ), IsOpen U → ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U →
    (∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) → {x | x ∈ U ∧ f x = 0} ⊆ O →
    Nonempty ({x | x ∈ U ∧ f x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    BoundsSmoothBallIn O {x | x ∈ U ∧ f x = 0}

/-- A diffeomorphism of open sets carries the level `h = 0` onto the level `h' = 0` and keeps the
sides. -/
structure IsSideGerm (h : N → ℝ) (h' : N' → ℝ) (φ : OpenPartialHomeomorph N N') : Prop where
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target
  subset_source : {x | h x = 0} ⊆ φ.source
  image_eq : φ '' {x | h x = 0} = {y | h' y = 0}
  pos_iff : ∀ x ∈ φ.source, 0 < h' (φ x) ↔ 0 < h x

/-- A side germ matches the zeros on its whole source. -/
theorem IsSideGerm.eq_zero_iff {h : N → ℝ} {h' : N' → ℝ} {φ : OpenPartialHomeomorph N N'}
    (hφ : IsSideGerm h h' φ) {x : N} (hx : x ∈ φ.source) : h' (φ x) = 0 ↔ h x = 0 := by
  constructor
  · intro hy
    obtain ⟨z, hz, hzx⟩ := hφ.image_eq.superset hy
    exact φ.injOn (hφ.subset_source hz) hx hzx ▸ hz
  · exact fun hx0 => hφ.image_eq.subset (mem_image_of_mem _ hx0)

/-- A side germ read backwards is a side germ. -/
theorem IsSideGerm.symm {h : N → ℝ} {h' : N' → ℝ} {φ : OpenPartialHomeomorph N N'}
    (hφ : IsSideGerm h h' φ) : IsSideGerm h' h φ.symm where
  contMDiffOn := hφ.contMDiffOn_symm
  contMDiffOn_symm := hφ.contMDiffOn
  subset_source := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hφ.image_eq.superset hy
    exact φ.map_source (hφ.subset_source hx)
  image_eq := by
    rw [← hφ.image_eq]
    exact φ.symm_image_image_of_subset_source hφ.subset_source
  pos_iff := fun y hy => by
    have := hφ.pos_iff _ (φ.map_target hy)
    rw [φ.right_inv hy] at this
    exact this.symm

end Canon.Chartwise
