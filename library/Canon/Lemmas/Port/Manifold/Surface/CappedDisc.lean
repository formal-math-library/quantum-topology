import Canon.Lemmas.Port.Manifold.Circle.Power
import Canon.Lemmas.Port.Manifold.Interior.Connected
import Canon.Lemmas.Port.Manifold.Surface.Capped
import Canon.Lemmas.Port.Topology.Plane.JordanSchoenflies
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A simply connected surface which caps to a sphere is a disc

If the capped surface of a simply connected surface with boundary is a 2-sphere, then there is
only one boundary circle, as a second one would give a map to the circle without a lift, and the
surface is the closed disc which that circle bounds, by the Jordan–Schoenflies theorem.
-/

noncomputable section

open Set Function Filter Topology Metric

namespace Port

/-- A space homeomorphic to the 2-sphere less one of its points is a plane. -/
theorem exists_plane_of_homeomorph_sphere {P : Type*} [TopologicalSpace P]
    (φ : P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (a : P) :
    ∃ (ψ : P → ℂ) (χ : C(ℂ, P)), ContinuousOn ψ {a}ᶜ ∧ (∀ w, χ w ≠ a ∧ ψ (χ w) = w) ∧
      ∀ p, p ≠ a → χ (ψ p) = p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let σ := stereographic' 2 (φ a)
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hsrc : σ.source = {φ a}ᶜ := stereographic'_source _
  have htgt : σ.target = univ := stereographic'_target _
  have hmem : ∀ {p}, p ≠ a → φ p ∈ σ.source := fun hp => hsrc ▸ fun h => hp (φ.injective h)
  refine ⟨fun p => e.symm (σ (φ p)), ⟨fun w => φ.symm (σ.symm (e w)),
    φ.symm.continuous.comp ((continuousOn_univ.1 (htgt ▸ σ.continuousOn_symm)).comp e.continuous)⟩,
    e.symm.continuous.comp_continuousOn (σ.continuousOn.comp φ.continuous.continuousOn
      fun p hp => hmem hp), fun w => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · intro hw
    have h1 : σ.symm (e w) ∈ σ.source := σ.map_target (htgt ▸ mem_univ _)
    rw [hsrc] at h1
    exact h1 (by simpa using congrArg φ hw)
  · simp [σ.right_inv (show e w ∈ σ.target from htgt ▸ mem_univ _)]
  · simp [σ.left_inv (hmem hp)]

namespace CircleBoundary

variable {S : Type*} [TopologicalSpace S] {κ : Type*} [Fintype κ] [CompactSpace S]
  (B : CircleBoundary S κ)

/-- The tip of the cone on the `i`-th circle. -/
def apex (i : κ) : B.cappedSet := B.cap i ⟨0, by simp⟩

/-- A tip is off the surface. -/
lemma inclusion_ne_apex (i : κ) (x : S) : B.inclusion x ≠ B.apex i := fun h => by
  simpa using (B.capPoint_eq_surfacePoint (congrArg Subtype.val h).symm).1

/-- A tip is off the other caps. -/
lemma apex_ne_cap {i j : κ} (hij : i ≠ j) (d : closedBall (0 : ℂ) 1) : B.cap i d ≠ B.apex j :=
  fun h => hij (B.capPoint_inj (by simp) (congrArg Subtype.val h).symm).1.symm

end CircleBoundary

end Port
