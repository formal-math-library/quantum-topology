import Canon.Lemmas.Port.Notions.Manifold.Aspherical
import Mathlib.Topology.Homotopy.Path

/-!
# Small paths in a space with a universal cover

A small open set lifts to the universal cover, so its paths with common ends are homotopic.

## Main results

* `Port.IsUniversalCover.exists_isOpen_paths_homotopic`
-/

noncomputable section

open Set Topology

namespace Port

variable {M : Type*} [TopologicalSpace M]

/-- In a space with a universal cover a point has an open neighbourhood in which paths with the
same ends are homotopic in the space. -/
theorem IsUniversalCover.exists_isOpen_paths_homotopic {E : Type*} [TopologicalSpace E]
    {p : E → M} (hp : IsUniversalCover p) (x : M) : ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ (a c : M) (η η' : Path a c), (∀ t, η t ∈ V) → (∀ t, η' t ∈ V) → η.Homotopic η' := by
  obtain ⟨e₀, rfl⟩ := hp.surjective x
  obtain ⟨φ, he, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph e₀
  subst hφ
  refine ⟨φ.target, φ.open_target, φ.map_source he, fun a c η η' hη hη' => ?_⟩
  have := hp.simplyConnectedSpace
  let lift : ∀ ξ : Path a c, (∀ t, ξ t ∈ φ.target) → Path (φ.symm a) (φ.symm c) := fun ξ hξ =>
    { toFun := fun t => φ.symm (ξ t)
      continuous_toFun := φ.continuousOn_symm.comp_continuous ξ.continuous hξ
      source' := by simp
      target' := by simp }
  have h := (SimplyConnectedSpace.paths_homotopic (lift η hη) (lift η' hη')).map
    ⟨φ, hp.isCoveringMap.continuous⟩
  have ha : φ (φ.symm a) = a := φ.right_inv (by simpa using hη 0)
  have hc : φ (φ.symm c) = c := φ.right_inv (by simpa using hη 1)
  have h := h.pathCast ha.symm hc.symm
  convert h using 1
  · ext t
    exact (φ.right_inv (hη t)).symm
  · ext t
    exact (φ.right_inv (hη' t)).symm

end Port
