/-
Paths in star-convex sets.
-/
import Canon.Lemmas.Topology.SimplyConnectedCover
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths in star-convex sets

A star-convex subset of a real topological vector space is contractible, so two paths in it with
the same ends are homotopic.
-/

open Set Topology

/-- Two paths with the same ends in a star-convex set are homotopic in every larger set. -/
theorem StarConvex.homotopic_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {C X : Set E} {v : E} (hC : StarConvex ℝ v C)
    (hCX : C ⊆ X) {x y : X} {p q : Path x y} (hp : ∀ t, (p t).1 ∈ C) (hq : ∀ t, (q t).1 ∈ C) :
    p.Homotopic q := by
  have := hC.contractibleSpace ⟨_, hp 0⟩
  have h : IsSimplyConnected C := (inferInstance : SimplyConnectedSpace C)
  refine IsSimplyConnected.homotopic_of_mem (s := Subtype.val ⁻¹' C) ?_ p q hp hq
  rwa [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hCX]
