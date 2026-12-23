import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Retractions obstruct bounding

If a set onto which a region retracts were the boundary of an embedded ball in that region, the
ball would retract onto its boundary sphere.
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- No embedded ball in a region has as boundary a set onto which the region retracts. -/
theorem image_sphere_ne_of_retraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : closedBall (0 : E) 1 → M} (hf : IsEmbedding f) {A S : Set M}
    (hfA : range f ⊆ A) {r : M → M} (hr : ContinuousOn r A) (hrS : MapsTo r A S)
    (hid : ∀ x ∈ S, r x = x) : f '' {p | ‖(p : E)‖ = 1} ≠ S := by
  intro hS
  have hmem : ∀ p, r (f p) ∈ f '' {p | ‖(p : E)‖ = 1} := fun p => by
    rw [hS]; exact hrS (hfA (mem_range_self p))
  have hrange : ∀ p, r (f p) ∈ range f := fun p => image_subset_range f _ (hmem p)
  have hg : Continuous fun p => hf.toHomeomorph.symm ⟨r (f p), hrange p⟩ :=
    hf.toHomeomorph.symm.continuous.comp
      ((hr.comp_continuous hf.continuous fun p => hfA (mem_range_self p)).subtype_mk _)
  have hval : ∀ q : closedBall (0 : E) 1, ∀ h, hf.toHomeomorph.symm ⟨f q, h⟩ = q := fun q h => by
    apply hf.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext rfl
  have hnorm : ∀ p, ‖((hf.toHomeomorph.symm ⟨r (f p), hrange p⟩ : closedBall (0 : E) 1) : E)‖
      = 1 := fun p => by
    obtain ⟨q, hq, hqe⟩ := hmem p
    rw [show (⟨r (f p), hrange p⟩ : range f) = ⟨f q, mem_range_self q⟩ from Subtype.ext hqe.symm,
      hval]
    exact hq
  obtain ⟨u, hu⟩ := exists_sphere_ne_of_continuous
    (⟨fun p => ⟨_, mem_sphere_zero_iff_norm.2 (hnorm p)⟩,
      (continuous_subtype_val.comp hg).subtype_mk _⟩ : C(closedBall (0 : E) 1, sphere (0 : E) 1))
  refine hu ?_
  have hfu : f ⟨u, sphere_subset_closedBall u.2⟩ ∈ S :=
    hS ▸ mem_image_of_mem f (by simp)
  simp only [ContinuousMap.coe_mk]
  rw [show (⟨r (f ⟨u, sphere_subset_closedBall u.2⟩), hrange _⟩ : range f) =
    ⟨f ⟨u, sphere_subset_closedBall u.2⟩, mem_range_self _⟩ from Subtype.ext (hid _ hfu), hval]

/-- A set onto which the whole space retracts bounds no ball. -/
theorem not_boundsBall_of_retraction {S : Set M} (r : C(M, M)) (hr : ∀ x, r x ∈ S)
    (hid : ∀ x ∈ S, r x = x) : ¬ BoundsBall S := fun ⟨_, hf, hS⟩ =>
  image_sphere_ne_of_retraction hf (subset_univ _) r.continuous.continuousOn (fun x _ => hr x)
    hid hS

/-- A set onto which a region retracts bounds no disc in that region. -/
theorem not_boundsDiscIn_of_retraction {A S : Set M} {r : M → M} (hr : ContinuousOn r A)
    (hrS : MapsTo r A S) (hid : ∀ x ∈ S, r x = x) : ¬ BoundsDiscIn A S := fun ⟨_, hf, hA, hS⟩ =>
  image_sphere_ne_of_retraction hf hA hr hrS hid hS

end Canon
