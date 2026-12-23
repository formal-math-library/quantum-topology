import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SphereBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Components

/-!
# Manifolds with π₁-injective boundary are sufficiently large

A parallel copy of a π₁-injective boundary is an incompressible surface without boundary.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A manifold whose boundary is non-empty, π₁-injective and without spheres is sufficiently
large, by a parallel copy of the boundary. -/
theorem isSufficientlyLarge_of_isPi1Injective_boundary (hor : IsOrientableManifold 3 M)
    (hb : (manifoldBoundary 3 M).Nonempty)
    (hsphere : ∀ x ∈ manifoldBoundary 3 M,
      IsEmpty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : IsPi1Injective (manifoldBoundary 3 M)) : IsSufficientlyLarge M := by
  have := hor.1.t2Space
  obtain ⟨push, hemb, hid, h2, hprop, hbd, -, -⟩ := exists_push (M := M)
  set S := push '' manifoldBoundary 3 M
  have hcomp : ∀ a ∈ manifoldBoundary 3 M, connectedComponentIn S (push a) =
      push '' connectedComponentIn (manifoldBoundary 3 M) a := fun a ha => by
    let e := hemb.homeomorphImage (manifoldBoundary 3 M)
    have h : e '' connectedComponent ⟨a, ha⟩ = connectedComponent (e ⟨a, ha⟩) := by
      rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
        e.image_connectedComponentIn (mem_univ _), image_univ, e.range_coe]
    rw [connectedComponentIn_eq_image (show push a ∈ S from ⟨a, ha, rfl⟩),
      connectedComponentIn_eq_image ha, image_image, show (⟨push a, _⟩ : S) = e ⟨a, ha⟩ from rfl,
      ← h, image_image]
    rfl
  have hpiece : ∀ x ∈ S, IsTwoSided (connectedComponentIn S x) ∧
      IsTopologicalManifoldWithBoundary 2 (connectedComponentIn S x) ∧
      manifoldBoundary 2 (connectedComponentIn S x) = ∅ := fun x hx => by
    have hC := hprop.isSurface
    have := hC.locallyPathConnectedSpace
    have hCS : connectedComponentIn S x ⊆ S := connectedComponentIn_subset _ _
    have hopen : IsOpen (Subtype.val ⁻¹' connectedComponentIn S x : Set S) := by
      rw [connectedComponentIn_eq_image hx, preimage_image_eq _ Subtype.val_injective]
      exact isOpen_connectedComponent
    have hi : IsOpenEmbedding (inclusion hCS) := ⟨.inclusion _, by rwa [range_inclusion]⟩
    exact ⟨h2.of_isOpen_preimage hCS hopen, hC.of_isOpenEmbedding hi,
      eq_empty_of_forall_notMem fun y hy =>
        (hbd.subset ((mem_manifoldBoundary_iff_of_isOpenEmbedding hi y).2 hy)).elim⟩
  refine ⟨hor.1, S, hb.image _, (isClosed_manifoldBoundary.isCompact.image push.continuous), h2,
    ⟨hprop, hinj.image_of_homotopic hemb hid, ?_, ?_, ?_⟩,
    .of_manifoldBoundary_eq_empty hprop hbd⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [hcomp a ha]
    exact ⟨fun φ => (hsphere a ha).false ((hemb.homeomorphImage _).trans φ)⟩
  · intro x hx
    exact (hpiece x hx).1.isEmpty_homeomorph_projectivePlane (hpiece x hx).2.1 hor
  · intro x hx ⟨φ⟩
    have hv : φ.symm ⟨EuclideanSpace.single 0 1, by simp⟩ ∈
        manifoldBoundary 2 (connectedComponentIn S x) :=
      (OpenPartialHomeomorph.mem_manifoldBoundary_iff φ.toOpenPartialHomeomorph (mem_univ _)).2
        (mem_manifoldBoundary_closedBall_iff.2 (by simp))
    exact ((hpiece x hx).2.2.subset hv).elim

end Canon
