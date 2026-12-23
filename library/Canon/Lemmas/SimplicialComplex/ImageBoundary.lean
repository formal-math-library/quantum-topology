/-
Images of combinatorial manifolds with boundary under injective linear maps.
-/
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Linear images of combinatorial manifolds with boundary

An injective linear map carries a combinatorial manifold with boundary to one of the same
dimension, and its boundary to the boundary of the image.

## Main results

* `Geometry.SimplicialComplex.boundary_imageOfInjOn`: the boundary of the image.
* `Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary.imageOfInjOn`: the image is a
  combinatorial manifold with boundary.
-/

open Set Function

namespace Geometry.SimplicialComplex

/-- The boundary of an injective linear image is the image of the boundary. -/
theorem boundary_imageOfInjOn {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [DecidableEq F] (K : SimplicialComplex ℝ E) (Φ : E →ₗ[ℝ] F)
    (hΦ : Injective Φ) (n : ℕ) :
    (K.imageOfInjOn Φ hΦ.injOn).boundary n = (K.boundary n).imageOfInjOn Φ hΦ.injOn := by
  classical
  have hsub : ∀ {s t : Finset E}, s.image Φ ⊆ t.image Φ ↔ s ⊆ t :=
    Finset.image_subset_image_iff hΦ
  have hcard : ∀ s : Finset E, (s.image Φ).card = s.card :=
    fun s => Finset.card_image_of_injective s hΦ
  refine SimplicialComplex.ext (Set.ext fun t => ⟨?_, ?_⟩)
  · rintro ⟨⟨t₀, ht₀, rfl⟩, _, ⟨u, hu, rfl⟩, htu, huc, _, ⟨⟨w, hw, rfl⟩, huw, hwc⟩, huniq⟩
    refine ⟨t₀, ⟨ht₀, u, hu, hsub.1 htu, by rwa [← hcard], w,
      ⟨hw, hsub.1 huw, by rwa [← hcard]⟩, fun y hy => Finset.image_injective hΦ
        (huniq _ ⟨⟨y, hy.1, rfl⟩, hsub.2 hy.2.1, by rw [hcard, hy.2.2]⟩)⟩, rfl⟩
  · rintro ⟨t₀, ⟨ht₀, u, hu, htu, huc, w, ⟨hw, huw, hwc⟩, huniq⟩, rfl⟩
    refine ⟨⟨t₀, ht₀, rfl⟩, _, ⟨u, hu, rfl⟩, hsub.2 htu, by rwa [hcard], _,
      ⟨⟨w, hw, rfl⟩, hsub.2 huw, by rwa [hcard]⟩, ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, huy, hyc⟩
    exact congrArg (Finset.image Φ) (huniq y ⟨hy, hsub.1 huy, by rwa [← hcard]⟩)

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [DecidableEq E] [DecidableEq F]

/-- The image of a combinatorial manifold with boundary under an injective linear map is a
combinatorial manifold with boundary of the same dimension. -/
theorem IsCombinatorialManifoldWithBoundary.imageOfInjOn {K : SimplicialComplex ℝ E} {n : ℕ}
    (hK : K.IsCombinatorialManifoldWithBoundary n) (J : E →ₗ[ℝ] F)
    (hJ : Function.Injective J) :
    (K.imageOfInjOn J hJ.injOn).IsCombinatorialManifoldWithBoundary n := by
  refine ⟨finite_faces_imageOfInjOn _ _ _ hK.1, fun w hw => ?_⟩
  obtain ⟨s, hs, hsw⟩ : ∃ s ∈ K.faces, s.image J = {w} := hw
  obtain ⟨v, rfl⟩ : ∃ v, s = {v} := by
    refine Finset.card_eq_one.1 ?_
    rw [← Finset.card_image_of_injective s hJ, hsw, Finset.card_singleton]
  obtain rfl : J v = w := by
    rw [Finset.image_singleton] at hsw
    exact Finset.singleton_injective hsw
  have hv := hK.2 v hs
  rw [link_imageOfInjOn K J hJ]
  cases n with
  | zero =>
    show ((K.link {v}).imageOfInjOn J hJ.injOn).faces = ∅
    have hv' : (K.link {v}).faces = ∅ := hv
    show (fun s : Finset E => s.image J) '' (K.link {v}).faces = ∅
    rw [hv', Set.image_empty]
  | succ m =>
    rcases (hv : (K.link {v}).IsCombinatorialSphere m ∨ (K.link {v}).IsCombinatorialBall m)
      with h | h
    · obtain ⟨e⟩ := h
      exact Or.inl (nonempty_plEquiv_imageOfInjOn (K.link {v}) J hJ e)
    · obtain ⟨e⟩ := h
      exact Or.inr (nonempty_plEquiv_imageOfInjOn (K.link {v}) J hJ e)

end Geometry.SimplicialComplex
