/-
Limits that are closed manifolds are diffeomorphic to the manifold.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Closed limits

In a convergence of pointed manifolds the limit `H` comes with smooth embeddings of an exhaustion
by open sets into the manifold `M`. If `H` is closed these are, from some index on, defined on
all of `H`, and an embedding of a closed manifold into a connected one of the same dimension is
onto.

* `Manifold.exists_diffeomorph_of_injective_immersion`: an injective immersion of a nonempty
  compact manifold into a connected manifold of the same dimension is a diffeomorphism.
* `Manifold.eventually_exists_diffeomorph_of_exhaustion`: so are the embeddings of an exhaustion
  of a closed manifold, from some index on.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Manifold

variable {n : ℕ} {H M : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- An injective immersion of a nonempty compact manifold without boundary into a connected
Hausdorff manifold without boundary of the same dimension is a diffeomorphism. -/
theorem exists_diffeomorph_of_injective_immersion [CompactSpace H] [Nonempty H] [T2Space M]
    [PreconnectedSpace M] {f : H → M} (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    ∃ Φ : H ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, ⇑Φ = f := by
  have hbij : ∀ x, Bijective (mfderiv (𝓡 n) (𝓡 n) f x) := fun x => by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) f x
    exact ⟨hd x, LinearMap.surjective_of_injective (f := L.toLinearMap) (hd x)⟩
  have hopen : IsOpen (range f) :=
    (isOpenMap_of_bijective_mfderiv (hf.of_le (by simp)) hbij).isOpen_range
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hsurj : Surjective f := fun y =>
    eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty f)) y
  exact exists_diffeomorph_of_bijective_mfderiv (by simp) hf ⟨hinj, hsurj⟩ hbij

/-- **A closed limit is diffeomorphic to the manifold.** Let open sets `U k` increase to the
nonempty compact manifold `H` and let `φ k` be injective immersions of them into the connected
manifold `M` of the same dimension. Then from some index on `φ k` is a diffeomorphism of `H`
onto `M`. -/
theorem eventually_exists_diffeomorph_of_exhaustion [CompactSpace H] [Nonempty H] [T2Space M]
    [PreconnectedSpace M] {U : ℕ → Set H} (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : ⋃ k, U k = univ) {φ : ℕ → H → M}
    (hsm : ∀ k, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (φ k) (U k)) (hinj : ∀ k, InjOn (φ k) (U k))
    (hd : ∀ k, ∀ x ∈ U k, Injective (mfderiv (𝓡 n) (𝓡 n) (φ k) x)) :
    ∀ᶠ k in atTop, U k = univ ∧ ∃ Φ : H ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, ⇑Φ = φ k := by
  obtain ⟨k₀, hk₀⟩ := isCompact_univ.elim_directed_cover U hU hcover.ge hmono.directed_le
  refine eventually_atTop.2 ⟨k₀, fun k hk => ?_⟩
  have huniv : U k = univ := eq_univ_of_univ_subset (hk₀.trans (hmono hk))
  refine ⟨huniv, exists_diffeomorph_of_injective_immersion ?_ ?_ fun x => ?_⟩
  · exact contMDiffOn_univ.1 (huniv ▸ hsm k)
  · exact injOn_univ.1 (huniv ▸ hinj k)
  · exact hd k x (huniv ▸ mem_univ x)

end Manifold
