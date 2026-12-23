/-
The compactified space of configurations is a closure in a product of blow-ups.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Separation
import Canon.Lemmas.Manifold.CompactConfigurations.SmoothStructure

/-!
# The compactified space of configurations as a closure

Axelrod and Singer define the compactification `M[V]` of the space of configurations of distinct
points as its closure in the product of `M^V` with the real blow-ups of the diagonals of the powers
`M^A` for the sets `A ⊆ V` with at least two elements.  The compactified space glued from
coordinates near the strata is this closure, with the smooth structure of the product.

## Main definitions

* `Manifold.CompactConfigurations.toBlowUps`: the map to the product.

## Main results

* `Manifold.CompactConfigurations.isClosedEmbedding_toBlowUps`,
  `Manifold.CompactConfigurations.range_toBlowUps`: it is a closed embedding onto the closure.
* `Manifold.CompactConfigurations.contMDiff_iff_toBlowUps`: a map to the compactified space is
  smooth exactly when it is as a map to the product.
-/

open Set Filter Topology Jacobi.PointClusters
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold.CompactConfigurations

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {E' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*} [∀ A, NormedAddCommGroup (E' A)]
  [∀ A, NormedSpace ℝ (E' A)] {H' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*}
  [∀ A, TopologicalSpace (H' A)] {I' : ∀ A, ModelWithCorners ℝ (E' A) (H' A)}
  (B : ∀ A : {A : Finset (Fin m) // 2 ≤ A.card},
    RealBlowUp (ModelWithCorners.pi fun _ : ↥A.1 => 𝓡 3) (I' A) (𝓡 3) fun (p : M) (_ : ↥A.1) => p)

/-- The points of a configuration and their directions in the blow-ups of the diagonals. -/
def toBlowUps (c : CompactConfigurations m M) : (Fin m → M) × ∀ A, (B A).carrier :=
  (points c, fun A => toBlowUp (B A) A.2 c)

theorem continuous_toBlowUps : Continuous (toBlowUps B) :=
  isProperMap_points.continuous.prodMk
    (continuous_pi fun A => (contMDiff_toBlowUp (B A) A.2).continuous)

/-- **The compactified space of configurations is closed** in the product of the power of the
manifold with the real blow-ups of the diagonals. -/
theorem isClosedEmbedding_toBlowUps : IsClosedEmbedding (toBlowUps B) := by
  have ht := fun A => (B A).t2Space
  exact .of_continuous_injective_isClosedMap (continuous_toBlowUps B)
    (fun c c' h => eq_of_toBlowUp_eq B (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h)))
    (isProperMap_of_comp_of_t2 (continuous_toBlowUps B) continuous_fst
      isProperMap_points).isClosedMap

/-- **The compactified space of configurations is the closure** of the configurations of distinct
points in the product of the power of the manifold with the real blow-ups of the diagonals. -/
theorem range_toBlowUps : range (toBlowUps B) = closure {q | Function.Injective q.1 ∧
    ∀ A, (B A).blowDown (q.2 A) = fun i : ↥A.1 => q.1 i.1} := by
  refine (range_subset_iff.2 fun c => ?_).antisymm
    (closure_minimal ?_ (isClosedEmbedding_toBlowUps B).isClosed_range)
  · refine closure_mono (image_subset_iff.2 fun c hc => ?_) (image_closure_subset_closure_image
      (continuous_toBlowUps B) (mem_image_of_mem (toBlowUps B) (dense_injective c)))
    exact ⟨hc, fun A => blowDown_toBlowUp (B A) A.2 c⟩
  · rintro ⟨x, b⟩ ⟨hx, hb⟩
    obtain ⟨c, -, rfl, -⟩ := exists_lift hx
    have hc := fun A => blowDown_toBlowUp (B A) A.2 c
    exact ⟨c, Prod.ext rfl (funext fun A => (B A).bijOn_blowDown.injOn
      (fun h => notMem_range_diagonal A.2 hx (hc A ▸ h))
      (fun h => notMem_range_diagonal A.2 hx (hb A ▸ h)) ((hc A).trans (hb A).symm))⟩

/-- **The smooth structure of the compactified space** is that of the product: a map to this space
is smooth exactly when its points and their directions in the blow-ups are. -/
theorem contMDiff_iff_toBlowUps {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {L : Type*}
    [TopologicalSpace L] {J : ModelWithCorners ℝ D L} {N : Type*} [TopologicalSpace N]
    [ChartedSpace L N] {φ : N → CompactConfigurations m M} :
    ContMDiff J (configurationModel m) ∞ φ ↔
      (∀ i, ContMDiff J (𝓡 3) ∞ fun a => (toBlowUps B (φ a)).1 i) ∧
        ∀ A, ContMDiff J (I' A) ∞ fun a => (toBlowUps B (φ a)).2 A := by
  refine ⟨fun h => ⟨fun i => (contMDiff_points i).comp h, fun A =>
    (contMDiff_toBlowUp (B A) A.2).comp h⟩, fun h n => ?_⟩
  have hφ : Continuous φ := (isClosedEmbedding_toBlowUps B).isInducing.continuous_iff.2
    ((continuous_pi fun i => (h.1 i).continuous).prodMk (continuous_pi fun A => (h.2 A).continuous))
  exact contMDiffAt_of_toBlowUp B hφ.continuousAt (fun i => h.1 i n) fun A => h.2 A n

end Manifold.CompactConfigurations

end
