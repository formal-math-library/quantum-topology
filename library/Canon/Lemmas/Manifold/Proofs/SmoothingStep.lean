/-
Smoothing a homeomorphism on a compact set, in dimension at most three.
-/
import Canon.Lemmas.Manifold.LineSmoothingStep
import Canon.Lemmas.Surface.OpenSmoothing
import Canon.Lemmas.Topology.ProductIsotopy
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs.Isotopy

/-!
# Smoothing homeomorphisms on compact sets

A homeomorphism of smooth manifolds of dimension at most three that is a local diffeomorphism at the
points of a closed set becomes one at the points of a compact set as well, after an isotopy with
compact support near the compact set.

## Main result

* `Manifold.exists_isotopy_isLocalDiffeomorphAt`
-/

open Set Function DecompositionSpace
open scoped Manifold ContDiff

namespace Manifold

/-- **Smoothing on a compact set.**  A homeomorphism of smooth manifolds of dimension at most three
that is a local diffeomorphism at the points of a closed set becomes one at the points of a compact
set as well, after an isotopy with compact support in a given neighbourhood of the compact set. -/
theorem exists_isotopy_isLocalDiffeomorphAt {j : ℕ} (hj : j ≤ 3) {M N : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin j)) M] [IsManifold (𝓡 j) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin j)) N] [IsManifold (𝓡 j) ∞ N]
    (G : M ≃ₜ N) {P R U : Set M} (hP : IsClosed P)
    (hPr : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ G x) (hR : IsCompact R) (hU : IsOpen U)
    (hRU : R ⊆ U) :
    ∃ (C : Set M) (Φ : SupportedIsotopy M C), IsCompact C ∧ C ⊆ U ∧
      ∀ x ∈ P ∪ R, IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ (G ∘ Φ.slice 1) x := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · have : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
    have : DiscreteTopology N := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) N
    let g : M ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ N := ⟨G.toEquiv, contMDiff_of_discreteTopology,
      contMDiff_of_discreteTopology⟩
    exact ⟨∅, .refl, isCompact_empty, empty_subset _, fun x _ => g.isLocalDiffeomorph x⟩
  · exact exists_isotopy_isLocalDiffeomorphAt_of_line G hPr hR hU hRU
  · have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 2)
    obtain ⟨V, hV, hRV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hR hU hRU
    obtain ⟨T, hT, hTr⟩ := Surface.exists_isMotionIn_isLocalDiffeomorphAt G hP hPr hR hV hRV
    obtain ⟨Φ, hΦ⟩ := exists_supportedIsotopy_of_isCompact hVc hT.continuous hT.bijective hT.zero
      fun t x hx => hT.off t x fun h => hx (subset_closure h)
    have h1 : ⇑(Φ.slice 1) = T 1 := funext (hΦ 1)
    exact ⟨_, Φ, hVc, hVU, h1 ▸ hTr⟩
  · obtain ⟨C, Φ, hC, hCU, -, h⟩ :=
      Manifold3.SmoothUniqueness.exists_isotopy_regular_on_compact G hP hPr hR hU hRU
    exact ⟨C, Φ, hC, hCU, h⟩

end Manifold
