/-
A topologically fibred class is smoothly fibred.
-/
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.Surface.EulerType
import Canon.Manifold3.Fibration.Proofs.SmoothBundle
import Canon.Manifold3.FibersOverCircle
import Canon.Manifold3.SmoothlyFibred

/-!
# Topologically fibred classes are smoothly fibred

A component of the fibre of a bundle over the circle with bordered surfaces as fibres is a
standard bordered surface, which has a smooth model; so the bundle is homotopic to a smooth one.

Route: the smoothing of bundles over the circle with a smooth model of a fibre component.

## Main result

* `Manifold3.isSmoothlyFibred_of_fibersOverCircle`
-/

open Set Bundle Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **A topologically fibred class is smoothly fibred.** -/
theorem isSmoothlyFibred_of_fibersOverCircle {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : FibersOverCircle φ) : IsSmoothlyFibred φ := by
  obtain ⟨f, hf, hfib, hclass⟩ := hφ
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) N
  obtain ⟨T, hT⟩ := hf (f x₀)
  have : LocallyConnectedSpace ↥(f ⁻¹' {f x₀}) := T.locallyConnectedSpace_fiber hT
  have : CompactSpace ↥(f ⁻¹' {f x₀}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage f.continuous).isCompact
  let y₀ : ↥(f ⁻¹' {f x₀}) := ⟨x₀, rfl⟩
  -- the component is a standard surface
  obtain ⟨k, C, hCo, hCd, hCu, hCt⟩ := hfib (f x₀)
  obtain ⟨j, hj⟩ : ∃ j, y₀ ∈ C j := mem_iUnion.1 (hCu.symm.subset (mem_univ y₀))
  obtain ⟨g, n, hgn⟩ := hCt j
  have hcomp : connectedComponent y₀ = C j := by
    have := hgn.connectedSpace
    refine Subset.antisymm (IsClopen.connectedComponent_subset ⟨⟨?_⟩, hCo j⟩ hj)
      ((isConnected_iff_connectedSpace.2 this).isPreconnected.subset_connectedComponent hj)
    rw [show (C j)ᶜ = ⋃ i, ⋃ (_ : i ≠ j), C i from Set.ext fun y => by
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      refine ⟨fun hy => ?_, fun ⟨i, hi, hy⟩ hy' => (hCd hi).le_bot ⟨hy, hy'⟩⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hCu.symm.subset (mem_univ y))
      exact ⟨i, fun h' => hy (h' ▸ hi), hi⟩]
    exact isOpen_iUnion fun i => isOpen_iUnion fun _ => hCo i
  obtain ⟨W, hWc, hWg⟩ := Surface.exists_bordism_tensorPow_genus g n
  obtain ⟨w₀⟩ : Nonempty W.carrier := inferInstance
  have hW : Surface.IsOfType W.carrier g n 0 := by
    have h0 : Fintype.card (ConnectedComponents (BordismB.ClosedOrientedManifold.empty 1).carrier)
        = 0 := BordismB.card_circles_unit
    have h1 := BordismB.isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk w₀)
    rwa [hWg, h0, BordismB.card_circles_tensorPow_circle, Nat.zero_add] at h1
  obtain ⟨ε⟩ := Surface.nonempty_homeomorph_of_isOfType hgn hW
  obtain ⟨p, hp, hpf, -⟩ := exists_isSmoothSurfaceBundle_homotopic f hf x₀
    ((Homeomorph.setCongr hcomp).trans ε)
  exact ⟨p, hp, fun γ => by rw [Circle.windingNumber_eq_of_homotopic_maps hpf γ, hclass γ]⟩

end Manifold3
