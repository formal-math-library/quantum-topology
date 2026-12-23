/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.EdgeGluingDescent
import Canon.Lemmas.Surface.PuncturePush.Cone

/-!
# Pushing a glued surface off a point

Let `pr : S₀ → S` glue two boundary edges of the surface `S₀`, which is a compact surface `K`
minus a finite set `P` of points, and let `p` be one of these points.  The pushes of a box of
`S₀` at the puncture `p` (`Surface.PuncturePush.exists_isBox_of_puncture`,
`Surface.PuncturePush.implant`) fix all points near the boundary of `S₀`, so they descend to the
glued surface `S`.  This gives two smooth families of injective orientation-preserving
self-maps, of `S₀` and of `S`, compatible with `pr`, which start at the identity, fix the points
near the seam and the boundary, and end at maps that miss an interior point `q₀` of `S₀` and
its image in `S`.

## Main statements

* `Surface.IsEdgeGluing.exists_puncture_push`: the two families of pushes.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

universe u

namespace Surface.IsEdgeGluing

open PuncturePush

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- **Pushing a glued surface off a point.**  Let `pr : S₀ → S` glue the boundary edges `a` and
`b` of the surface `S₀`, let `S₀` be the surface `K` minus the finite set `P` through the
diffeomorphism `e`, and let `p` be a point of `P`.  Then there are a point `q₀` of `S₀`, an
interior point of `K` in the connected component of `p`, and two families of maps
`Ψ₀ t : S₀ → S₀` and `Ψ t : S → S`, smooth in the time and the point together, injective and
orientation preserving for `0 ≤ t ≤ 1`, with `pr ∘ Ψ₀ t = Ψ t ∘ pr`, which are the identity over
an open set `N` that contains the seam and the boundary of `S`, such that `Ψ 0` is the identity,
`Ψ₀ 1` misses `q₀` and `Ψ 1` misses `pr q₀`. -/
theorem exists_puncture_push (hpr : Surface.IsEdgeGluing o₀ o a b pr)
    {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (𝓡∂ 2) ∞ K] [T2Space K]
    {P : Set K} (hP : P.Finite) {U : Opens K} (hU : (U : Set K) = Pᶜ)
    (e : S₀ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U) {p : K} (hp : p ∈ P) :
    ∃ (q₀ : S₀) (Ψ₀ : ℝ → S₀ → S₀) (Ψ : ℝ → S → S) (N : Set S),
      (e q₀ : K) ∉ (𝓡∂ 2).boundary K ∧ (e q₀ : K) ∈ connectedComponent p ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S₀ => Ψ₀ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S => Ψ z.1 z.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (Ψ₀ t) ∧ o₀.Preserves o₀ (Ψ₀ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (Ψ t) ∧ o.Preserves o (Ψ t)) ∧
      IsOpen N ∧ pr '' a ⊆ N ∧ (𝓡∂ 2).boundary S ⊆ N ∧ (∀ t, ∀ x ∈ N, Ψ t x = x) ∧
      (∀ t z, pr z ∈ N → Ψ₀ t z = z) ∧ (∀ x, Ψ 0 x = x) ∧ (∀ z, Ψ₀ 1 z ≠ q₀) ∧
      (∀ x, Ψ 1 x ≠ pr q₀) ∧ ∀ t z, pr (Ψ₀ t z) = Ψ t (pr z) := by
  obtain ⟨W, c, g, hbox, hWint, hq₀int, hq₀conn⟩ := exists_isBox_of_puncture hP hU e hp
  have hq₀W : c (1 / 4, 0) ∈ W := hbox.mapsTo_param quarter_mem_rect
  have hCb : Disjoint (c '' core) ((𝓡∂ 2).boundary S₀) :=
    disjoint_left.2 fun z hz hb => hWint z (hbox.image_core_subset hz) hb
  obtain ⟨Ψ, N, hΨ, hΨinj, hΨpres, hN, haN, hbN, hΨN, hNC, hcomm⟩ :=
    hpr.exists_descent (F := implant W c g) hbox.contMDiff_implant hbox.isClosed hCb
      (fun t z hz => hbox.implant_of_notMem_core t hz)
      (fun t z hz => implant_of_notMem
        (fun hzW => hWint _ ((hbox.implant_mem_iff t).2 hzW) hz) t)
      hbox.implant_injective (hbox.preserves_implant o₀)
  refine ⟨c (1 / 4, 0), implant W c g, Ψ, N, hq₀int, hq₀conn, hbox.contMDiff_implant, hΨ,
    fun t _ => ⟨hbox.implant_injective t, hbox.preserves_implant o₀ t⟩,
    fun t _ => ⟨hΨinj t, hΨpres t⟩, hN, haN, hbN, hΨN,
    fun t z hz => hbox.implant_of_notMem_core t (hNC z hz), fun x => ?_, hbox.implant_one_ne,
    fun x hx => ?_, hcomm⟩
  · obtain ⟨z, rfl⟩ := hpr.isQuotientMap.surjective x
    rw [← hcomm, hbox.implant_zero]
  · obtain ⟨z, rfl⟩ := hpr.isQuotientMap.surjective x
    rw [← hcomm] at hx
    rcases hpr.eq_or_mem_of_eq hx with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact hbox.implant_one_ne z h
    · exact hWint _ hq₀W (hpr.symm.subset_boundary_left h)
    · exact hWint _ hq₀W (hpr.subset_boundary_left h)

end Surface.IsEdgeGluing
