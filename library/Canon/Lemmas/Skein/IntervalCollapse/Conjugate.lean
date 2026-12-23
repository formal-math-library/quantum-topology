/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.IntervalCollapse.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Motions fixed on the boundary carried along a collapse

A continuous family of injections of the surface which fixes the boundary descends along the last
map of a collapse: the marked set is fixed, so nothing is torn where the collapse glues.

## Main results

* `Skein.IsIntervalCollapse.exists_conjugate`: the family on the collapsed surface.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.IsIntervalCollapse

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {P P₀ : Set S} {Φ : ℝ → S → S}

/-- A continuous family of injections fixed on the boundary is carried by the last map of a
collapse to a continuous family which fixes the points and keeps their complement. -/
theorem exists_conjugate (h : IsIntervalCollapse o P P₀ Φ) {τ : ℝ → S → S}
    (hc : Continuous fun q : ℝ × S => τ q.1 q.2)
    (hfix : ∀ u, ∀ x ∈ (𝓡∂ 2).boundary S, τ u x = x) (hinj : ∀ u, Injective (τ u)) :
    ∃ G : ℝ → S → S, Continuous (fun q : ℝ × S => G q.1 q.2) ∧
      (∀ u x, G u (Φ 1 x) = Φ 1 (τ u x)) ∧ (∀ u, ∀ p ∈ P₀, G u p = p) ∧
      ∀ u, ∀ y ∉ P₀, G u y ∉ P₀ := by
  have hΦ : Continuous (Φ 1) := (h.contMDiff_left 1).continuous
  have hP : ∀ u, ∀ x ∈ P, τ u x = x := fun u x hx => hfix u x (h.subset_boundary hx)
  have hsurj : Surjective (Φ 1) := fun y => by
    by_cases hy : y ∈ P₀
    · exact ⟨y, h.map_eq_self 1 y hy⟩
    · obtain ⟨x, -, hx⟩ := h.bijOn.surjOn hy
      exact ⟨x, hx⟩
  have hτP : ∀ u, ∀ x ∉ P, τ u x ∉ P := fun u x hx hm =>
    hx (hinj u (hP u _ hm) ▸ hm)
  have hfac : FactorsThrough (fun q : ℝ × S => Φ 1 (τ q.1 q.2)) (Prod.map id (Φ 1)) := by
    rintro ⟨u, x⟩ ⟨u', x'⟩ e
    obtain ⟨rfl, hx⟩ := Prod.mk.inj e
    by_cases h₁ : x ∈ P
    · by_cases h₂ : x' ∈ P
      · simpa [hP u x h₁, hP u x' h₂] using hx
      · exact absurd (hx ▸ h.map_one_mem x h₁) (h.bijOn.mapsTo h₂)
    · by_cases h₂ : x' ∈ P
      · exact absurd (hx.symm ▸ h.map_one_mem x' h₂) (h.bijOn.mapsTo h₁)
      · simp [h.injOn 1 h₁ h₂ hx]
  set f : C(ℝ × S, ℝ × S) := ⟨Prod.map id (Φ 1), continuous_id.prodMap hΦ⟩
  have hq : Topology.IsQuotientMap f :=
    (isProperMap_id.prodMap hΦ.isProperMap).isClosedMap.isQuotientMap
      (continuous_id.prodMap hΦ) (surjective_id.prodMap hsurj)
  set g : C(ℝ × S, S) := ⟨fun q => Φ 1 (τ q.1 q.2), hΦ.comp hc⟩
  set G : C(ℝ × S, S) := Topology.IsQuotientMap.lift hq g hfac
  have hG : ∀ u x, G (u, Φ 1 x) = Φ 1 (τ u x) := fun u x =>
    DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp hq g hfac) (u, x)
  refine ⟨fun u y => G (u, y), G.continuous, hG, fun u p hp => ?_, fun u y hy => ?_⟩
  · have e := hG u p
    rwa [hP u p (h.subset hp), h.map_eq_self 1 p hp] at e
  · obtain ⟨x, hx, rfl⟩ := h.bijOn.surjOn hy
    show G (u, Φ 1 x) ∉ P₀
    rw [hG]
    exact h.bijOn.mapsTo (hτP u x hx)

end Skein.IsIntervalCollapse
