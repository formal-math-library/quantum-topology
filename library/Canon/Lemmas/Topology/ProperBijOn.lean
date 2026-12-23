/-
Proper local homeomorphisms between connected sets are bijective if they take one value once.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff

/-!
# Proper local homeomorphisms with one sheet

Let a map between Hausdorff spaces be a local homeomorphism at the points of a connected open set
`U`, and proper as a map from `U` to a connected set `V`.  Then it is a finite covering.  If it
takes one of its values once, then it is a bijection of `U` with `V`.

## Main results

* `Topology.surjOn_of_tendsto_ultrafilter`: such a map is onto `V`.
* `Topology.bijOn_of_tendsto_ultrafilter`: if it takes one value once, then it is bijective.
-/

open Filter Set

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} {U : Set X}
  {V : Set Y} {x₀ : X}

/-- **Proper open maps** from an open set to a connected set are onto. -/
theorem surjOn_of_tendsto_ultrafilter (hU : IsOpen U) (hV : IsPreconnected V) (hf : MapsTo f U V)
    (hmap : ∀ x ∈ U, map f (𝓝 x) = 𝓝 (f x))
    (hprop : ∀ F : Ultrafilter X, U ∈ F → ∀ y ∈ V, Tendsto f F (𝓝 y) → ∃ x ∈ U, ↑F ≤ 𝓝 x)
    (hx₀ : x₀ ∈ U) : SurjOn f U V := by
  refine hV.subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 ?_)
    ⟨f x₀, hf hx₀, x₀, hx₀, rfl⟩ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hmap x hx]
    exact image_mem_map (hU.mem_nhds hx)
  · rintro y ⟨hy, hyV⟩
    obtain ⟨G, hGU, hG⟩ := mem_closure_iff_ultrafilter.1 hy
    have h2 := Ultrafilter.ofComapInfPrincipal_eq_of_map hGU
    have h3 : Tendsto f (Ultrafilter.ofComapInfPrincipal hGU) (𝓝 y) := by
      rw [Tendsto, ← Ultrafilter.coe_map, h2]
      exact hG
    obtain ⟨x, hx, hFx⟩ := hprop _ (Ultrafilter.ofComapInfPrincipal_mem hGU) y hyV h3
    exact ⟨x, hx, tendsto_nhds_unique ((hmap x hx).le.trans' (map_mono hFx)) h3⟩

/-- **Proper local homeomorphisms** between connected sets that take one value once are
bijective. -/
theorem bijOn_of_tendsto_ultrafilter [T2Space X] (hU : IsOpen U) (hUc : IsPreconnected U)
    (hV : IsPreconnected V) (hf : MapsTo f U V) (hmap : ∀ x ∈ U, map f (𝓝 x) = 𝓝 (f x))
    (hinj : ∀ x ∈ U, ∃ N ∈ 𝓝 x, InjOn f N)
    (hprop : ∀ F : Ultrafilter X, U ∈ F → ∀ y ∈ V, Tendsto f F (𝓝 y) → ∃ x ∈ U, ↑F ≤ 𝓝 x)
    (hx₀ : x₀ ∈ U) (h₀ : ∀ x ∈ U, f x = f x₀ → x = x₀) : BijOn f U V := by
  have hc (x) (hx : x ∈ U) : Tendsto f (𝓝 x) (𝓝 (f x)) := (hmap x hx).le
  refine ⟨hf, ?_, surjOn_of_tendsto_ultrafilter hU hV hf hmap hprop hx₀⟩
  -- the points at which the map takes its value more than once
  set B := {x ∈ U | ∃ x' ∈ U, x' ≠ x ∧ f x' = f x}
  by_contra h
  obtain ⟨x, hx, x', hx', hxx, hne⟩ : ∃ x ∈ U, ∃ x' ∈ U, f x = f x' ∧ x ≠ x' := by
    simpa [InjOn] using h
  have h1 : U ⊆ B := by
    refine hUc.subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 ?_)
      ⟨x, hx, hx, x', hx', hne.symm, hxx.symm⟩ ?_
    · rintro y ⟨hy, y', hy', hne, he⟩
      obtain ⟨N, N', hN, hN', hyN, hyN', hd⟩ := t2_separation hne.symm
      have h2 : f '' (N' ∩ U) ∈ 𝓝 (f y) := by
        rw [← he, ← hmap y' hy']
        exact image_mem_map ((hN'.inter hU).mem_nhds ⟨hyN', hy'⟩)
      filter_upwards [hc y hy h2, (hN.inter hU).mem_nhds ⟨hyN, hy⟩] with z ⟨z', hz', he⟩ hz
      exact ⟨hz.2, z', hz'.2, fun h => hd.ne_of_mem hz.1 hz'.1 h.symm, he⟩
    · rintro y ⟨hy, hyU⟩
      obtain ⟨F, hFB, hF⟩ := mem_closure_iff_ultrafilter.1 hy
      choose! p hpU hpne hp using fun x (hx : x ∈ B) => hx.2
      have h2 : Tendsto f F (𝓝 (f y)) := (hc y hyU).mono_left hF
      have h3 : Tendsto f (F.map p) (𝓝 (f y)) := by
        rw [Ultrafilter.coe_map, tendsto_map'_iff]
        exact h2.congr' (mem_of_superset hFB fun x hx => (hp x hx).symm)
      obtain ⟨y', hy', hFy'⟩ := hprop (F.map p) (mem_of_superset (x := B) hFB hpU :)
        (f y) (hf hyU) h3
      have h4 : f y' = f y := tendsto_nhds_unique ((hc y' hy').mono_left hFy') h3
      refine ⟨hyU, y', hy', fun h => ?_, h4⟩
      obtain ⟨N, hN, hNi⟩ := hinj y hyU
      have h5 : p ⁻¹' N ∈ F := hFy' (h ▸ hN)
      obtain ⟨x, ⟨hxN, hxp⟩, hxB⟩ := F.nonempty_of_mem (inter_mem (inter_mem (hF hN) h5) hFB)
      exact hpne x hxB (hNi hxp hxN (hp x hxB))
  obtain ⟨-, x, hx, hne, he⟩ := h1 hx₀
  exact hne (h₀ x hx he)

end Topology
