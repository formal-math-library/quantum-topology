/-
Chain homotopy along a connected family of data by segments with one datum each.
-/
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Connected.Clopen

/-!
# Homotopic maps along a family, by segments

Let maps `N x c` depend on a point `x` of a connected set and on a choice `c`.  If at each point
some choice is good, a good choice stays good nearby with the same map, and two good choices at one
point have maps which differ by `D k + k D`, then so do the maps of good choices at any two points.

Applied to a path of paths of frames, with the coefficients as choices, this makes a chain homotopy
from small changes of the frames at fixed coefficients and changes of the coefficients at fixed
frames.

* `FarTopology.InstantonClosed.exists_homotopy_sub_trans`: the relation is transitive.
* `FarTopology.InstantonClosed.exists_homotopy_of_segments`: the homotopy along the family.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {C : Type*} [AddCommGroup C] {D f g h : C →ₗ[ℤ] C}

/-- Differences by homotopies add up. -/
theorem exists_homotopy_sub_trans (hfg : ∃ k, f - g = D ∘ₗ k + k ∘ₗ D)
    (hgh : ∃ k, g - h = D ∘ₗ k + k ∘ₗ D) : ∃ k, f - h = D ∘ₗ k + k ∘ₗ D := by
  obtain ⟨k, hk⟩ := hfg
  obtain ⟨l, hl⟩ := hgh
  refine ⟨k + l, ?_⟩
  rw [← sub_add_sub_cancel f g h, hk, hl, LinearMap.comp_add, LinearMap.add_comp]
  abel

/-- **The homotopy along a family, by segments.** -/
theorem exists_homotopy_of_segments {X κ : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) (Good : X → κ → Prop) (N : X → κ → (C →ₗ[ℤ] C))
    (hex : ∀ x ∈ s, ∃ c, Good x c)
    (hopen : ∀ x ∈ s, ∀ c, Good x c → ∀ᶠ y in 𝓝[s] x, Good y c ∧ N y c = N x c)
    (hfix : ∀ x ∈ s, ∀ c c', Good x c → Good x c' →
      ∃ k, N x c - N x c' = D ∘ₗ k + k ∘ₗ D)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {c c' : κ} (hc : Good x c) (hc' : Good y c') :
    ∃ k, N x c - N y c' = D ∘ₗ k + k ∘ₗ D := by
  refine hs.induction₂' (fun a b => ∀ ca cb, Good a ca → Good b cb →
    ∃ k, N a ca - N b cb = D ∘ₗ k + k ∘ₗ D) (fun a ha => ?_)
    (fun a b z ha hb hz hab hbz ca cz hca hcz => ?_) hx hy c c' hc hc'
  · obtain ⟨c₀, hc₀⟩ := hex a ha
    filter_upwards [hopen a ha c₀ hc₀, self_mem_nhdsWithin] with b ⟨hb₀, heq⟩ hb
    refine ⟨fun ca cb hca hcb => ?_, fun cb ca hcb hca => ?_⟩
    · refine exists_homotopy_sub_trans (hfix a ha ca c₀ hca hc₀) ?_
      rw [← heq]
      exact hfix b hb c₀ cb hb₀ hcb
    · refine exists_homotopy_sub_trans (hfix b hb cb c₀ hcb hb₀) ?_
      rw [heq]
      exact hfix a ha c₀ ca hc₀ hca
  · obtain ⟨cb, hcb⟩ := hex b hb
    exact exists_homotopy_sub_trans (hab ca cb hca hcb) (hbz cb cz hcb hcz)

end FarTopology.InstantonClosed

end
