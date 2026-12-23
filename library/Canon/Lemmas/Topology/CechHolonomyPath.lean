/-
The holonomy of a path along a system of local primitives, computed along the path.
-/
import Canon.Lemmas.Topology.CechHolonomy

/-!
# Holonomy along a path

For a system of local primitives `c` with values in a group (`Topology.LocalPrimitives`) and a
path `γ`, the group element of the lift of `γ` is, near every time, a constant left multiple of
a local primitive along the path (`Topology.LocalPrimitives.eventually_lift_val_eq`).  Hence a
property of the local primitives that is kept by left multiplication by constants holds for the
holonomy of every path; for instance, if the local primitives take their values in a subgroup,
so do the holonomies (`Topology.LocalPrimitives.hol_mem`).
-/

open Set Topology unitInterval

namespace Topology

namespace LocalPrimitives

universe u v w

variable {ι : Type w} {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]
  (c : LocalPrimitives ι X G) {x y : X}

/-- Near a time `t₀` at which the path lies in `U a`, the group element of the lift of the path
is a constant left multiple of the local primitive `g a` along the path. -/
theorem eventually_lift_val_eq (γ : Path x y) (t₀ : I) (a : ι) (ha : γ t₀ ∈ c.U a) :
    ∀ᶠ s in 𝓝 t₀,
      (c.lift γ s).val = (c.lift γ t₀).val * (c.g a (γ t₀))⁻¹ * c.g a (γ s) := by
  have hmem : c.lift γ t₀ ∈ c.sheet a ((c.lift γ t₀).val * (c.g a (γ t₀))⁻¹) := by
    refine ⟨?_, ?_⟩
    · rw [c.pt_lift]
      exact ha
    · rw [c.pt_lift, inv_mul_cancel_right]
  filter_upwards [(c.lift γ).continuous.continuousAt.preimage_mem_nhds
    ((c.isOpen_sheet a _).mem_nhds hmem)] with s hs
  have h2 := hs.2
  rwa [c.pt_lift] at h2

/-- If all the local primitives take their values in a subgroup, so does the holonomy of every
path. -/
theorem hol_mem (H : Subgroup G) (hg : ∀ a, ∀ x ∈ c.U a, c.g a x ∈ H) (γ : Path x y) :
    c.hol γ ∈ H := by
  have key : ∀ t₀ : I, ∀ᶠ s in 𝓝 t₀, ((c.lift γ s).val ∈ H ↔ (c.lift γ t₀).val ∈ H) := by
    intro t₀
    obtain ⟨a, ha⟩ := c.exists_mem_U (γ t₀)
    filter_upwards [c.eventually_lift_val_eq γ t₀ a ha,
      γ.continuous.continuousAt.preimage_mem_nhds ((c.isOpen_U a).mem_nhds ha)] with s hs hsU
    rw [hs]
    have h1 := hg a _ ha
    have h2 := hg a _ hsU
    constructor
    · intro h
      have h3 := H.mul_mem (H.mul_mem h (H.inv_mem h2)) h1
      rwa [mul_inv_cancel_right, inv_mul_cancel_right] at h3
    · intro h
      exact H.mul_mem (H.mul_mem h (H.inv_mem h1)) h2
  have hclopen : IsClopen {s : I | (c.lift γ s).val ∈ H} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t₀ ht₀
      filter_upwards [key t₀] with s hs
      exact fun h => ht₀ (hs.mp h)
    · rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      filter_upwards [key t₀] with s hs
      exact hs.mpr ht₀
  have h0 : (0 : I) ∈ {s : I | (c.lift γ s).val ∈ H} := by
    change (c.lift γ 0).val ∈ H
    rw [c.lift_zero]
    exact H.one_mem
  have h1 : (1 : I) ∈ {s : I | (c.lift γ s).val ∈ H} := by
    rw [hclopen.eq_univ ⟨0, h0⟩]
    trivial
  exact h1

/-- The group element of the lift of a path starts at the unit element. -/
theorem lift_zero_val (γ : Path x y) : (c.lift γ 0).val = 1 := by
  rw [c.lift_zero]

end LocalPrimitives

end Topology
