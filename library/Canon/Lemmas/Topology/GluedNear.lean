/-
Functions near compact sets that agree near the common points.
-/
import Mathlib.Topology.Separation.Hausdorff

/-!
# Glueing functions near compact sets

Finitely many functions on a Hausdorff space are given, each with a compact set. If any two of them
agree near the common points of their compact sets, then there is one function that agrees with each
of them near its compact set.

## Main result

* `exists_eventuallyEq_of_isCompact`
-/

open Filter Set Topology

/-- **Functions near compact sets** that agree near the common points are parts of one function. -/
theorem exists_eventuallyEq_of_isCompact {X Z J : Type*} [TopologicalSpace X] [T2Space X] [Finite J]
    [Nonempty Z] {K : J → Set X} (hK : ∀ j, IsCompact (K j)) {f : J → X → Z}
    (h : ∀ i j, ∀ x ∈ K i ∩ K j, f i =ᶠ[𝓝 x] f j) :
    ∃ f' : X → Z, ∀ j, ∀ x ∈ K j, f' =ᶠ[𝓝 x] f j := by
  classical
  have h1 (i j : J) : {x | f i x = f j x} ∈ 𝓝ˢ (K i) ⊓ 𝓝ˢ (K j) := by
    rw [← (hK i).nhdsSet_inter_eq (hK j)]
    exact eventually_nhdsSet_iff_forall.2 (h i j)
  choose A hA B hB hAB using fun i j => mem_inf_iff_superset.1 (h1 i j)
  refine ⟨fun x => if hx : ∃ i, ∀ j, x ∈ A i j ∩ B j i then f hx.choose x else
    Classical.arbitrary Z, fun j x hx => ?_⟩
  have h2 : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ A j i ∩ B i j :=
    eventually_all.2 fun i => mem_nhdsSet_iff_forall.1 (inter_mem (hA j i) (hB i j)) x hx
  filter_upwards [h2] with y hy
  have h3 : ∃ i, ∀ j, y ∈ A i j ∩ B j i := ⟨j, hy⟩
  rw [dif_pos h3]
  exact hAB _ _ ⟨(h3.choose_spec j).1, (hy _).2⟩
