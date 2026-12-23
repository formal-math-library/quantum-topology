/-
A space made of finitely many copies of a compact space.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
# Finitely many copies of a space

## Main results

* `Manifold3.nonempty_homeomorph_fin_prod`.
-/

open Set Topology

namespace Manifold3

/-- A space split into finitely many disjoint closed pieces homeomorphic to `T` is `k` copies of
`T`. -/
theorem nonempty_homeomorph_fin_prod {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [CompactSpace T] [T2Space X] {k : ℕ} {Y : Fin k → Set X}
    (hY : Pairwise (Function.onFun Disjoint Y)) (h : ∀ i, Nonempty (↥(Y i) ≃ₜ T)) :
    Nonempty (↥(⋃ i, Y i) ≃ₜ Fin k × T) := by
  obtain ⟨e⟩ := Classical.nonempty_pi.2 h
  let f : Fin k × T → ↥(⋃ i, Y i) := fun a =>
    ⟨((e a.1).symm a.2 : X), mem_iUnion_of_mem a.1 ((e a.1).symm a.2).2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i => ?_) _
    exact continuous_subtype_val.comp (e i).symm.continuous
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨i, a⟩ ⟨j, b⟩ hab
      have hx : ((e i).symm a : X) = (e j).symm b := congrArg Subtype.val hab
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hY hij) ((e i).symm a).2 (hx ▸ ((e j).symm b).2)
      exact Prod.ext rfl ((e i).symm.injective (Subtype.ext hx))
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨(i, e i ⟨x, hi⟩), Subtype.ext (by simp [f])⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf).symm⟩

end Manifold3
