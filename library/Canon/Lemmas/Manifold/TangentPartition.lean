/-
Tangent vectors in given convex sets, from local ones.
-/
import Canon.Lemmas.Manifold.TangentExtension
import Mathlib.Analysis.Convex.Combination

/-!
# Tangent vectors in convex sets

Let `p : X → M` be a continuous map of a compact Hausdorff space into a `C¹` manifold and `C x` a
convex set of tangent vectors at `p x` for every point of a closed set `B`.  If near every point
of `B` there is a continuous lift with values in the sets, there is one on the whole of `B`.

## Main results

* `Manifold.exists_continuous_tangent_forall_mem_convex`: the lift.
-/

open scoped Manifold Topology
open Set Bundle Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {p : X → M}

/-- **Lifts in convex sets.**  Local lifts in convex sets on a closed set give a continuous lift
of the whole space which is in the sets at the points of the closed set. -/
theorem exists_continuous_tangent_forall_mem_convex (hp : Continuous p) {B : Set X}
    (hB : IsClosed B) {C : ∀ x : X, Set (TangentSpace I (p x))}
    (hC : ∀ x ∈ B, Convex ℝ (C x))
    (hloc : ∀ x ∈ B, ∃ W ∈ 𝓝 x, ∃ σ : ∀ y : X, TangentSpace I (p y),
      ContinuousOn (fun y => (⟨p y, σ y⟩ : TangentBundle I M)) (W ∩ B) ∧
        ∀ y ∈ W ∩ B, σ y ∈ C y) :
    ∃ τ : ∀ x : X, TangentSpace I (p x),
      Continuous (fun x => (⟨p x, τ x⟩ : TangentBundle I M)) ∧ ∀ x ∈ B, τ x ∈ C x := by
  classical
  choose! W hW σ hσ hσC using hloc
  choose! V hV hVc hVW using fun x (hx : x ∈ B) => exists_mem_nhds_isClosed_subset (hW x hx)
  obtain ⟨t, htB, hBt⟩ := hB.isCompact.elim_nhds_subcover (fun x => interior (V x))
    fun x hx => interior_mem_nhds.2 (hV x hx)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hB
    (fun i : t => interior (V i.1)) (fun i => isOpen_interior)
    (fun x hx => by obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hBt hx); exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  choose τ hτ hτσ using fun i : t => exists_continuous_tangent_extension hp
    ((hVc i.1 (htB i.1 i.2)).inter hB) ((hσ i.1 (htB i.1 i.2)).mono
      (inter_subset_inter_left B (hVW i.1 (htB i.1 i.2))))
  refine ⟨fun x => ∑ i : t, ρ i x • τ i x, ?_, fun x hx => ?_⟩
  · refine continuous_tangent_finset_sum _ hp (σ := fun i x => ρ i x • τ i x) fun i _ => ?_
    exact continuousOn_univ.1
      (continuousOn_tangent_smul (hτ i).continuousOn (ρ i).continuous.continuousOn)
  · have h1 : ∑ i : t, ρ i x = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one hx
    show ∑ i : t, ρ i x • τ i x ∈ C x
    rw [← Finset.sum_filter_of_ne (p := fun i => ρ i x ≠ 0) (f := fun i => ρ i x • τ i x)
      fun i _ h h0 => h (by rw [h0, zero_smul])]
    refine (hC x hx).sum_mem (fun i _ => ρ.nonneg i x)
      (by rw [Finset.sum_filter_ne_zero]; exact h1) fun i hi => ?_
    have hxV : x ∈ interior (V i.1) := hρ i (subset_closure (Finset.mem_filter.1 hi).2)
    rw [hτσ i x ⟨interior_subset hxV, hx⟩]
    exact hσC i.1 (htB i.1 i.2) x ⟨hVW i.1 (htB i.1 i.2) (interior_subset hxV), hx⟩

end Manifold
