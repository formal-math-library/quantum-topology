/-
Threading a link whose remaining components carry the constant polynomial `1`.
-/
import Canon.Lemmas.Skein.Threading

/-!
# Components threaded with `1`

A component with the constant polynomial `1` can be left out of a threading.

## Main results

* `Skein.threadFamily_comp_embedding`: components threaded with `1` can be left out.
-/

open Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R]

/-- **Components threaded with `1` can be left out.** -/
theorem threadFamily_comp_embedding (o : Manifold.Orientation I M) (A : Rˣ) {j k : ℕ}
    (f : Fin j ↪ Fin k) (P : Fin k → R[X]) (h : ∀ i ∉ Set.range f, P i = 1)
    (b : Fin k → ℝ × ℝ → M) :
    threadFamily o A (fun i => P (f i)) (fun i => b (f i)) = threadFamily o A P b := by
  classical
  have hcable : ∀ m : Fin k → ℕ, (∀ i ∉ Set.range f, m i = 0) →
      cable I (fun i => b (f i)) (fun i => m (f i)) = cable I b m := fun m hm => by
    unfold cable
    congr 1
    ext x
    refine ⟨fun ⟨i, s, t, ht, hx⟩ => ⟨f i, s, t, ht, hx⟩, fun ⟨i, s, t, ht, hx⟩ => ?_⟩
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hi
      exact ⟨a, s, t, ht, hx⟩
    · rw [hm i hi] at ht
      obtain ⟨l, hl, -⟩ := ht
      exact absurd hl l.not_lt_zero
  have hs : ∀ i, (P i).support ⊆ if i ∈ Set.range f then (P i).support else {0} := fun i => by
    split_ifs with hi
    · exact subset_rfl
    · rw [h i hi, ← Polynomial.C_1]
      exact Polynomial.support_C_subset _
  rw [thread_eq_threadSum o A P b, threadSum_eq_sum_of_subset P _ _ hs]
  refine Finset.sum_nbij' (fun m => Function.extend f m 0) (fun m i => m (f i)) (fun m hm => ?_)
    (fun m hm => ?_) (fun m _ => funext fun i => f.injective.extend_apply _ _ _) (fun m hm => ?_)
    fun m hm => ?_
  · refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hi
      rw [if_pos (Set.mem_range_self a), f.injective.extend_apply]
      exact Fintype.mem_piFinset.1 hm a
    · rw [if_neg hi, Function.extend_apply' _ _ _ hi]
      exact Finset.mem_singleton_self 0
  · exact Fintype.mem_piFinset.2 fun i => by simpa using Fintype.mem_piFinset.1 hm (f i)
  · funext i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hi
      exact f.injective.extend_apply _ _ _
    · have := Fintype.mem_piFinset.1 hm i
      rw [if_neg hi, Finset.mem_singleton] at this
      rw [Function.extend_apply' _ _ _ hi, this]
      rfl
  · have hz : ∀ i ∉ Set.range f, Function.extend f m 0 i = 0 := fun i hi =>
      Function.extend_apply' _ _ _ hi
    rw [← hcable _ hz]
    simp only [f.injective.extend_apply]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map f)), Finset.prod_map]
    · simp only [f.injective.extend_apply]
    · intro i _ hi
      have hi' : i ∉ Set.range f := fun ⟨a, ha⟩ =>
        hi (Finset.mem_map.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [h i hi', hz i hi', coeff_one_zero]

end Skein

end
