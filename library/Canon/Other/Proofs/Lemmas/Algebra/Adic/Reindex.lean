import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Canon.Other.Proofs.Lemmas.Algebra.Adic.SumMul
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage

/-!
# Reindexing sums in the adic topology

A sum over a product is taken by rows when almost all rows are divisible by each power of the
parameter, a family may be extended by zero along an injection, and a matrix applied to a family
may be transferred to the coefficients.

## Main results

* `Canon.HasAdicSum.of_rows`: the sum over a product from the sums of the rows.
* `Canon.HasAdicSum.sum_rows`: the sums of the rows of a sum over a product.
* `Canon.HasAdicSum.sum_map`: a map that is a sum of maps on the members of a sum is one on it.
* `Canon.HasAdicSum.of_comp`: extension by zero.
* `Canon.hasAdicSum_transpose`: transfer of a matrix to the coefficients.
-/

namespace Canon

open Finset

variable {ι κ R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {t : R}

/-- The sum over a product is the sum of the sums of the rows, when for each power of `t` almost
all rows, with their sums, are divisible by it. -/
theorem HasAdicSum.of_rows {f : ι × κ → M} {g : ι → M} {x : M}
    (hrow : ∀ i, HasAdicSum t (fun j ↦ f (i, j)) (g i))
    (hnull : ∀ N : ℕ, ∃ s : Finset ι, ∀ i ∉ s,
      (∃ y, g i = t ^ N • y) ∧ ∀ j, ∃ y, f (i, j) = t ^ N • y)
    (hx : HasAdicSum t g x) : HasAdicSum t f x := fun N ↦ by
  classical
  obtain ⟨s₀, hs₀⟩ := hx N
  obtain ⟨s₁, hs₁⟩ := hnull N
  choose u hu using fun i ↦ hrow i N
  set S := s₀ ∪ s₁
  refine ⟨S.biUnion fun i ↦ (u i).image (Prod.mk i), fun s' hs' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs₀ S subset_union_left
  have hin : ∀ i, ∃ z, i ∈ S →
      g i - ∑ p ∈ s'.filter (fun p ↦ p.1 = i), f p = t ^ N • z := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨z, hz⟩ := hu i ((s'.filter fun p ↦ p.1 = i).image Prod.snd) fun j hj ↦
        mem_image.2 ⟨(i, j), mem_filter.2
          ⟨hs' (mem_biUnion.2 ⟨i, hi, mem_image_of_mem _ hj⟩), rfl⟩, rfl⟩
      refine ⟨z, fun _ ↦ hz ▸ ?_⟩
      rw [sum_image fun p hp p' hp' e ↦
        Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) e]
      refine congrArg _ (sum_congr rfl fun p hp ↦ ?_)
      rw [← (mem_filter.1 hp).2]
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose z hz using hin
  have hout : ∀ p, ∃ v, p.1 ∉ S → f p = t ^ N • v := fun p ↦ by
    by_cases hp : p.1 ∈ S
    · exact ⟨0, fun h ↦ absurd hp h⟩
    · obtain ⟨v, hv⟩ := (hs₁ p.1 fun h ↦ hp (mem_union_right _ h)).2 p.2
      exact ⟨v, fun _ ↦ hv⟩
  choose v hv using hout
  refine ⟨y + ∑ i ∈ S, z i - ∑ p ∈ s'.filter (fun p ↦ p.1 ∉ S), v p, ?_⟩
  rw [← sum_filter_add_sum_filter_not s' fun p ↦ p.1 ∈ S,
    sum_congr rfl fun p hp ↦ hv p (mem_filter.1 hp).2,
    ← sum_fiberwise_of_maps_to (g := Prod.fst) (t := S) fun p hp ↦ (mem_filter.1 hp).2,
    smul_sub, smul_add, ← hy, smul_sum, smul_sum,
    ← sum_congr rfl fun i hi ↦ hz i hi, sum_sub_distrib]
  have e : ∀ i ∈ S, ((s'.filter fun p ↦ p.1 ∈ S).filter fun p ↦ p.1 = i) =
      s'.filter fun p ↦ p.1 = i := fun i hi ↦ by
    ext p
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hi⟩, h.2⟩⟩
  rw [sum_congr rfl fun i hi ↦ by rw [e i hi]]
  abel

/-- The sums of the rows of a sum over a product add up to it. -/
theorem HasAdicSum.sum_rows {f : ι × κ → M} {g : ι → M} {x : M} (hf : HasAdicSum t f x)
    (hrow : ∀ i, HasAdicSum t (fun j ↦ f (i, j)) (g i)) : HasAdicSum t g x := fun N ↦ by
  classical
  obtain ⟨s, hs⟩ := hf N
  choose u hu using fun i ↦ hrow i N
  refine ⟨s.image Prod.fst, fun s' hs' ↦ ?_⟩
  set U := s ∪ s'.biUnion fun i ↦ (u i).image (Prod.mk i) with hU
  obtain ⟨y, hy⟩ := hs U subset_union_left
  have hin : ∀ i, ∃ z, i ∈ s' →
      g i - ∑ p ∈ U.filter (fun p ↦ p.1 = i), f p = t ^ N • z := fun i ↦ by
    by_cases hi : i ∈ s'
    · obtain ⟨z, hz⟩ := hu i ((U.filter fun p ↦ p.1 = i).image Prod.snd) fun j hj ↦
        mem_image.2 ⟨(i, j), mem_filter.2
          ⟨mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_image_of_mem _ hj⟩), rfl⟩, rfl⟩
      refine ⟨z, fun _ ↦ hz ▸ ?_⟩
      rw [sum_image fun p hp p' hp' e ↦
        Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) e]
      refine congrArg _ (sum_congr rfl fun p hp ↦ ?_)
      rw [← (mem_filter.1 hp).2]
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose z hz using hin
  refine ⟨y - ∑ i ∈ s', z i, ?_⟩
  rw [smul_sub, ← hy, smul_sum, ← sum_congr rfl hz, sum_sub_distrib,
    sum_fiberwise_of_maps_to (g := Prod.fst) (t := s') (fun p hp ↦ ?_) f]
  · abel
  · rcases mem_union.1 hp with hp | hp
    · exact hs' (mem_image_of_mem _ hp)
    · obtain ⟨i, hi, hp⟩ := mem_biUnion.1 hp
      obtain ⟨j, -, rfl⟩ := mem_image.1 hp
      exact hi

/-- A map that is the sum of a null family of maps on the members of a sum is their sum on it. -/
theorem HasAdicSum.sum_map {N : Type*} [AddCommGroup N] [Module R N] {f : ι → M} {x : M}
    (hf : HasAdicSum t f x) (F : M →ₗ[R] N) (T : κ → M →ₗ[R] N) (hT : IsAdicNull t T)
    (h : ∀ i, HasAdicSum t (fun k ↦ T k (f i)) (F (f i))) :
    HasAdicSum t (fun k ↦ T k x) (F x) := by
  have hnull : IsAdicNull t fun p : ι × κ ↦ T p.2 (f p.1) := fun n ↦ by
    refine ((hf.isAdicNull n).prod (hT n)).subset fun p hp ↦
      ⟨fun ⟨y, hy⟩ ↦ hp ⟨T p.2 y, by simp only [hy, map_smul]⟩,
        fun ⟨y, hy⟩ ↦ hp ⟨y (f p.1), by simp only [hy, LinearMap.smul_apply]⟩⟩
  exact ((HasAdicSum.prod_of_iterated (hf.map F) h hnull).comp_equiv
    (Equiv.prodComm κ ι)).sum_rows fun k ↦ hf.map (T k)

/-- A family that vanishes outside the range of an injection has the sum of its restriction. -/
theorem HasAdicSum.of_comp {f : ι → M} {x : M} {e : κ → ι} (he : Function.Injective e)
    (h0 : ∀ i ∉ Set.range e, f i = 0) (h : HasAdicSum t (f ∘ e) x) : HasAdicSum t f x := fun N ↦ by
  classical
  obtain ⟨s, hs⟩ := h N
  refine ⟨s.image e, fun s' hs' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs (s'.preimage e he.injOn) fun j hj ↦
    mem_preimage.2 (hs' (mem_image_of_mem e hj))
  exact ⟨y, by rw [← hy, ← sum_preimage e s' he.injOn f fun i _ hi ↦ h0 i hi]; rfl⟩

/-- If each `f i` is the sum of the `B j i • g j` for a null family `g`, and `x` is the sum of the
`e i • f i`, then `x` is the sum of the `e' j • g j` for the sums `e' j` of the `B j i * e i`. -/
theorem hasAdicSum_transpose {g : κ → M} (hg : IsAdicNull t g) {f : ι → M} {B : κ → ι → R}
    (hf : ∀ i, HasAdicSum t (fun j ↦ B j i • g j) (f i)) {e : ι → R} {x : M}
    (hx : HasAdicSum t (fun i ↦ e i • f i) x) {e' : κ → R}
    (he : ∀ j, HasAdicSum t (fun i ↦ B j i * e i) (e' j)) :
    HasAdicSum t (fun j ↦ e' j • g j) x := fun N ↦ by
  classical
  refine ⟨(hg N).toFinset, fun s' hs' ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := hx N
  choose u hu using fun j ↦ he j N
  set s := s₀ ∪ s'.biUnion u
  obtain ⟨y, hy⟩ := hs₀ s subset_union_left
  have hd : ∀ j ∉ s', ∃ v, g j = t ^ N • v := fun j hj ↦ by
    by_contra hne
    exact hj (hs' ((hg N).mem_toFinset.2 hne))
  have hrow : ∀ i, ∃ v, f i - ∑ j ∈ s', B j i • g j = t ^ N • v := fun i ↦ by
    obtain ⟨T, hT⟩ := hf i N
    obtain ⟨v, hv⟩ := hT (T ∪ s') subset_union_left
    choose! r hr using hd
    refine ⟨v + ∑ j ∈ (T ∪ s') \ s', B j i • r j, ?_⟩
    rw [smul_add, ← hv, smul_sum, ← sum_sdiff (subset_union_right (s₁ := T) (s₂ := s'))]
    have e : ∀ j ∈ (T ∪ s') \ s', B j i • g j = t ^ N • B j i • r j := fun j hj ↦ by
      rw [hr j (mem_sdiff.1 hj).2, smul_comm]
    rw [← sum_congr rfl e]
    abel
  choose v hv using hrow
  have hcol : ∀ j, ∃ b, j ∈ s' → (∑ i ∈ s, B j i * e i) - e' j = t ^ N * b := fun j ↦ by
    by_cases hj : j ∈ s'
    · obtain ⟨b, hb⟩ := hu j s ((subset_biUnion_of_mem u hj).trans subset_union_right)
      refine ⟨-b, fun _ ↦ ?_⟩
      rw [mul_neg, ← smul_eq_mul, ← hb]
      abel
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose b hb using hcol
  refine ⟨y + ∑ i ∈ s, e i • v i + ∑ j ∈ s', b j • g j, ?_⟩
  have key : x - ∑ j ∈ s', e' j • g j = (x - ∑ i ∈ s, e i • f i) +
      ∑ i ∈ s, e i • (f i - ∑ j ∈ s', B j i • g j) +
        ∑ j ∈ s', ((∑ i ∈ s, B j i * e i) - e' j) • g j := by
    simp only [smul_sub, smul_sum, sum_sub_distrib, sub_smul, sum_smul, smul_smul]
    rw [sum_comm (s := s), sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by rw [mul_comm (e i)]]
    abel
  have e1 : ∑ i ∈ s, e i • (f i - ∑ j ∈ s', B j i • g j) = t ^ N • ∑ i ∈ s, e i • v i := by
    simp only [smul_sum, hv, smul_comm (e _)]
  have e2 : ∑ j ∈ s', ((∑ i ∈ s, B j i * e i) - e' j) • g j = t ^ N • ∑ j ∈ s', b j • g j := by
    rw [smul_sum]
    exact sum_congr rfl fun j hj ↦ by rw [hb j hj, mul_smul]
  rw [key, hy, e1, e2, smul_add, smul_add]

end Canon
