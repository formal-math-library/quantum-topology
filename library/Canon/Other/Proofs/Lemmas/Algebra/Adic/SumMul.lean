import Canon.Other.Proofs.Algebra.AdicSum
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-!
# Products of adic sums

## Main results

* `Canon.HasAdicSum.isAdicNull`: a family with a sum tends to zero.
* `Canon.HasAdicSum.mul_prod`: the product of the sums of two null families is the sum of the
  products of their members.
* `Canon.HasAdicSum.prod_of_iterated`: expanding the members of a sum.
-/

namespace Canon

/-- A family with a sum tends to zero. -/
theorem HasAdicSum.isAdicNull {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M] {t : R}
    {f : P → M} {x : M} (hf : HasAdicSum t f x) : IsAdicNull t f := fun N ↦ by
  classical
  obtain ⟨s, hs⟩ := hf N
  refine s.finite_toSet.subset fun i hi ↦ by_contra fun h ↦ hi ?_
  obtain ⟨y, hy⟩ := hs s (Finset.Subset.refl s)
  obtain ⟨z, hz⟩ := hs (insert i s) (Finset.subset_insert i s)
  exact ⟨y - z, by rw [smul_sub, ← hy, ← hz, Finset.sum_insert (by simpa using h)]; abel⟩

/-- Products of null families with sums have the products of the sums for their sums. -/
theorem HasAdicSum.mul_prod {R A P Q : Type*} [CommRing R] [Ring A] [Algebra R A] {t : R}
    {f : P → A} {g : Q → A} {x z : A} (hf : HasAdicSum t f x) (hg : HasAdicSum t g z)
    (hf0 : IsAdicNull t f) (hg0 : IsAdicNull t g) :
    HasAdicSum t (fun p : P × Q ↦ f p.1 * g p.2) (x * z) := fun N ↦ by
  classical
  obtain ⟨s, hs⟩ := hf N
  obtain ⟨u, hu⟩ := hg N
  set s' := s ∪ (hf0 N).toFinset with hs'
  set u' := u ∪ (hg0 N).toFinset with hu'
  refine ⟨s' ×ˢ u', fun S hS ↦ ?_⟩
  obtain ⟨a, ha⟩ := hs s' Finset.subset_union_left
  obtain ⟨b, hb⟩ := hu u' Finset.subset_union_left
  have hrest : ∀ p ∈ S \ (s' ×ˢ u'), ∃ y : A, f p.1 * g p.2 = t ^ N • y := fun p hp ↦ by
    rw [Finset.mem_sdiff, Finset.mem_product, not_and_or] at hp
    rcases hp.2 with h | h
    · obtain ⟨y, hy⟩ : ∃ y, f p.1 = t ^ N • y := not_not.1 fun h0 ↦
        h (Finset.mem_union_right _ ((hf0 N).mem_toFinset.2 h0))
      exact ⟨y * g p.2, by rw [hy, smul_mul_assoc]⟩
    · obtain ⟨y, hy⟩ : ∃ y, g p.2 = t ^ N • y := not_not.1 fun h0 ↦
        h (Finset.mem_union_right _ ((hg0 N).mem_toFinset.2 h0))
      exact ⟨f p.1 * y, by rw [hy, mul_smul_comm]⟩
  choose! y hy using hrest
  refine ⟨a * z + (∑ i ∈ s', f i) * b - ∑ p ∈ S \ (s' ×ˢ u'), y p, ?_⟩
  rw [← Finset.sum_sdiff hS, Finset.sum_congr rfl hy, Finset.sum_product, ← Finset.sum_mul_sum,
    ← Finset.smul_sum, smul_sub, smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← ha, ← hb, sub_mul,
    mul_sub]
  abel

/-- Expanding the members of a sum gives a sum over the pairs of indices when these expansions
tend to zero jointly. -/
theorem HasAdicSum.prod_of_iterated {R M P Q : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t : R} {v : P → M} {w : P → Q → M} {x : M} (hx : HasAdicSum t v x)
    (hw : ∀ p, HasAdicSum t (w p) (v p)) (h0 : IsAdicNull t fun p : P × Q ↦ w p.1 p.2) :
    HasAdicSum t (fun p : P × Q ↦ w p.1 p.2) x := fun N ↦ by
  classical
  obtain ⟨s, hs⟩ := hx N
  choose c hc using fun p ↦ hw p N
  set E := (h0 N).toFinset
  set s' := s ∪ E.image Prod.fst with hs'
  set c' := s'.biUnion c ∪ E.image Prod.snd with hc'
  refine ⟨s' ×ˢ c', fun S hS ↦ ?_⟩
  obtain ⟨a, ha⟩ := hs s' Finset.subset_union_left
  have hrest : ∀ p ∈ S \ (s' ×ˢ c'), ∃ y : M, w p.1 p.2 = t ^ N • y := fun p hp ↦
    not_not.1 fun h ↦ (Finset.mem_sdiff.1 hp).2 (Finset.mem_product.2
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((h0 N).mem_toFinset.2 h)),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((h0 N).mem_toFinset.2 h))⟩)
  choose! y hy using hrest
  have hin : ∀ p ∈ s', ∃ y : M, v p - ∑ q ∈ c', w p q = t ^ N • y := fun p hp ↦
    hc p c' fun q hq ↦ Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, hq⟩)
  choose! z hz using hin
  refine ⟨a + ∑ p ∈ s', z p - ∑ p ∈ S \ (s' ×ˢ c'), y p, ?_⟩
  rw [← Finset.sum_sdiff hS, Finset.sum_congr rfl hy, Finset.sum_product, smul_sub, smul_add, ← ha,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_congr rfl hz, Finset.sum_sub_distrib]
  abel

end Canon
