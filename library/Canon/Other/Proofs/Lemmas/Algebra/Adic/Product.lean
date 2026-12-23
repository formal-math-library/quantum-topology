import Canon.Other.Proofs.Algebra.AdicSum
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Products of adic sums

A multilinear map takes adic sums with coefficients tending to zero to the sum over the tuples of
indices, with the products of the coefficients; these products tend to zero as well.

## Main results

* `Canon.isAdicNull_prod`: the products of the coefficients tend to zero.
* `Canon.hasAdicSum_multilinearMap`: the value of a multilinear map at sums.
* `Canon.hasAdicSum_finset_sum`: sums of finitely many sums.
-/

namespace Canon

open Finset

variable {n : ℕ} {R : Type*} [CommRing R] {t : R} {κ : Fin n → Type*} {A : Fin n → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] {M : Type*} [AddCommGroup M] [Module R M]

/-- Products of families tending to zero tend to zero on the tuples of indices. -/
theorem isAdicNull_prod {b : ∀ i, κ i → R} (hb : ∀ i, IsAdicNull t (b i)) :
    IsAdicNull t fun K : ∀ i, κ i ↦ ∏ i, b i (K i) := fun N ↦ by
  refine (Set.Finite.pi fun i ↦ hb i N).subset fun K hK i _ ↦ ?_
  rintro ⟨y, hy⟩
  refine hK ⟨y * ∏ j ∈ univ.erase i, b j (K j), ?_⟩
  change ∏ j, b j (K j) = _
  rw [← mul_prod_erase univ (fun j ↦ b j (K j)) (mem_univ i), hy, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- A multilinear map takes adic sums to the sum over the tuples of indices. -/
theorem hasAdicSum_multilinearMap (F : MultilinearMap R A M) {b : ∀ i, κ i → R}
    (hb : ∀ i, IsAdicNull t (b i)) {v : ∀ i, κ i → A i} {x : ∀ i, A i}
    (hx : ∀ i, HasAdicSum t (fun j ↦ b i j • v i j) (x i)) :
    HasAdicSum t (fun K : ∀ i, κ i ↦ (∏ i, b i (K i)) • F fun i ↦ v i (K i)) (F x) := fun N ↦ by
  classical
  choose s₀ hs₀ using fun i ↦ hx i N
  let s : ∀ i, Finset (κ i) := fun i ↦ s₀ i ∪ (hb i N).toFinset
  choose z hz using fun i ↦ hs₀ i (s i) subset_union_left
  let u : ∀ i, A i := fun i ↦ ∑ j ∈ s i, b i j • v i j
  have hdiff : ∀ S : Finset (Fin n), ∃ y, F x - F (S.piecewise u x) = t ^ N • y := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i S hi ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨y + F (Function.update (S.piecewise u x) i (z i)), ?_⟩
      have hm : F (S.piecewise u x) - F ((insert i S).piecewise u x) =
          t ^ N • F (Function.update (S.piecewise u x) i (z i)) := by
        rw [← F.map_update_smul, ← hz i, F.map_update_sub, piecewise_insert]
        congr 2
        conv_lhs => rw [← Function.update_eq_self i (S.piecewise u x)]
        rw [piecewise_eq_of_notMem _ _ _ hi]
      rw [smul_add, ← hy, ← hm, sub_add_sub_cancel]
  obtain ⟨y, hy⟩ := hdiff univ
  rw [piecewise_univ] at hy
  refine ⟨Fintype.piFinset s, fun s' hs' ↦ ?_⟩
  have hrest : ∀ K : ∀ i, κ i, ∃ y, K ∈ s' \ Fintype.piFinset s →
      (∏ i, b i (K i)) • F (fun i ↦ v i (K i)) = t ^ N • y := fun K ↦ by
    by_cases hK : K ∈ s' \ Fintype.piFinset s
    · obtain ⟨i, hi⟩ : ∃ i, K i ∉ s i := by
        simpa [Fintype.mem_piFinset] using (mem_sdiff.1 hK).2
      obtain ⟨w, hw⟩ : ∃ w, b i (K i) = t ^ N • w := by
        simpa using fun h ↦ hi (mem_union_right _ h)
      refine ⟨(w * ∏ j ∈ univ.erase i, b j (K j)) • F (fun i ↦ v i (K i)), fun _ ↦ ?_⟩
      rw [← mul_prod_erase univ (fun j ↦ b j (K j)) (mem_univ i), hw, smul_smul, smul_eq_mul,
        mul_assoc]
    · exact ⟨0, fun h ↦ absurd h hK⟩
  choose r hr using hrest
  have hu : F u = ∑ K ∈ Fintype.piFinset s, (∏ i, b i (K i)) • F (fun i ↦ v i (K i)) := by
    simp only [u, F.map_sum_finset, F.map_smul_univ]
  refine ⟨y - ∑ K ∈ s' \ Fintype.piFinset s, r K, ?_⟩
  rw [← sum_sdiff hs', ← hu, sum_congr rfl hr, ← smul_sum, smul_sub, ← hy]
  abel

/-- Finitely many adic sums add up. -/
theorem hasAdicSum_finset_sum {ι κ : Type*} (S : Finset ι) {f : ι → κ → M} {x : ι → M}
    (hf : ∀ i ∈ S, HasAdicSum t (f i) (x i)) :
    HasAdicSum t (fun j ↦ ∑ i ∈ S, f i j) (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using HasAdicSum.zero (t := t) (M := M) (ι := κ)
  | insert i S hi ih =>
    simpa [sum_insert hi, Pi.add_def] using
      (hf i (mem_insert_self i S)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

/-- Finitely many families tending to zero add up to one. -/
theorem isAdicNull_finset_sum {ι κ : Type*} (S : Finset ι) {f : ι → κ → M}
    (hf : ∀ i ∈ S, IsAdicNull t (f i)) : IsAdicNull t fun j ↦ ∑ i ∈ S, f i j := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using IsAdicNull.zero (t := t) (M := M) (ι := κ)
  | insert i S hi ih =>
    simpa [sum_insert hi, Pi.add_def] using
      (hf i (mem_insert_self i S)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

end Canon
