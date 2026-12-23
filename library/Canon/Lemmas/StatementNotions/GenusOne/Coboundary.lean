/-
The alternating coboundary of functions on the finite subsets of a linear order.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Preimage

/-!
# The alternating coboundary

The alternating coboundary of the functions on the finite subsets of a linear order `Ω` with values
in a module, and the exactness of the complex of those functions that have their values in a
monotone family of submodules. The value on the empty set is the augmentation.

## Main definitions

* `StatementNotions.GenusOne.coboundary`: the alternating coboundary.
* `StatementNotions.GenusOne.IsExactOn`: exactness on the subsets of a finite set.
* `StatementNotions.GenusOne.IsExact`: exactness on all finite subsets.

## Main results

* `StatementNotions.GenusOne.coboundary_shift_add_shift_coboundary`: every element of `Ω` gives a
  contraction.
* `StatementNotions.GenusOne.IsExactOn.of_partition`: a partition of unity gives exactness.
* `StatementNotions.GenusOne.IsExactOn.of_covers`: exactness passes from one covering to another.
-/

open CategoryTheory

namespace StatementNotions.GenusOne

variable {R W Ω : Type*} [Ring R] [AddCommGroup W] [Module R W] [LinearOrder Ω]

/-- The alternating coboundary of a function on finite subsets. -/
def coboundary (c : Finset Ω → W) (t : Finset Ω) : W :=
  ∑ a ∈ t, FinsetComplex.sign a t • c (t.erase a)

/-- The contraction by an element. -/
def shift (a : Ω) (c : Finset Ω → W) (t : Finset Ω) : W :=
  if a ∈ t then 0 else FinsetComplex.sign a (insert a t) • c (insert a t)

theorem shift_eq_zero {a : Ω} {c : Finset Ω → W} {t : Finset Ω} (h : c (insert a t) = 0) :
    shift a c t = 0 := by
  rw [shift, h, smul_zero, ite_self]

theorem coboundary_empty (c : Finset Ω → W) : coboundary c ∅ = 0 := by
  rw [coboundary, Finset.sum_empty]

theorem coboundary_add (b c : Finset Ω → W) : coboundary (b + c) = coboundary b + coboundary c :=
  funext fun t => by simp only [coboundary, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem coboundary_sub (b c : Finset Ω → W) : coboundary (b - c) = coboundary b - coboundary c :=
  funext fun t => by simp only [coboundary, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem coboundary_smul {S : Type*} [Monoid S] [DistribMulAction S W] (r : S) (c : Finset Ω → W) :
    coboundary (r • c) = r • coboundary c :=
  funext fun t => by
    simp only [coboundary, Pi.smul_apply, Finset.smul_sum, smul_comm r]

theorem coboundary_sum {α : Type*} (s : Finset α) (c : α → Finset Ω → W) :
    coboundary (∑ i ∈ s, c i) = ∑ i ∈ s, coboundary (c i) :=
  funext fun t => by
    simp only [coboundary, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm

/-- The coboundary on a subset depends on the values on smaller subsets only. -/
theorem coboundary_congr {b c : Finset Ω → W} {t : Finset Ω}
    (h : ∀ a ∈ t, b (t.erase a) = c (t.erase a)) : coboundary b t = coboundary c t :=
  Finset.sum_congr rfl fun a ha => by rw [h a ha]

theorem sign_mul_sign_erase {a b : Ω} {t : Finset Ω} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) :
    FinsetComplex.sign b t * FinsetComplex.sign a (t.erase b) =
      -(FinsetComplex.sign a t * FinsetComplex.sign b (t.erase a)) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact FinsetComplex.sign_mul_sign_erase ha hb h
  · rw [FinsetComplex.sign_mul_sign_erase hb ha h, neg_neg]

/-- **The contraction**: removing an element is a homotopy from the identity to zero. -/
theorem coboundary_shift_add_shift_coboundary (a : Ω) (c : Finset Ω → W) :
    coboundary (shift a c) + shift a (coboundary c) = c := by
  funext t
  rw [Pi.add_apply]
  by_cases ha : a ∈ t
  · rw [shift, if_pos ha, add_zero, coboundary, Finset.sum_eq_single a]
    · rw [shift, if_neg (Finset.notMem_erase a t), Finset.insert_erase ha, smul_smul,
        FinsetComplex.sign_mul_self, one_smul]
    · intro b _ hb
      rw [shift, if_pos (Finset.mem_erase.2 ⟨hb.symm, ha⟩), smul_zero]
    · exact fun h => absurd ha h
  · rw [shift, if_neg ha, coboundary, coboundary, Finset.sum_insert ha, smul_add, smul_smul,
      FinsetComplex.sign_mul_self, one_smul, Finset.erase_insert ha, add_left_comm,
      Finset.smul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    intro b hb
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    have ha' : a ∈ insert a t := Finset.mem_insert_self a t
    have hb' : b ∈ insert a t := Finset.mem_insert_of_mem hb
    have h := sign_mul_sign_erase ha' hb' hab
    rw [Finset.erase_insert ha, Finset.erase_insert_of_ne hab] at h
    rw [shift, if_neg fun h => ha (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne hab,
      smul_smul, smul_smul, ← add_smul]
    convert zero_smul ℤ _
    have h₁ := FinsetComplex.sign_mul_self a (insert a t)
    have h₂ := FinsetComplex.sign_mul_self a (insert a (t.erase b))
    linear_combination (FinsetComplex.sign a (insert a t) *
      FinsetComplex.sign a (insert a (t.erase b))) * h -
      FinsetComplex.sign b t * FinsetComplex.sign a (insert a (t.erase b)) * h₁ -
      FinsetComplex.sign a (insert a t) * FinsetComplex.sign b (insert a t) * h₂

theorem coboundary_coboundary (c : Finset Ω → W) : coboundary (coboundary c) = 0 := by
  funext t
  induction t using Finset.strongInduction generalizing c with
  | H t ih =>
    obtain rfl | ⟨a, ha⟩ := t.eq_empty_or_nonempty
    · exact coboundary_empty _
    · have h₁ := coboundary_shift_add_shift_coboundary a c
      have h₂ := coboundary_shift_add_shift_coboundary a (coboundary c)
      have h₃ : shift a (coboundary (coboundary c)) = coboundary (coboundary (shift a c)) := by
        have := congrArg coboundary h₁
        rw [coboundary_add] at this
        exact add_left_cancel (h₂.trans (this.symm.trans (add_comm _ _)))
      have h₄ := congrFun h₃ (t.erase a)
      rw [ih _ (Finset.erase_ssubset ha), shift, if_neg (Finset.notMem_erase a t),
        Finset.insert_erase ha] at h₄
      rw [← one_smul ℤ (coboundary (coboundary c) t), ← FinsetComplex.sign_mul_self a t, mul_smul,
        h₄, Pi.zero_apply, smul_zero, Pi.zero_apply]

/-- The augmented complex of the subsets of `A`, with values in `G (s ∪ t)`, is exact. -/
def IsExactOn (G : Finset Ω → Submodule R W) (A s : Finset Ω) : Prop :=
  ∀ c : Finset Ω → W, (∀ t ⊆ A, c t ∈ G (s ∪ t)) → (∀ t ⊆ A, coboundary c t = 0) →
    ∃ b : Finset Ω → W, (∀ t ⊆ A, b t ∈ G (s ∪ t)) ∧ ∀ t ⊆ A, coboundary b t = c t

/-- The augmented complex of all finite subsets, with values in `G t`, is exact. -/
def IsExact (G : Finset Ω → Submodule R W) : Prop :=
  ∀ c : Finset Ω → W, (∀ t, c t ∈ G t) → coboundary c = 0 →
    ∃ b : Finset Ω → W, (∀ t, b t ∈ G t) ∧ coboundary b = c

variable {G : Finset Ω → Submodule R W}

theorem coboundary_mem {A s : Finset Ω} (hG : Monotone G) {c : Finset Ω → W}
    (hc : ∀ t ⊆ A, c t ∈ G (s ∪ t)) {t : Finset Ω} (ht : t ⊆ A) : coboundary c t ∈ G (s ∪ t) :=
  sum_mem fun a _ => zsmul_mem (hG (Finset.union_subset_union_right (Finset.erase_subset a t))
    (hc _ ((Finset.erase_subset a t).trans ht))) _

/-- **Partition of unity**: if scalars with sum one bring the values on larger subsets back, then
the complex is exact. -/
theorem IsExactOn.of_partition {K : Type*} [Semiring K] [Module K W] {A s : Finset Ω}
    (h : ∀ c : Finset Ω → W, (∀ t ⊆ A, c t ∈ G (s ∪ t)) → ∃ g : Ω → K, ∑ a ∈ A, g a = 1 ∧
      ∀ a ∈ A, ∀ t ⊆ A, a ∉ t → g a • c (insert a t) ∈ G (s ∪ t)) : IsExactOn G A s := by
  intro c hc h0
  obtain ⟨g, hg, hgc⟩ := h c hc
  refine ⟨∑ a ∈ A, g a • shift a c, fun t ht => ?_, fun t ht => ?_⟩
  · rw [Finset.sum_apply]
    refine sum_mem fun a ha => ?_
    rw [Pi.smul_apply, shift]
    split_ifs with hat
    · rw [smul_zero]
      exact zero_mem _
    · rw [smul_comm]
      exact zsmul_mem (hgc a ha t ht hat) _
  · rw [coboundary_sum, Finset.sum_apply]
    conv_rhs => rw [← one_smul K (c t), ← hg, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [coboundary_smul, Pi.smul_apply]
    conv_rhs => rw [← coboundary_shift_add_shift_coboundary a c, Pi.add_apply]
    rw [shift_eq_zero (h0 _ (Finset.insert_subset ha ht)), add_zero]

/-- The extension by zero to the subsets that contain `a`. -/
theorem coboundary_ite (a : Ω) (f : Finset Ω → W) (t : Finset Ω) :
    coboundary (fun t => if a ∈ t then 0 else f t) t =
      if a ∈ t then FinsetComplex.sign a t • f (t.erase a) else coboundary f t := by
  split_ifs with ha
  · rw [coboundary, Finset.sum_eq_single a, if_neg (Finset.notMem_erase a t)]
    · intro b _ hb
      rw [if_pos (Finset.mem_erase.2 ⟨hb.symm, ha⟩), smul_zero]
    · exact fun h => absurd ha h
  · exact coboundary_congr fun b _ => if_neg fun h => ha (Finset.mem_of_mem_erase h)

/-- An element may be left out, if the complex over it is exact. -/
theorem IsExactOn.of_insert (hG : Monotone G) {A : Finset Ω} {a : Ω} (ha : a ∉ A)
    (h : IsExactOn G A {a}) (h' : IsExactOn G (insert a A) ∅) : IsExactOn G A ∅ := by
  intro c hc h0
  obtain ⟨e, he, hec⟩ := h c (fun t ht => hG (Finset.union_subset_union_left
    (Finset.empty_subset _)) (hc t ht)) h0
  obtain ⟨b, hb, hbe⟩ := h' (coboundary fun t => if a ∈ t then 0 else e t) (fun t ht => by
    rw [coboundary_ite]
    split_ifs with hat
    · have := he (t.erase a) (Finset.subset_insert_iff.1 ht)
      rw [Finset.singleton_union, Finset.insert_erase hat] at this
      rw [Finset.empty_union]
      exact zsmul_mem this _
    · have hA : t ⊆ A := (Finset.subset_insert_iff_of_notMem hat).1 ht
      rw [hec t hA]
      exact hc t hA) fun t _ => congrFun (coboundary_coboundary _) t
  refine ⟨b, fun t ht => hb t (ht.trans (Finset.subset_insert a A)), fun t ht => ?_⟩
  rw [hbe t (ht.trans (Finset.subset_insert a A)), coboundary_ite, if_neg fun h => ha (ht h),
    hec t ht]

/-- An element may be added, if the complex over it is exact. -/
theorem IsExactOn.insert (hG : Monotone G) {A : Finset Ω} {a : Ω} (ha : a ∉ A)
    (h : IsExactOn G A {a}) (h' : IsExactOn G A ∅) : IsExactOn G (insert a A) ∅ := by
  intro c hc h0
  have hA : ∀ t ⊆ A, t ⊆ Insert.insert a A := fun t ht => ht.trans (Finset.subset_insert a A)
  obtain ⟨b, hb, hbc⟩ := h' c (fun t ht => hc t (hA t ht)) fun t ht => h0 t (hA t ht)
  have hb' : ∀ t ⊆ Insert.insert a A, (if a ∈ t then 0 else b t) ∈ G (∅ ∪ t) := fun t ht => by
    split_ifs with hat
    · exact zero_mem _
    · exact hb t ((Finset.subset_insert_iff_of_notMem hat).1 ht)
  set c' := c - coboundary fun t => if a ∈ t then 0 else b t with hc'
  have h1 : ∀ t ⊆ Insert.insert a A, c' t ∈ G (∅ ∪ t) := fun t ht =>
    sub_mem (hc t ht) (coboundary_mem hG hb' ht)
  have h2 : ∀ t ⊆ A, c' t = 0 := fun t ht => by
    rw [hc', Pi.sub_apply, coboundary_ite, if_neg fun h => ha (ht h), hbc t ht, sub_self]
  have h3 : ∀ t ⊆ Insert.insert a A, coboundary c' t = 0 := fun t ht => by
    rw [hc', coboundary_sub, coboundary_coboundary, sub_zero, h0 t ht]
  have h4 : ∀ t ⊆ Insert.insert a A, coboundary (shift a c') t = c' t := fun t ht => by
    conv_rhs => rw [← coboundary_shift_add_shift_coboundary a c', Pi.add_apply]
    rw [shift_eq_zero (h3 _ (Finset.insert_subset (Finset.mem_insert_self a A) ht)), add_zero]
  obtain ⟨f, hf, hfc⟩ := h (shift a c') (fun t ht => by
    rw [shift, if_neg fun h => ha (ht h), Finset.singleton_union]
    have := h1 _ (Finset.insert_subset_insert a ht)
    rw [Finset.empty_union] at this
    exact zsmul_mem this _) fun t ht => (h4 t (hA t ht)).trans (h2 t ht)
  refine ⟨(fun t => if a ∈ t then 0 else b t) +
    (shift a c' - coboundary fun t => if a ∈ t then 0 else f t), fun t ht => ?_, fun t ht => ?_⟩
  · refine add_mem (hb' t ht) ?_
    rw [Pi.sub_apply, coboundary_ite]
    split_ifs with hat
    · rw [shift, if_pos hat, zero_sub]
      have := hf (t.erase a) (Finset.subset_insert_iff.1 ht)
      rw [Finset.singleton_union, Finset.insert_erase hat] at this
      rw [Finset.empty_union]
      exact neg_mem (zsmul_mem this _)
    · rw [hfc t ((Finset.subset_insert_iff_of_notMem hat).1 ht), sub_self]
      exact zero_mem _
  · rw [coboundary_add, coboundary_sub, coboundary_coboundary, sub_zero, Pi.add_apply, h4 t ht,
      hc', Pi.sub_apply, add_sub_cancel]

/-- **Change of the covering**: if the complexes over each element are exact for all subsets that
contain `A`, and for all subsets that contain `B`, then exactness for `A` implies exactness for
`B`. -/
theorem IsExactOn.of_covers (hG : Monotone G) {A B : Finset Ω}
    (hA : ∀ A', A ⊆ A' → ∀ a, IsExactOn G A' {a}) (hB : ∀ B', B ⊆ B' → ∀ b, IsExactOn G B' {b})
    (h : IsExactOn G A ∅) : IsExactOn G B ∅ := by
  have h₁ : ∀ B : Finset Ω, IsExactOn G (A ∪ B) ∅ := fun B => by
    induction B using Finset.induction_on with
    | empty => rwa [Finset.union_empty]
    | insert b B _ ih =>
      rw [Finset.union_insert]
      by_cases hb : b ∈ A ∪ B
      · rwa [Finset.insert_eq_of_mem hb]
      · exact (hA _ Finset.subset_union_left b).insert hG hb ih
  have h₂ : ∀ A : Finset Ω, IsExactOn G (A ∪ B) ∅ → IsExactOn G B ∅ := fun A => by
    induction A using Finset.induction_on with
    | empty => rw [Finset.empty_union]; exact id
    | insert a A _ ih =>
      intro h
      rw [Finset.insert_union] at h
      by_cases ha : a ∈ A ∪ B
      · exact ih (by rwa [Finset.insert_eq_of_mem ha] at h)
      · exact ih ((hB _ Finset.subset_union_right a).of_insert hG ha h)
  exact h₂ A (h₁ B)

/-- The coboundary commutes with the restriction to a part of the linear order. -/
theorem coboundary_map {ι : Type*} [LinearOrder ι] (f : ι ↪o Ω) (c : Finset Ω → W) (t : Finset ι) :
    coboundary c (t.map f.toEmbedding) = coboundary (fun t => c (t.map f.toEmbedding)) t := by
  rw [coboundary, coboundary, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : FinsetComplex.sign (f a) (t.map f.toEmbedding) = FinsetComplex.sign a t := by
    rw [FinsetComplex.sign, FinsetComplex.sign, Finset.filter_map, Finset.card_map]
    simp only [Function.comp_def, RelEmbedding.coe_toEmbedding, f.lt_iff_lt]
  rw [Finset.map_erase]
  exact congrArg (· • c ((t.map f.toEmbedding).erase (f a))) h

/-- Exactness on a part of the linear order. -/
theorem isExactOn_map_iff {ι : Type*} [LinearOrder ι] [Fintype ι] (f : ι ↪o Ω) :
    IsExactOn G (Finset.univ.map f.toEmbedding) ∅ ↔ IsExact fun t => G (t.map f.toEmbedding) := by
  have hf : ∀ (c : Finset ι → W) t,
      Function.extend (Finset.map f.toEmbedding) c 0 (t.map f.toEmbedding) = c t := fun c =>
    (Finset.map_injective f.toEmbedding).extend_apply c 0
  have hf' : ∀ c : Finset ι → W, (fun t => Function.extend (Finset.map f.toEmbedding) c 0
      (t.map f.toEmbedding)) = c := fun c => funext (hf c)
  refine ⟨fun h c hc h0 => ?_, fun h c hc h0 => ?_⟩
  · obtain ⟨b, hb, hbc⟩ := h (Function.extend (Finset.map f.toEmbedding) c 0) (fun u hu => by
      obtain ⟨t, -, rfl⟩ := Finset.subset_map_iff.1 hu
      rw [hf, Finset.empty_union]
      exact hc t) fun u hu => by
      obtain ⟨t, -, rfl⟩ := Finset.subset_map_iff.1 hu
      rw [coboundary_map, hf', h0, Pi.zero_apply]
    have ht : ∀ t : Finset ι, t.map f.toEmbedding ⊆ Finset.univ.map f.toEmbedding := fun t =>
      Finset.map_subset_map.2 (Finset.subset_univ t)
    refine ⟨fun t => b (t.map f.toEmbedding), fun t => ?_, funext fun t => ?_⟩
    · have := hb _ (ht t)
      rwa [Finset.empty_union] at this
    · rw [← coboundary_map, hbc _ (ht t), hf]
  · have ht : ∀ t : Finset ι, t.map f.toEmbedding ⊆ Finset.univ.map f.toEmbedding := fun t =>
      Finset.map_subset_map.2 (Finset.subset_univ t)
    obtain ⟨b, hb, hbc⟩ := h (fun t => c (t.map f.toEmbedding)) (fun t => by
      have := hc _ (ht t)
      rwa [Finset.empty_union] at this) (funext fun t => by
      rw [← coboundary_map, h0 _ (ht t), Pi.zero_apply])
    refine ⟨Function.extend (Finset.map f.toEmbedding) b 0, fun u hu => ?_, fun u hu => ?_⟩ <;>
      obtain ⟨t, -, rfl⟩ := Finset.subset_map_iff.1 hu
    · rw [hf, Finset.empty_union]
      exact hb t
    · rw [coboundary_map, hf', hbc]

end StatementNotions.GenusOne
