/-
The truncated double of a tetrahedron is a manifold.
-/
import Canon.Lemmas.Topology.SpineModels.AbstractLinks
import Canon.Lemmas.Topology.SpineModels.TruncatedDouble

/-!
# The truncated double is a manifold

## Main results

* `SpineModels.TruncatedDouble.isCombinatorialManifoldWithBoundary_whole`: the truncated double of a
  tetrahedron is a combinatorial 3-manifold with boundary.

This file contains lemmas and auxiliary definitions.
-/

open Geometry PreAbstractSimplicialComplex

namespace SpineModels.TruncatedDouble

/-- The label with a given number. -/
def label (n : ℕ) : Fin 12 × Option (Fin 4) :=
  (Fin.ofNat 12 (11 - n % 12), if n < 48 then some (Fin.ofNat 4 (n / 12)) else none)

/-- The labels and their numbers. -/
def numbering : Fin 12 × Option (Fin 4) ≃ Fin 60 where
  toFun v := Fin.ofNat 60 (12 * v.2.elim 4 Fin.val + (11 - v.1))
  invFun n := label n
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The labels with the given numbers are compatible. -/
def near (m n : ℕ) : Bool :=
  compatible (label m) (label n)

theorem near_comm (m n : ℕ) : near m n = near n m :=
  compatible_comm _ _

/-- The lists of `k` pairwise compatible numbers in the order of a given list. -/
def flags : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, l => l.tails.flatMap fun
    | [] => []
    | x :: t => (flags k (t.filter (near x))).map (x :: ·)

theorem mem_flags {k : ℕ} {l q : List ℕ} :
    q ∈ flags k l ↔ q.Sublist l ∧ q.Pairwise (near · ·) ∧ q.length = k := by
  induction k generalizing l q with
  | zero =>
    rw [flags, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; simp, fun h => h.2.2⟩
  | succ k ih =>
    rw [flags, List.mem_flatMap]
    constructor
    · rintro ⟨_ | ⟨x, t⟩, ht, hq⟩
      · simp at hq
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
        obtain ⟨hs, hn, rfl⟩ := ih.1 hp
        exact ⟨((hs.trans List.filter_sublist).cons_cons x).trans
          ((List.mem_tails _ _).1 ht).sublist,
          hn.cons fun y hy => (List.mem_filter.1 (hs.subset hy)).2, rfl⟩
    · rintro ⟨hs, hp, hk⟩
      obtain _ | ⟨x, q⟩ := q
      · simp at hk
      · obtain ⟨r, s, rfl, hx, hqs⟩ := List.cons_sublist_iff.1 hs
        obtain ⟨r, t, rfl⟩ := List.append_of_mem hx
        obtain ⟨hx, hp⟩ := List.pairwise_cons.1 hp
        refine ⟨x :: (t ++ s), by simp, List.mem_map_of_mem (ih.2 ⟨?_, hp, by simpa using hk⟩)⟩
        have := (hqs.trans (List.sublist_append_right t s)).filter (near x)
        rwa [List.filter_eq_self.2 hx] at this

/-- The numbers of labels which lie in a simplex. -/
def numbers : List ℕ := (List.range 60).filter fun x => near x x

theorem flags_spec : flags 5 numbers = [] ∧ ∀ k < 4, ∀ q ∈ flags k numbers,
    ∃ x ∈ numbers, ∀ y ∈ q, near x y ∧ x ≠ y := by
  decide +kernel

theorem mem_numbers {x : ℕ} : x ∈ numbers ↔ x < 60 ∧ near x x := by
  rw [numbers, List.mem_filter, List.mem_range]

theorem filter_mem_flags {b : Finset ℕ} (hb : ∀ x ∈ b, x < 60 ∧ ∀ y ∈ b, near x y) :
    numbers.filter (· ∈ b) ∈ flags b.card numbers := by
  have hmem : ∀ x, x ∈ numbers.filter (· ∈ b) ↔ x ∈ b := fun x => by
    rw [List.mem_filter, mem_numbers, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨(hb x h).1, (hb x h).2 x h⟩, h⟩⟩
  refine mem_flags.2 ⟨List.filter_sublist, List.pairwise_of_forall_mem_list fun x hx y hy =>
    (hb x ((hmem x).1 hx)).2 y ((hmem y).1 hy), ?_⟩
  have hn : numbers.Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  exact congrArg _ (Finset.ext fun x => List.mem_toFinset.trans (hmem x))

/-- Each simplex is a face of a tetrahedron. -/
theorem exists_flag {b : Finset ℕ} (hb : ∀ x ∈ b, x < 60 ∧ ∀ y ∈ b, near x y) :
    ∃ q ∈ flags 4 numbers, ∀ x ∈ b, x ∈ q := by
  have hbn : ∀ x ∈ b, x ∈ numbers.filter (· ∈ b) := fun x hx => by
    simp [mem_numbers, hx, (hb x hx).1, (hb x hx).2 x hx]
  obtain h | h | h := lt_trichotomy b.card 4
  · obtain ⟨x, hx, hxb⟩ := flags_spec.2 _ h _ (filter_mem_flags hb)
    rw [mem_numbers] at hx
    have : 4 - (insert x b).card < 4 - b.card := by
      rw [Finset.card_insert_of_notMem fun h => (hxb x (hbn x h)).2 rfl]
      omega
    obtain ⟨q, hq, hbq⟩ := exists_flag (b := insert x b) (by
      simp only [Finset.forall_mem_insert]
      exact ⟨⟨hx.1, hx.2, fun y hy => (hxb y (hbn y hy)).1⟩, fun y hy =>
        ⟨(hb y hy).1, near_comm x y ▸ (hxb y (hbn y hy)).1, (hb y hy).2⟩⟩)
    exact ⟨q, hq, fun y hy => hbq y (Finset.mem_insert_of_mem hy)⟩
  · exact ⟨_, h ▸ filter_mem_flags hb, hbn⟩
  · obtain ⟨c, hc, h⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
    have := filter_mem_flags fun x hx => ⟨(hb x (hc hx)).1, fun y hy => (hb x (hc hx)).2 y (hc hy)⟩
    simp [h, flags_spec.1] at this
termination_by 4 - b.card

/-- **The truncated double is a combinatorial 3-manifold with boundary.** -/
theorem isCombinatorialManifoldWithBoundary_whole :
    (realise whole).IsCombinatorialManifoldWithBoundary 3 := by
  have hlabel : ∀ i, label (numbering i) = i := numbering.symm_apply_apply
  refine isCombinatorialManifoldWithBoundary_realise (Q := flags 4 numbers) numbering
    (fun a => ⟨fun ⟨hne, ha, _⟩ => ⟨hne, ?_⟩, fun ⟨hne, q, hq, haq⟩ => ⟨hne, ?_, by simp⟩⟩)
    (fun q hq m hm => (mem_numbers.1 ((mem_flags.1 hq).1.subset hm)).1) ?_
  · obtain ⟨q, hq, h⟩ := exists_flag (b := a.image fun i => (numbering i : ℕ)) (by
      simp only [Finset.forall_mem_image, near, hlabel]
      exact fun i hi => ⟨(numbering i).2, ha i hi⟩)
    exact ⟨q, hq, fun i hi => h _ (Finset.mem_image_of_mem _ hi)⟩
  · obtain ⟨hs, hp, -⟩ := mem_flags.1 hq
    have : Std.Symm (near · ·) := ⟨fun x y h => near_comm x y ▸ h⟩
    have hn := hp.forall_of_forall fun x hx => (mem_numbers.1 (hs.subset hx)).2
    exact fun v hv w hw => by simpa only [near, hlabel] using hn (haq v hv) (haq w hw)
  · decide +kernel

end SpineModels.TruncatedDouble
