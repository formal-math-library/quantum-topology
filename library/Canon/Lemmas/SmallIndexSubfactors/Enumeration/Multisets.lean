import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Algebra.Order.Group.Multiset

/-!
# Listing the multisets over a list of candidates

One step of the enumeration of truncated principal graphs adds a multiset of new vertices, each
one described by its edges to the depth below. This file lists, by structural recursion only, the
multisets of bounded size over a list of candidates that pass a test closed under passing to
sub-multisets, and shows that the list is complete. It also turns an equality of multisets into
an enumeration of the vertices, for plain fibres and for fibres with an involution.

## Main results

* `SmallIndexSubfactors.Enumeration.exists_mem_multisets`: completeness of the list.
* `SmallIndexSubfactors.Enumeration.mem_multisets_filter`: candidates that no listed multiset
  uses may be dropped beforehand.
* `SmallIndexSubfactors.Enumeration.exists_list_map_eq`: a list with the multiset of values of a
  function on a finite type comes from an enumeration of that type.
* `SmallIndexSubfactors.Enumeration.exists_orbit_list`: the same for the orbits of an involution.
-/

namespace SmallIndexSubfactors.Enumeration

variable {α β : Type*}

/-- The lists obtained from `acc` by prepending copies of `b`, at most `f` of them, stopping at
the first list that fails the test `P`. -/
def grow (P : List β → Bool) (b : β) : ℕ → List β → List (List β)
  | 0, acc => [acc]
  | f + 1, acc => acc :: if P (b :: acc) then grow P b f (b :: acc) else []

/-- The lists of length at most `N` that prolong `acc` by candidates and pass the test `P` at
every stage, up to the order of their entries. -/
def multisets (P : List β → Bool) (N : ℕ) : List β → List β → List (List β)
  | [], acc => [acc]
  | b :: bs, acc => (grow P b (N - acc.length) acc).flatMap (multisets P N bs)

/-- `grow` reaches every number of copies whose stages pass the test. -/
theorem replicate_append_mem_grow {P : List β → Bool} {b : β} :
    ∀ {f j : ℕ} {acc : List β}, j ≤ f →
      (∀ i, 1 ≤ i → i ≤ j → P (List.replicate i b ++ acc) = true) →
      List.replicate j b ++ acc ∈ grow P b f acc
  | f, 0, acc, _, _ => by cases f <;> simp [grow]
  | 0, j + 1, _, hj, _ => absurd hj (by omega)
  | f + 1, j + 1, acc, hj, hP => by
    have h1 : P (b :: acc) = true := hP 1 le_rfl (by omega)
    have hmove : ∀ i, List.replicate i b ++ b :: acc = List.replicate (i + 1) b ++ acc :=
      fun i => by rw [List.replicate_succ', List.append_assoc]; rfl
    have h2 := replicate_append_mem_grow (f := f) (j := j) (acc := b :: acc) (by omega)
      fun i hi hij => by rw [hmove]; exact hP (i + 1) (by omega) (by omega)
    rw [hmove] at h2
    simp [grow, h1, h2]

/-- Completeness relative to a list already built. -/
theorem exists_mem_multisets_append {P : List β → Bool} {N : ℕ} :
    ∀ (cands acc : List β) (m : Multiset β), (∀ x ∈ m, x ∈ cands) →
      acc.length + Multiset.card m ≤ N →
      (∀ l : List β, (l : Multiset β) ≤ (acc : Multiset β) + m → P l = true) →
      ∃ l ∈ multisets P N cands acc, (l : Multiset β) = (acc : Multiset β) + m
  | [], acc, m, hm, _, _ => by
    have : m = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by simpa using hm x hx
    exact ⟨acc, by simp [multisets], by simp [this]⟩
  | b :: bs, acc, m, hm, hN, hP => by
    classical
    have hsplit : m = Multiset.replicate (m.count b) b + m.filter fun x => ¬ x = b := by
      refine Multiset.ext.2 fun a => ?_
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
      by_cases hab : b = a
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    have hmem : List.replicate (m.count b) b ++ acc ∈ grow P b (N - acc.length) acc := by
      refine replicate_append_mem_grow ?_ fun i _ hi => hP _ ?_
      · have := Multiset.count_le_card b m
        omega
      · rw [← Multiset.coe_add, Multiset.coe_replicate, add_comm]
        refine add_le_add le_rfl ?_
        exact Multiset.le_count_iff_replicate_le.1 hi
    have hsum : (↑(List.replicate (m.count b) b ++ acc) : Multiset β) +
        m.filter (fun x => ¬ x = b) = ↑acc + m := by
      conv_rhs => rw [hsplit]
      rw [← Multiset.coe_add, Multiset.coe_replicate, add_comm (Multiset.replicate _ b), add_assoc]
    obtain ⟨l, hl, hl'⟩ := exists_mem_multisets_append (P := P) (N := N) bs
      (List.replicate (m.count b) b ++ acc) (m.filter fun x => ¬ x = b)
      (fun x hx => by
        obtain ⟨hxm, hxb⟩ := Multiset.mem_filter.1 hx
        exact (List.mem_cons.1 (hm x hxm)).resolve_left hxb)
      (by
        have h := congrArg Multiset.card hsplit
        rw [Multiset.card_add, Multiset.card_replicate] at h
        rw [List.length_append, List.length_replicate]
        omega)
      (by rw [hsum]; exact hP)
    exact ⟨l, List.mem_flatMap.2 ⟨_, hmem, hl⟩, by rw [hl', hsum]⟩

/-- **Completeness.** A multiset of size at most `N` over the candidates, all of whose
sub-multisets pass the test, is listed. -/
theorem exists_mem_multisets {P : List β → Bool} {N : ℕ} {cands : List β} {m : Multiset β}
    (hm : ∀ x ∈ m, x ∈ cands) (hN : Multiset.card m ≤ N)
    (hP : ∀ l : List β, (l : Multiset β) ≤ m → P l = true) :
    ∃ l ∈ multisets P N cands [], (l : Multiset β) = m := by
  obtain ⟨l, hl, hl'⟩ := exists_mem_multisets_append cands [] m hm (by simpa using hN)
    (by simpa using hP)
  exact ⟨l, hl, by simpa using hl'⟩

/-- An element of `grow` prolongs `acc`, and is `acc` unless it holds the candidate. -/
theorem subset_of_mem_grow {P : List β → Bool} {b : β} :
    ∀ {f : ℕ} {acc g : List β}, g ∈ grow P b f acc → acc ⊆ g ∧ (g = acc ∨ b ∈ g)
  | 0, acc, g, h => by
    simp only [grow, List.mem_singleton] at h
    exact ⟨h ▸ List.Subset.refl _, Or.inl h⟩
  | f + 1, acc, g, h => by
    simp only [grow, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.Subset.refl _, Or.inl rfl⟩
    · split_ifs at h
      · obtain ⟨h1, -⟩ := subset_of_mem_grow h
        exact ⟨fun x hx => h1 (List.mem_cons_of_mem _ hx), Or.inr (h1 List.mem_cons_self)⟩
      · simp at h

/-- An element of `multisets` prolongs `acc`. -/
theorem subset_of_mem_multisets {P : List β → Bool} {N : ℕ} :
    ∀ {cands acc l : List β}, l ∈ multisets P N cands acc → acc ⊆ l
  | [], acc, l, h => by
    simp only [multisets, List.mem_singleton] at h
    exact h ▸ List.Subset.refl _
  | b :: bs, acc, l, h => by
    simp only [multisets, List.mem_flatMap] at h
    obtain ⟨g, hg, hl⟩ := h
    exact List.Subset.trans (subset_of_mem_grow hg).1 (subset_of_mem_multisets hl)

/-- A listed multiset whose entries all pass `p` is listed over the candidates that pass `p`. -/
theorem mem_multisets_filter {P : List β → Bool} {N : ℕ} (p : β → Bool) :
    ∀ {cands acc l : List β}, l ∈ multisets P N cands acc → (∀ x ∈ l, p x = true) →
      l ∈ multisets P N (cands.filter p) acc
  | [], acc, l, h, _ => h
  | b :: bs, acc, l, h, hp => by
    simp only [multisets, List.mem_flatMap] at h
    obtain ⟨g, hg, hl⟩ := h
    cases hb : p b with
    | true =>
      rw [List.filter_cons_of_pos hb]
      exact List.mem_flatMap.2 ⟨g, hg, mem_multisets_filter p hl hp⟩
    | false =>
      rw [List.filter_cons_of_neg (by simp [hb])]
      rcases (subset_of_mem_grow hg).2 with rfl | hmem
      · exact mem_multisets_filter p hl hp
      · have := hp b (subset_of_mem_multisets hl hmem)
        simp [hb] at this

/-- A list with the multiset of values of `key` on a finite type is `key` of an enumeration. -/
theorem exists_list_map_eq [Fintype α] (key : α → β) {l : List β}
    (h : (l : Multiset β) = (Finset.univ : Finset α).val.map key) :
    ∃ la : List α, la.Nodup ∧ (∀ a, a ∈ la) ∧ la.map key = l := by
  obtain ⟨lu, hlu⟩ : ∃ lu : List α, (lu : Multiset α) = (Finset.univ : Finset α).val :=
    ⟨_, Multiset.coe_toList _⟩
  have hnd : lu.Nodup := Multiset.coe_nodup.1 (hlu ▸ Finset.univ.nodup)
  have hall : ∀ a, a ∈ lu := fun a => Multiset.mem_coe.1 (hlu ▸ Finset.mem_univ a)
  rw [← hlu, Multiset.map_coe, Multiset.coe_eq_coe] at h
  obtain ⟨la, hla, hperm⟩ : ∃ la : List α, la.map key = l ∧ la.Perm lu := by
    clear hnd hall hlu
    induction l generalizing lu with
    | nil => exact ⟨[], rfl, (List.map_eq_nil_iff.1 h.nil_eq.symm) ▸ List.Perm.refl _⟩
    | cons b l ih =>
      classical
      obtain ⟨a, ha, hab⟩ := List.mem_map.1 (h.mem_iff.1 (List.mem_cons_self ..))
      have h' := h.trans ((List.perm_cons_erase ha).map key)
      rw [List.map_cons, hab, List.perm_cons] at h'
      obtain ⟨la, hla, hp⟩ := ih (lu.erase a) h'
      exact ⟨a :: la, by rw [List.map_cons, hab, hla],
        (hp.cons a).trans (List.perm_cons_erase ha).symm⟩
  exact ⟨la, hperm.nodup_iff.2 hnd, fun a => hperm.mem_iff.2 (hall a), hla⟩

/-- What one orbit of an involution records: the key of a fixed point, or the two keys. -/
def orbitUnit [DecidableEq α] (τ : α → α) (key : α → β) (v : α) : β ⊕ β × β :=
  if τ v = v then Sum.inl (key v) else Sum.inr (key v, key (τ v))

/-- The points of the orbit of an involution, `v` first. -/
def orbitList [DecidableEq α] (τ : α → α) (v : α) : List α :=
  if τ v = v then [v] else [v, τ v]

/-- A set of representatives of an involution can be chosen along any injective ranking. -/
theorem exists_orbit_reps [Fintype α] {τ : α → α} (hτ : ∀ v, τ (τ v) = v)
    (rank : α → ℕ) (hrank : Function.Injective rank) :
    ∃ R : Finset α, ∀ v, (v ∈ R ↔ rank v ≤ rank (τ v)) ∧
      (v ∈ R ∨ τ v ∈ R) ∧ (v ∈ R → τ v ∈ R → τ v = v) := by
  refine ⟨Finset.univ.filter fun v => rank v ≤ rank (τ v), fun v => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_self, hτ]
  exact ⟨Nat.le_total _ _, fun h h' => hrank (le_antisymm h' h)⟩

/-- **Orbits in order.** A list with the multiset of units of the orbits of an involution comes
from a list of representatives whose orbits, written out, enumerate the type. -/
theorem exists_orbit_list [DecidableEq α] {τ : α → α} (hτ : ∀ v, τ (τ v) = v)
    {R : Finset α} (hR : ∀ v, v ∈ R ∨ τ v ∈ R) (hR' : ∀ v ∈ R, τ v ∈ R → τ v = v)
    (key : α → β) {l : List (β ⊕ β × β)}
    (h : (l : Multiset (β ⊕ β × β)) = R.val.map (orbitUnit τ key)) :
    ∃ os : List α, os.map (orbitUnit τ key) = l ∧ (os.flatMap (orbitList τ)).Nodup ∧
      ∀ v, v ∈ os.flatMap (orbitList τ) := by
  obtain ⟨la, hnd, hall, hla⟩ := exists_list_map_eq
    (fun v : {v // v ∈ R} => orbitUnit τ key v) (l := l) (by
      rw [h, Finset.univ_eq_attach, Finset.attach_val]
      exact (Multiset.attach_map_val' _ _).symm)
  refine ⟨la.map Subtype.val, by rw [List.map_map]; exact hla, ?_, fun v => ?_⟩
  · have hnd' : (la.map Subtype.val).Nodup := hnd.map Subtype.val_injective
    have hsub : ∀ v ∈ la.map Subtype.val, v ∈ R := fun v hv => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
      exact w.2
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => ?_, hnd'.imp_of_mem fun {v w} hv hw hvw => ?_⟩
    · rw [orbitList]
      split_ifs with h
      · simp
      · simp [Ne.symm h]
    · intro x hx hx'
      have hx1 : x = v ∨ x = τ v := by
        rw [orbitList] at hx
        split_ifs at hx <;> simp at hx <;> tauto
      have hx2 : x = w ∨ x = τ w := by
        rw [orbitList] at hx'
        split_ifs at hx' <;> simp at hx' <;> tauto
      rcases hx1 with rfl | rfl <;> rcases hx2 with h2 | h2
      · exact hvw h2
      · exact hvw ((hR' w (hsub w hw) (h2 ▸ hsub _ hv)) ▸ h2)
      · exact hvw ((hR' v (hsub v hv) (h2 ▸ hsub _ hw)) ▸ h2)
      · exact hvw (by rw [← hτ v, h2, hτ])
  · rcases hR v with hv | hv
    · refine List.mem_flatMap.2 ⟨v, List.mem_map.2 ⟨⟨v, hv⟩, hall _, rfl⟩, ?_⟩
      rw [orbitList]
      split_ifs <;> simp
    · refine List.mem_flatMap.2 ⟨τ v, List.mem_map.2 ⟨⟨τ v, hv⟩, hall _, rfl⟩, ?_⟩
      rw [orbitList, hτ]
      split_ifs with h
      · exact List.mem_singleton.2 h
      · simp

end SmallIndexSubfactors.Enumeration
