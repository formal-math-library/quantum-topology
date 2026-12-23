import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.BackMultisets

/-!
# The stages of a listed multiset

A list of `multisets` is prolonged at the front, so its stages are its suffixes; it is also a
list of `backMultisets` over the candidates in the reverse order, whose stages are its prefixes.

## Main results

* `FarTopology.Subf.stages_of_mem_multisets`: the stages of a listed multiset pass the test.
* `FarTopology.Subf.mem_multisets_of_stages`: a multiset with passing stages is listed.
* `FarTopology.Subf.mem_cands_of_mem_multisets`: the entries are candidates.
* `FarTopology.Subf.mem_backMultisets`: listing from the last candidate with pruning is complete.
-/

open SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

variable {β : Type*} {P P' : List β → Bool} {N : ℕ}

/-- A list of `grow` consists of copies of the candidate before `acc`. -/
theorem exists_of_mem_grow {b : β} : ∀ {f : ℕ} {acc g : List β}, g ∈ grow P b f acc →
    ∃ j ≤ f, g = List.replicate j b ++ acc ∧
      ∀ i, 1 ≤ i → i ≤ j → P (List.replicate i b ++ acc) = true
  | 0, acc, g, h => by
    simp only [grow, List.mem_singleton] at h
    exact ⟨0, le_rfl, by simp [h], fun i hi hi' => absurd hi' (by omega)⟩
  | f + 1, acc, g, h => by
    simp only [grow, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by omega, by simp, fun i hi hi' => absurd hi' (by omega)⟩
    split_ifs at h with hP
    · obtain ⟨j, hj, rfl, hs⟩ := exists_of_mem_grow h
      have hmove : ∀ i, List.replicate i b ++ b :: acc = List.replicate (i + 1) b ++ acc :=
        fun i => by rw [List.replicate_succ', List.append_assoc]; rfl
      refine ⟨j + 1, by omega, hmove j, fun i hi hi' => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using hP
      · rw [← hmove]
        exact hs i hi0 (by omega)
    · simp at h

/-- A listed multiset ends in the list it prolongs. -/
theorem suffix_of_mem_multisets :
    ∀ {cands acc l : List β}, l ∈ multisets P N cands acc → acc <:+ l
  | [], acc, l, h => by
    simp only [multisets, List.mem_singleton] at h
    exact h ▸ List.suffix_refl _
  | b :: bs, acc, l, h => by
    simp only [multisets, List.mem_flatMap] at h
    obtain ⟨g, hg, hl⟩ := h
    obtain ⟨j, -, rfl, -⟩ := exists_of_mem_grow hg
    exact (List.suffix_append _ _).trans (suffix_of_mem_multisets hl)

/-- **The stages of a listed multiset pass the test.** -/
theorem stages_of_mem_multisets : ∀ {cands acc l t : List β}, l ∈ multisets P N cands acc →
    t <:+ l → acc.length < t.length → P t = true
  | [], acc, l, t, h, ht, hlen => by
    simp only [multisets, List.mem_singleton] at h
    have := (h ▸ ht.length_le : t.length ≤ acc.length)
    omega
  | b :: bs, acc, l, t, h, ht, hlen => by
    simp only [multisets, List.mem_flatMap] at h
    obtain ⟨g, hg, hl⟩ := h
    by_cases hgt : g.length < t.length
    · exact stages_of_mem_multisets hl ht hgt
    obtain ⟨j, -, rfl, hs⟩ := exists_of_mem_grow hg
    simp only [List.length_append, List.length_replicate, not_lt] at hgt
    have hsuf : List.replicate (t.length - acc.length) b ++ acc <:+ l := by
      refine List.IsSuffix.trans ?_ (suffix_of_mem_multisets hl)
      rw [show j = (j - (t.length - acc.length)) + (t.length - acc.length) by omega,
        List.replicate_add, List.append_assoc]
      exact List.suffix_append _ _
    rw [List.IsSuffix.eq_of_length (List.suffix_of_suffix_length_le ht hsuf (by simp; omega))
      (by simp; omega)]
    exact hs _ (by omega) (by omega)

/-- **A listed multiset is listed by every test that its stages pass.** -/
theorem mem_multisets_of_stages : ∀ {cands acc l : List β}, l ∈ multisets P N cands acc →
    (∀ t, t <:+ l → acc.length < t.length → P' t = true) → l ∈ multisets P' N cands acc
  | [], acc, l, h, _ => h
  | b :: bs, acc, l, h, hP => by
    simp only [multisets, List.mem_flatMap] at h ⊢
    obtain ⟨g, hg, hl⟩ := h
    obtain ⟨j, hj, rfl, -⟩ := exists_of_mem_grow hg
    refine ⟨_, replicate_append_mem_grow hj fun i hi hij => hP _ ?_ (by simp; omega), ?_⟩
    · refine List.IsSuffix.trans ?_ (suffix_of_mem_multisets hl)
      rw [show j = (j - i) + i by omega, List.replicate_add, List.append_assoc]
      exact List.suffix_append _ _
    · exact mem_multisets_of_stages hl fun t ht hlen => hP t ht (by simp at hlen; omega)

/-- **The entries of a listed multiset are candidates.** -/
theorem mem_cands_of_mem_multisets : ∀ {cands acc l : List β} {x : β},
    l ∈ multisets P N cands acc → x ∈ l → x ∈ acc ∨ x ∈ cands
  | [], acc, l, x, h, hx => by
    simp only [multisets, List.mem_singleton] at h
    exact Or.inl (h ▸ hx)
  | b :: bs, acc, l, x, h, hx => by
    simp only [multisets, List.mem_flatMap] at h
    obtain ⟨g, hg, hl⟩ := h
    obtain ⟨j, -, rfl, -⟩ := exists_of_mem_grow hg
    rcases mem_cands_of_mem_multisets hl hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inr (List.eq_of_mem_replicate hx ▸ List.mem_cons_self)
      · exact Or.inl hx
    · exact Or.inr (List.mem_cons_of_mem _ hx)

/-- A listed multiset has at most `N` entries. -/
theorem length_le_of_mem_multisets : ∀ {cands acc l : List β}, l ∈ multisets P N cands acc →
    acc.length ≤ N → l.length ≤ N
  | [], acc, l, h, hN => by
    simp only [multisets, List.mem_singleton] at h
    exact h ▸ hN
  | b :: bs, acc, l, h, hN => by
    simp only [multisets, List.mem_flatMap] at h
    obtain ⟨g, hg, hl⟩ := h
    obtain ⟨j, hj, rfl, -⟩ := exists_of_mem_grow hg
    exact length_le_of_mem_multisets hl (by simp; omega)

/-- `backGrow` reaches every number of copies whose stages pass the test. -/
theorem append_replicate_mem_backGrow {b : β} : ∀ {f j : ℕ} {acc : List β}, j ≤ f →
    (∀ i, 1 ≤ i → i ≤ j → P (acc ++ List.replicate i b) = true) →
    acc ++ List.replicate j b ∈ backGrow P b f acc
  | f, 0, acc, _, _ => by cases f <;> simp [backGrow]
  | 0, j + 1, _, hj, _ => absurd hj (by omega)
  | f + 1, j + 1, acc, hj, hP => by
    have h1 : P (acc ++ [b]) = true := hP 1 le_rfl (by omega)
    have h2 := append_replicate_mem_backGrow (f := f) (j := j) (acc := acc ++ [b]) (by omega)
      fun i hi hij => by
        rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
        exact hP (i + 1) (by omega) (by omega)
    rw [List.append_assoc, List.singleton_append, ← List.replicate_succ] at h2
    simp [backGrow, h1, h2]

variable {P₀ : List β → Bool} {R : List β → List β → Bool}

/-- Completeness of `backMultisets`, relative to the candidates after those of `multisets`. -/
theorem mem_backMultisets_append {l : List β}
    (hP : ∀ p, p <+: l → p ≠ [] → P p = true)
    (hR : ∀ rem p d, l = p ++ d → (∀ x ∈ d, x ∈ rem) → R rem p = true) :
    ∀ {cands acc rest : List β}, l ∈ multisets P₀ N cands acc → acc.length ≤ N →
      (∀ x ∈ acc, x ∈ rest) → (∀ p, l = p ++ acc → l ∈ backMultisets P R N rest p) →
      l ∈ backMultisets P R N (cands.reverse ++ rest) []
  | [], acc, rest, h, _, _, hk => by
    simp only [multisets, List.mem_singleton] at h
    exact hk [] h
  | b :: bs, acc, rest, h, hN, hsub, hk => by
    simp only [multisets, List.mem_flatMap] at h
    obtain ⟨g, hg, hl⟩ := h
    obtain ⟨j, hj, rfl, -⟩ := exists_of_mem_grow hg
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hsub' : ∀ x ∈ List.replicate j b ++ acc, x ∈ b :: rest := fun x hx =>
      (List.mem_append.1 hx).elim (fun h => List.eq_of_mem_replicate h ▸ List.mem_cons_self)
        fun h => List.mem_cons_of_mem _ (hsub x h)
    refine mem_backMultisets_append hP hR hl (by simp; omega) hsub' fun p hp => ?_
    have hlen := length_le_of_mem_multisets hl (by simp; omega)
    rw [backMultisets, if_pos (hR _ p _ hp hsub'), List.mem_flatMap]
    refine ⟨p ++ List.replicate j b, append_replicate_mem_backGrow ?_ fun i hi hij => hP _ ?_ ?_,
      hk _ (by rw [hp, List.append_assoc])⟩
    · rw [hp] at hlen
      simp at hlen
      omega
    · refine List.IsPrefix.trans ?_ (⟨acc, by rw [hp, List.append_assoc]⟩ :
        p ++ List.replicate j b <+: l)
      rw [show j = i + (j - i) by omega, List.replicate_add, ← List.append_assoc]
      exact List.prefix_append _ _
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp

/-- **Listing from the last candidate is complete**, with the test `P` on the stages and `R` on
the stages with the candidates that may still follow. -/
theorem mem_backMultisets {l cands : List β} (h : l ∈ multisets P₀ N cands [])
    (hP : ∀ p, p <+: l → p ≠ [] → P p = true)
    (hR : ∀ rem p d, l = p ++ d → (∀ x ∈ d, x ∈ rem) → R rem p = true) :
    l ∈ backMultisets P R N cands.reverse [] := by
  have := mem_backMultisets_append hP hR h (Nat.zero_le _) (rest := []) (by simp) fun p hp => by
    rw [List.append_nil] at hp
    subst hp
    simp [backMultisets, hR [] l [] (by simp) (by simp)]
  simpa using this

end FarTopology.Subf
