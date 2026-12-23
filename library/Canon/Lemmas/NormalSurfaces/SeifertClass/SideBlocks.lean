/-
The sides of a word made of blocks.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldComplex
import Mathlib.Data.List.Nodup

/-!
# Relators made of blocks

When the relator of an orbifold group is a row of blocks in disjoint sets of generators, as
`x_0 ⋯ x_{r-1}` followed by commutators or squares, the sides of one generator are those in its
block moved by the prefix. So the hypotheses on sides are checked in one block at a time.

## Main results

* `sides_of_blocks`: the three hypotheses on sides from the blocks.
-/

namespace NormalSurfaces.SeifertClass

variable {Q : Type*} [Group Q] {n r : ℕ} {gen : Fin n → Q}

/-- The product of two words. -/
theorem wordValue_append {H : Type*} [Group H] (f : Fin n → H) (M N : List (Fin n × Bool)) :
    wordValue f (M ++ N) = wordValue f M * wordValue f N := by
  simp [wordValue]

/-- The sides of a word are its letters. -/
theorem snd_mem_of_mem_sides {M : List (Fin n × Bool)} {e : Q × Fin n × Bool}
    (h : e ∈ sides gen M) : e.2 ∈ M := by
  induction M generalizing e with
  | nil => simp [sides] at h
  | cons l M ih =>
    simp only [sides, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨e', he', rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (e := e') he')

/-- The sides along two words in a row. -/
theorem sides_append (M N : List (Fin n × Bool)) : sides gen (M ++ N) =
    sides gen M ++ (sides gen N).map fun e => (wordValue gen M * e.1, e.2) := by
  induction M with
  | nil => simp [sides, wordValue]
  | cons l M ih =>
    simp [sides, ih, wordValue, Function.comp_def, mul_assoc]

/-- No side of a generator that does not occur. -/
theorem filter_sides_eq_nil {M : List (Fin n × Bool)} {j : Fin n} (h : ∀ l ∈ M, l.1 ≠ j) :
    (sides gen M).filter (fun s => s.2.1 = j) = [] :=
  List.filter_eq_nil_iff.2 fun e he => by simpa using h _ (snd_mem_of_mem_sides he)

variable {ι : Type*} {idx : List ι} {owner : Fin n → ι} {block : ι → List (Fin n × Bool)}
  {cone : Fin r → Fin n}

/-- The sides of one generator, in its block. -/
theorem filter_sides_flatMap (hnodup : idx.Nodup) (hown : ∀ t, ∀ l ∈ block t, owner l.1 = t)
    {pre post : List ι} {t : ι} (hsplit : idx = pre ++ t :: post) {j : Fin n}
    (hj : owner j = t) :
    (sides gen (idx.flatMap block)).filter (fun s => s.2.1 = j) =
      ((sides gen (block t)).filter fun s => s.2.1 = j).map
        fun e => (wordValue gen (pre.flatMap block) * e.1, e.2) := by
  subst hsplit
  have hnot : ∀ l, l = pre ∨ l = post → ∀ x ∈ l.flatMap block, x.1 ≠ j := by
    intro l hl x hx e
    obtain ⟨t', ht', hx'⟩ := List.mem_flatMap.1 hx
    have := hown t' x hx'
    rw [e, hj] at this
    subst this
    rw [List.nodup_append, List.nodup_cons] at hnodup
    rcases hl with rfl | rfl
    · exact hnodup.2.2 _ ht' _ List.mem_cons_self rfl
    · exact hnodup.2.1.1 ht'
  rw [List.flatMap_append, List.flatMap_cons, sides_append, sides_append, List.map_append,
    List.filter_append, List.filter_append, filter_sides_eq_nil (hnot pre (.inl rfl))]
  simp only [List.nil_append, List.filter_map, Function.comp_def,
    filter_sides_eq_nil (hnot post (.inr rfl)), List.map_nil, List.append_nil]

/-- **The hypotheses on sides, from the blocks.** -/
theorem sides_of_blocks (hnodup : idx.Nodup) (hall : ∀ j, owner j ∈ idx)
    (hown : ∀ t, ∀ l ∈ block t, owner l.1 = t)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hfree : ∀ j, j ∉ Set.range cone →
      ∃ e e', (sides gen (block (owner j))).filter (fun s => s.2.1 = j) = [e, e'])
    (hcone : ∀ i, ∃ e,
      (sides gen (block (owner (cone i)))).filter (fun s => s.2.1 = cone i) = [e])
    (hlocal : ∀ (K : Subgroup Q) (t : ι),
      (∀ j e e', owner j = t → j ∉ Set.range cone →
        (sides gen (block t)).filter (fun s => s.2.1 = j) = [e, e'] → e.1 * e'.1⁻¹ ∈ K) →
      (∀ i e, owner (cone i) = t →
        (sides gen (block t)).filter (fun s => s.2.1 = cone i) = [e] →
          e.1 * gen (cone i) * e.1⁻¹ ∈ K) →
      ∀ j, owner j = t → gen j ∈ K) :
    (∀ j, j ∉ Set.range cone →
      ∃ e e', (sides gen (idx.flatMap block)).filter (fun s => s.2.1 = j) = [e, e']) ∧
    (∀ i, ∃ e, (sides gen (idx.flatMap block)).filter (fun s => s.2.1 = cone i) = [e]) ∧
    Subgroup.closure {x : Q | (∃ j e e', j ∉ Set.range cone ∧
      (sides gen (idx.flatMap block)).filter (fun s => s.2.1 = j) = [e, e'] ∧
        x = e.1 * e'.1⁻¹) ∨
      ∃ i e, (sides gen (idx.flatMap block)).filter (fun s => s.2.1 = cone i) = [e] ∧
        x = e.1 * gen (cone i) * e.1⁻¹} = ⊤ := by
  have hat : ∀ j, ∃ P, (sides gen (idx.flatMap block)).filter (fun s => s.2.1 = j) =
      ((sides gen (block (owner j))).filter fun s => s.2.1 = j).map
        fun e => (P * e.1, e.2) := fun j => by
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (hall j)
    exact ⟨_, filter_sides_flatMap hnodup hown hsplit rfl⟩
  refine ⟨fun j hj => ?_, fun i => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := hat j
    obtain ⟨e, e', he⟩ := hfree j hj
    exact ⟨_, _, by rw [hP, he]; rfl⟩
  · obtain ⟨P, hP⟩ := hat (cone i)
    obtain ⟨e, he⟩ := hcone i
    exact ⟨_, by rw [hP, he]; rfl⟩
  set K := Subgroup.closure {x : Q | (∃ j e e', j ∉ Set.range cone ∧
      (sides gen (idx.flatMap block)).filter (fun s => s.2.1 = j) = [e, e'] ∧
        x = e.1 * e'.1⁻¹) ∨
      ∃ i e, (sides gen (idx.flatMap block)).filter (fun s => s.2.1 = cone i) = [e] ∧
        x = e.1 * gen (cone i) * e.1⁻¹} with hK
  have key : ∀ pre post : List ι, idx = pre ++ post → ∀ j, owner j ∈ pre → gen j ∈ K := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil => simp
    | append_singleton pre t ih =>
      intro post hsplit
      rw [List.append_assoc, List.singleton_append] at hsplit
      have hpre := ih (t :: post) hsplit
      have hP : wordValue gen (pre.flatMap block) ∈ K := by
        refine list_prod_mem fun x hx => ?_
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
        obtain ⟨t', ht', hl'⟩ := List.mem_flatMap.1 hl
        have := hpre l.1 (by rwa [hown t' l hl'])
        unfold letterValue
        split
        · exact this
        · exact inv_mem this
      set P := wordValue gen (pre.flatMap block)
      intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · exact hpre j hj
      refine hlocal K t (fun j e e' ho hc he => ?_) (fun i e ho he => ?_) j
        (List.mem_singleton.1 hj)
      · have hmem : P * e.1 * (P * e'.1)⁻¹ ∈ K := Subgroup.subset_closure <| Or.inl
          ⟨j, (P * e.1, e.2), (P * e'.1, e'.2), hc,
            by rw [filter_sides_flatMap hnodup hown hsplit ho, he]; rfl, rfl⟩
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hP) hmem) hP
      · have hmem : P * e.1 * gen (cone i) * (P * e.1)⁻¹ ∈ K := Subgroup.subset_closure <| Or.inr
          ⟨i, (P * e.1, e.2), by rw [filter_sides_flatMap hnodup hown hsplit ho, he]; rfl, rfl⟩
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hP) hmem) hP
  refine top_le_iff.1 (hgen.symm.le.trans ((Subgroup.closure_le _).2 ?_))
  rintro _ ⟨j, rfl⟩
  exact key idx [] (List.append_nil _).symm j (hall j)

end NormalSurfaces.SeifertClass
