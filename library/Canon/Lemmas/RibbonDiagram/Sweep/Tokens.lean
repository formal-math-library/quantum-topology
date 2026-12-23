import Canon.Lemmas.RibbonDiagram.Sweep.Sound

/-!
# Exact lists of histories

A list of histories of the label model is exact when it consists of the balanced histories, once
each.  The list of the empty picture is exact.
-/

universe u

namespace RibbonDiagramB

open SweepEvent

variable {C : Type u}

/-- A list of histories is exact when it has no repetition and consists of the balanced
histories. -/
theorem RegionState.exact_iff (r : RegionState) (cuts : List ℕ) (st : List LabelHist) :
    r.Exact cuts st ↔ st.Nodup ∧ ∀ h, h ∈ st ↔ r.Balanced cuts h := by
  unfold RegionState.Exact
  constructor
  · intro hE
    refine ⟨List.nodup_iff_count_le_one.mpr fun h => ?_, fun h => ?_⟩
    · rw [hE h]
      split_ifs <;> simp
    · rw [← List.count_pos_iff, hE h]
      split_ifs with hb <;> simp [hb]
  · rintro ⟨hnd, hmem⟩ h
    by_cases hb : r.Balanced cuts h
    · rw [if_pos hb]
      exact List.count_eq_one_of_mem hnd ((hmem h).mpr hb)
    · rw [if_neg hb]
      exact List.count_eq_zero_of_not_mem fun hm => hb ((hmem h).mp hm)

/-- The list of histories of the empty picture is exact. -/
theorem RegionState.exact_init : RegionState.init.Exact [] [([true], [])] := by
  rw [RegionState.exact_iff]
  refine ⟨List.nodup_singleton _, fun h => ?_⟩
  obtain ⟨l, s⟩ := h
  simp only [List.mem_singleton, Prod.mk.injEq, RegionState.Balanced, RegionState.init,
    List.length_singleton, List.length_nil, Nat.lt_one_iff, forall_eq, RegionState.tokens,
    RegionState.marks, RegionState.cutMarks, List.zip_nil_left, List.countP_nil, add_zero,
    List.length_eq_zero_iff]
  constructor
  · rintro ⟨rfl, rfl⟩
    simp
  · rintro ⟨hl, rfl, h1⟩
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
    cases b <;> simp_all

/-- A list made of lists without repetition, no element coming from two different members of
the list, has no repetition. -/
theorem nodup_flatMap_of_mem_inj {α β : Type*} {l : List α} {f : α → List β} (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hinj : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, b ∈ f a → b ∈ f a' → a = a') : (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, List.Pairwise.imp_of_mem ?_ hl⟩
  intro a a' ha ha' hne
  exact List.disjoint_left.mpr fun b hb hb' => hne (hinj a ha a' ha' b hb hb')

/-- A region that is already numbered is not known under the next free number. -/
theorem RegionState.WF.name_ne_fresh {r : RegionState} (hwf : r.WF) {b : ℕ} (hb : b < r.fresh) :
    r.name b ≠ r.name r.fresh := by
  rw [hwf.name_ge _ le_rfl]
  exact (hwf.name_lt b hb).ne

/-- Counting in two lists zipped piece by piece. -/
theorem countP_zip_append {α β : Type*} (P : α × β → Bool) {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h : l₁.length = m₁.length) :
    ((l₁ ++ l₂).zip (m₁ ++ m₂)).countP P = (l₁.zip m₁).countP P + (l₂.zip m₂).countP P := by
  rw [List.zip_append h, List.countP_append]

/-- A list with at least `q + 2` entries, cut after its first `q` entries. -/
theorem exists_eq_append_cons_cons {α : Type*} {l : List α} {q : ℕ} (h : q + 2 ≤ l.length) :
    ∃ pre a b post, pre.length = q ∧ l = pre ++ a :: b :: post ∧ l.take q = pre ∧
      l.drop q = a :: b :: post := by
  have h2 : 2 ≤ (l.drop q).length := by
    rw [List.length_drop]
    omega
  match hd : l.drop q, h2 with
  | a :: b :: post, _ =>
    refine ⟨l.take q, a, b, post, ?_, ?_, rfl, rfl⟩
    · rw [List.length_take]
      omega
    · rw [← hd, List.take_append_drop]

/-- A list with at least `q + 1` entries, cut after its first `q` entries. -/
theorem exists_eq_append_cons {α : Type*} {l : List α} {q : ℕ} (h : q + 1 ≤ l.length) :
    ∃ pre a post, pre.length = q ∧ l = pre ++ a :: post ∧ l.take q = pre ∧
      l.drop q = a :: post := by
  have h2 : 1 ≤ (l.drop q).length := by
    rw [List.length_drop]
    omega
  match hd : l.drop q, h2 with
  | a :: post, _ =>
    refine ⟨l.take q, a, post, ?_, ?_, rfl, rfl⟩
    · rw [List.length_take]
      omega
    · rw [← hd, List.take_append_drop]

/-- A list with at least `q + 3` entries, cut after its first `q` entries. -/
theorem exists_eq_append_cons_cons_cons {α : Type*} {l : List α} {q : ℕ}
    (h : q + 3 ≤ l.length) :
    ∃ pre a b c post, pre.length = q ∧ l = pre ++ a :: b :: c :: post ∧ l.take q = pre ∧
      l.drop q = a :: b :: c :: post := by
  have h2 : 3 ≤ (l.drop q).length := by
    rw [List.length_drop]
    omega
  match hd : l.drop q, h2 with
  | a :: b :: c :: post, _ =>
    refine ⟨l.take q, a, b, c, post, ?_, ?_, rfl, rfl⟩
    · rw [List.length_take]
      omega
    · rw [← hd, List.take_append_drop]

end RibbonDiagramB
