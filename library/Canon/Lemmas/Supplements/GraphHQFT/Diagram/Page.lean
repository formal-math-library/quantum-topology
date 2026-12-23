/-
The slots of the boxes and strands on a page.
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation

/-!
# The slots on a page

A page is a list of boxes and of strands that pass, each of which takes some slots.

## Main definitions and results

* `Supplements.GraphHQFT.slotStart`: the first slot of an entry of a page.
* `Supplements.GraphHQFT.exists_entry`: every slot belongs to an entry.
* `Supplements.GraphHQFT.slotStart_congr`: if the same slots are free of boxes on both edges of
  a page, every strand that passes has one slot.
* `Supplements.GraphHQFT.getElem?_pageLabels`: the labels of an entry.
* `Supplements.GraphHQFT.eq_of_pageLabels_eq`: a labelled page is determined by its row.
-/

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

variable {κ α : Type*} (w : κ → ℕ) (boxes : List (Option κ))

/-- The first slot of the entry `q` of a page, where the box `c` takes `w c` slots. -/
def slotStart (q : ℕ) : ℕ :=
  ((boxes.take q).map fun a => a.elim 1 w).sum

variable {boxes}

/-- The next entry starts behind the slots of the entry `q`. -/
theorem slotStart_succ {q : ℕ} {a : Option κ} (h : boxes[q]? = some a) :
    slotStart w boxes (q + 1) = slotStart w boxes q + a.elim 1 w := by
  rw [slotStart, List.take_add_one, h]
  simp [slotStart]

/-- The entries of a page stand from left to right. -/
theorem slotStart_mono : Monotone (slotStart w boxes) :=
  monotone_nat_of_le_succ fun q => by
    rcases h : boxes[q]? with _ | a
    · rw [slotStart, slotStart, List.take_add_one, h]
      simp
    · rw [slotStart_succ w h]
      exact Nat.le_add_right _ _

/-- The entries of a page take all its slots. -/
theorem slotStart_length :
    slotStart w boxes boxes.length = (boxes.map fun a => a.elim 1 w).sum := by
  rw [slotStart, List.take_length]

variable (boxes) in
/-- Every slot belongs to an entry of the page. -/
theorem exists_entry {i : ℕ} (hi : i < (boxes.map fun a => a.elim 1 w).sum) :
    ∃ q a, boxes[q]? = some a ∧ slotStart w boxes q ≤ i ∧
      i < slotStart w boxes q + a.elim 1 w := by
  classical
  rw [← slotStart_length] at hi
  have h : ∃ q, i < slotStart w boxes q := ⟨_, hi⟩
  obtain ⟨q, hq⟩ : ∃ q, Nat.find h = q + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec h
    rw [h0] at this
    simp [slotStart] at this
  have hlt := Nat.find_spec h
  have hle := Nat.find_min h (m := q) (by omega)
  rw [hq] at hlt
  rcases ha : boxes[q]? with _ | a
  · rw [slotStart, List.take_add_one, ha] at hlt
    exact (hle (by simpa [slotStart] using hlt)).elim
  · exact ⟨q, a, ha, not_lt.1 hle, by rwa [slotStart_succ w ha] at hlt⟩

/-- Different entries take different slots. -/
theorem entry_unique {q q' i : ℕ} {a a' : Option κ} (h : boxes[q]? = some a)
    (h' : boxes[q']? = some a')
    (hi : slotStart w boxes q ≤ i ∧ i < slotStart w boxes q + a.elim 1 w)
    (hi' : slotStart w boxes q' ≤ i ∧ i < slotStart w boxes q' + a'.elim 1 w) : q = q' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := slotStart_mono w (boxes := boxes) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one, slotStart_succ w h] at this
    omega
  · have := slotStart_mono w (boxes := boxes) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one, slotStart_succ w h'] at this
    omega

/-- **A strand that passes keeps its slot** if the same slots are free of boxes on both edges. -/
theorem slotStart_congr {w₀ w₁ : κ → ℕ}
    (h : ∀ i, (∃ q, boxes[q]? = some none ∧ slotStart w₀ boxes q = i) ↔
      ∃ q, boxes[q]? = some none ∧ slotStart w₁ boxes q = i) {q : ℕ}
    (hq : boxes[q]? = some none) : slotStart w₀ boxes q = slotStart w₁ boxes q := by
  have key {w₀ w₁ : κ → ℕ} {q : ℕ} (hq : boxes[q]? = some none)
      (ih : ∀ q' < q, boxes[q']? = some none → slotStart w₀ boxes q' = slotStart w₁ boxes q')
      (h : ∀ i, (∃ q, boxes[q]? = some none ∧ slotStart w₀ boxes q = i) →
        ∃ q, boxes[q]? = some none ∧ slotStart w₁ boxes q = i) :
      slotStart w₁ boxes q ≤ slotStart w₀ boxes q := by
    obtain ⟨q', hq', he⟩ := h _ ⟨q, hq, rfl⟩
    rw [← he]
    refine slotStart_mono w₁ (not_lt.1 fun hlt => ?_)
    have h₁ := slotStart_mono w₀ (boxes := boxes) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one, slotStart_succ w₀ hq', ih q' hlt hq', he] at h₁
    simp at h₁
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    exact le_antisymm (key hq (fun q' hlt hq' => (ih q' hlt hq').symm) fun i => (h i).2)
      (key hq ih fun i => (h i).1)

section Box

variable [DecidableEq κ]

/-- The first slot of a box. -/
theorem slotsBefore_eq {c : κ} {q : ℕ} (h : boxes[q]? = some (some c))
    (hu : ∃! i : ℕ, boxes[i]? = some (some c)) :
    slotsBefore w boxes c = slotStart w boxes q := by
  have hl : leftBoxes boxes c = boxes.take q := by
    have hq : q < boxes.length := (List.getElem?_eq_some_iff.1 h).1
    have hd : boxes = boxes.take q ++ some c :: boxes.drop (q + 1) := by
      conv_lhs => rw [← List.take_append_drop q boxes, List.drop_eq_getElem_cons hq]
      rw [(List.getElem?_eq_some_iff.1 h).2]
    have ht : ∀ a ∈ boxes.take q, (a ≠ some c : Bool) = true := fun a ha => by
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      rintro rfl
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem ha
      rw [List.getElem_take] at e
      rw [List.length_take] at hj
      have := hu.unique h (List.getElem?_eq_some_iff.2 ⟨by omega, e⟩)
      omega
    rw [leftBoxes]
    conv_lhs => rw [hd]
    rw [List.takeWhile_append_of_pos ht]
    simp
  rw [slotsBefore, hl, slotStart]

end Box

/-- The labels of an entry of a page. -/
theorem getElem?_pageLabels {l : κ → List α} (hl : ∀ c, (l c).length = w c) :
    ∀ (page : List (κ ⊕ α)) {q j : ℕ} {a : κ ⊕ α}, page[q]? = some a →
      j < a.getLeft?.elim 1 w →
      (pageLabels l page)[slotStart w (page.map Sum.getLeft?) q + j]? =
        (Sum.elim l (fun b => [b]) a)[j]?
  | [], _, _, _, h, _ => by simp at h
  | b :: r, 0, j, a, h, hj => by
    obtain rfl : b = a := by simpa using h
    rw [pageLabels, List.flatMap_cons, List.getElem?_append_left]
    · simp [slotStart]
    · cases b <;> simpa [slotStart, hl] using hj
  | b :: r, q + 1, j, a, h, hj => by
    have h' : r[q]? = some a := by simpa using h
    have hs : slotStart w ((b :: r).map Sum.getLeft?) (q + 1) =
        (Sum.elim l (fun b => [b]) b).length + slotStart w (r.map Sum.getLeft?) q := by
      cases b <;> simp [slotStart, hl]
    rw [pageLabels, List.flatMap_cons, hs, add_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact getElem?_pageLabels hl r h' hj

/-- **A labelled page is determined by its row** of labels and its boxes. -/
theorem eq_of_pageLabels_eq {l l' : κ → List α} (hl : ∀ c, (l c).length = (l' c).length) :
    ∀ {page page' : List (κ ⊕ α)}, page.map Sum.getLeft? = page'.map Sum.getLeft? →
      pageLabels l page = pageLabels l' page' → page = page' ∧ ∀ c, .inl c ∈ page → l c = l' c
  | [], [], _, _ => ⟨rfl, by simp⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: r, b' :: r', h, he => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [pageLabels, pageLabels, List.flatMap_cons, List.flatMap_cons] at he
    rcases b with c | a <;> rcases b' with c' | a' <;> simp at h
    · obtain ⟨rfl, h⟩ := h
      obtain ⟨h₁, h₂⟩ := List.append_inj he (hl c)
      obtain ⟨rfl, h₃⟩ := eq_of_pageLabels_eq hl (by simpa using h) h₂
      refine ⟨rfl, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with hd | hd
      · cases hd
        exact h₁
      · exact h₃ d hd
    · obtain ⟨h₁, h₂⟩ := List.append_inj he rfl
      obtain ⟨rfl, h₃⟩ := eq_of_pageLabels_eq hl (by simpa using h) h₂
      obtain rfl : a = a' := by simpa using h₁
      exact ⟨rfl, fun d hd => h₃ d (by simpa using hd)⟩

section Entries

/-- The entries of a page, each as often as it has slots. -/
def entryRow (page : List (κ ⊕ α)) : List (κ ⊕ α) :=
  page.flatMap fun a => List.replicate (Sum.elim w (fun _ => 1) a) a

/-- The number of entries at slots is that of the slots. -/
theorem length_entryRow (page : List (κ ⊕ α)) :
    (entryRow w page).length = ((page.map Sum.getLeft?).map fun a => a.elim 1 w).sum := by
  rw [entryRow, List.length_flatMap, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  cases a <;> simp

/-- The entry at a slot. -/
theorem getElem?_entryRow (page : List (κ ⊕ α)) {q j : ℕ} {a : κ ⊕ α} (h : page[q]? = some a)
    (hj : j < Sum.elim w (fun _ => 1) a) :
    (entryRow w page)[slotStart w (page.map Sum.getLeft?) q + j]? = some a := by
  have e : entryRow w page = pageLabels (fun c => List.replicate (w c) (.inl c))
      (page.map (Sum.map id .inr)) := by
    rw [entryRow, pageLabels, List.flatMap_map]
    exact congrArg (page.flatMap ·) (funext fun a => by cases a <;> rfl)
  have h' : (page.map (Sum.map id Sum.inr : κ ⊕ α → κ ⊕ (κ ⊕ α)))[q]? = some (a.map id .inr) := by
    rw [List.getElem?_map, h]
    rfl
  have hm : (page.map (Sum.map id Sum.inr : κ ⊕ α → κ ⊕ (κ ⊕ α))).map Sum.getLeft? =
      page.map Sum.getLeft? := by
    rw [List.map_map]
    exact congrArg (page.map ·) (funext fun a => by cases a <;> rfl)
  have := getElem?_pageLabels w (l := fun c => List.replicate (w c) (Sum.inl c : κ ⊕ α))
    (fun c => List.length_replicate) _ h' (j := j) (by cases a <;> exact hj)
  rw [e, ← hm, this]
  cases a with
  | inl c => exact List.getElem?_replicate_of_lt hj
  | inr a =>
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    rfl

variable {w}

/-- Entries with slots are determined by their slots. -/
theorem eq_of_entryRow_eq : ∀ {l l' : List (κ ⊕ α)}, (∀ a ∈ l, Sum.elim w (fun _ => 1) a ≠ 0) →
    (∀ a ∈ l', Sum.elim w (fun _ => 1) a ≠ 0) → entryRow w l = entryRow w l' → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l', _, h', e => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (h' a List.mem_cons_self)
    simp [entryRow, hm, List.replicate_succ] at e
  | a :: l, [], h, _, e => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (h a List.mem_cons_self)
    simp [entryRow, hm, List.replicate_succ] at e
  | a :: l, a' :: l', h, h', e => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (h a List.mem_cons_self)
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (h' a' List.mem_cons_self)
    rw [entryRow, entryRow, List.flatMap_cons, List.flatMap_cons] at e
    obtain rfl : a = a' := by simpa [hm, hm', List.replicate_succ] using congrArg List.head? e
    rw [eq_of_entryRow_eq (fun b hb => h b (List.mem_cons_of_mem a hb))
      (fun b hb => h' b (List.mem_cons_of_mem a hb)) (List.append_cancel_left e)]

/-- Entries without slots do not count. -/
theorem entryRow_filter : ∀ l : List (κ ⊕ α),
    entryRow w (l.filter fun a => Sum.elim w (fun _ => 1) a != 0) = entryRow w l
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons]
    split_ifs with ha
    · exact congrArg (_ ++ ·) (entryRow_filter l)
    · rw [entryRow_filter l, entryRow, entryRow, List.flatMap_cons]
      simp_all

/-- **The entries of a page with slots on an edge** are determined by their slots. -/
theorem filter_eq_of_entryRow_eq {page page' : List (κ ⊕ α)}
    (h : entryRow w page = entryRow w page') :
    page.filter (fun a => Sum.elim w (fun _ => 1) a != 0) =
      page'.filter fun a => Sum.elim w (fun _ => 1) a != 0 :=
  eq_of_entryRow_eq (fun a ha => by simpa using (List.mem_filter.1 ha).2)
    (fun a ha => by simpa using (List.mem_filter.1 ha).2)
    ((entryRow_filter _).trans (h.trans (entryRow_filter _).symm))

end Entries

end Supplements.GraphHQFT

end
