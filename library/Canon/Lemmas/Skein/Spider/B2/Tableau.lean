/-
Weight paths of matchings without three pairwise crossing chords.
-/
import Canon.Lemmas.Skein.Spider.B2.Matching
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-!
# From matchings to weight paths

A matching is read from left to right with the closing points of the open chords arranged in two
rows.  An opening point puts its partner into the first row, which sends the largest smaller
entry there, if there is one, to the second row; a closing point is removed.  Without three
chords that cross pairwise two rows are enough, the two lengths give a dominant weight, and the
steps determine the matching.

* `Skein.B2.rows`: the two rows before a point.
* `Skein.B2.pathLabels`: the labels of the letters of a word.
* `Skein.B2.exists_code`: an injective map from matchings to weight paths to zero.
-/

namespace Skein.B2

/-- The two rows of closing points. -/
abbrev Rows := Finset ℕ × Finset ℕ

/-- The entries of the first row that a chord ending at `p` can move to the second row. -/
def movable (p : ℕ) (s : Rows) : Finset ℕ :=
  s.1.filter (· < p)

/-- The rows after the point `i`, from those before it. -/
def rowStep (f : ℕ → ℕ) (i : ℕ) (s : Rows) : Rows :=
  if f i < i then (s.1.erase i, s.2.erase i)
  else if h : (movable (f i) s).Nonempty then
    (insert (f i) (s.1.erase ((movable (f i) s).max' h)),
      insert ((movable (f i) s).max' h) s.2)
  else (insert (f i) s.1, s.2)

/-- The rows of open chords before the point `i`. -/
def rows (f : ℕ → ℕ) : ℕ → Rows
  | 0 => (∅, ∅)
  | i + 1 => rowStep f i (rows f i)

/-- The label of the step at the point `i`. -/
def stepLabel (f : ℕ → ℕ) (i : ℕ) : Label :=
  if f i < i then if i ∈ (rows f i).2 then 2 else 3
  else if (movable (f i) (rows f i)).Nonempty then 1 else 0

/-- The label of a double strand with the given two steps. -/
def pairLabel : Label → Label → Label
  | 0, 1 => 4
  | 0, 2 => 5
  | 1, 2 => 6
  | 1, 3 => 7
  | _, _ => 8

/-- The pairs of steps that occur on a double strand. -/
def crossingSteps : List (Label × Label) :=
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]

/-- The weight of two rows. -/
def rowsWeight (s : Rows) : ℤ × ℤ :=
  ((s.1.card : ℤ) - s.2.card, s.2.card)

/-- The labels of the letters of a word whose first point is `o`. -/
def pathLabels (f : ℕ → ℕ) : List Strand → ℕ → List Label
  | [], _ => []
  | .single :: x, o => stepLabel f o :: pathLabels f x (o + 1)
  | .double :: x, o => pairLabel (stepLabel f o) (stepLabel f (o + 1)) :: pathLabels f x (o + 2)

/-- What holds of the rows before the point `i`. -/
structure RowsSpec (f : ℕ → ℕ) (i : ℕ) (s : Rows) : Prop where
  /-- The entries are the closing points of the open chords. -/
  mem : ∀ x, x ∈ s.1 ∨ x ∈ s.2 ↔ i ≤ x ∧ f x < i
  /-- An entry is in one row. -/
  disjoint : Disjoint s.1 s.2
  /-- An entry of the first row above one of the second has a younger chord between them. -/
  witness : ∀ y ∈ s.1, ∀ z ∈ s.2, z < y →
    ∃ u, (i ≤ u ∧ f u < i) ∧ z < u ∧ u ≤ y ∧ f z < f u
  /-- The entries form a tableau. -/
  column : ∀ z ∈ s.2, (s.2.filter (z ≤ ·)).card ≤ (s.1.filter (z < ·)).card
  /-- Crossing chords with neighbouring closing points lie in both rows. -/
  adjacent : ∀ v, (i ≤ v ∧ f v < i) → (i ≤ v + 1 ∧ f (v + 1) < i) → f v < f (v + 1) →
    v ∈ s.2 ∧ v + 1 ∈ s.1

/-- Two chords with interlaced ends cross. -/
theorem crosses_of_lt {f : ℕ → ℕ} {a b : ℕ} (h₁ : a < b) (h₂ : b < f a) (h₃ : f a < f b) :
    Crosses f a b := by
  simp only [Crosses, Inside]
  omega

section Insertion

variable {n i : ℕ} {f : ℕ → ℕ} {s : Rows}

/-- The moved entry lies in the first row and is below the partner of the point. -/
theorem max'_movable {p : ℕ} (h : (movable p s).Nonempty) :
    (movable p s).max' h ∈ s.1 ∧ (movable p s).max' h < p ∧
      ∀ x ∈ s.1, x < p → x ≤ (movable p s).max' h :=
  ⟨(Finset.mem_filter.1 ((movable p s).max'_mem h)).1,
    (Finset.mem_filter.1 ((movable p s).max'_mem h)).2,
    fun x hx hxp => (movable p s).le_max' x (Finset.mem_filter.2 ⟨hx, hxp⟩)⟩

/-- Without three crossing chords a moved entry is below the second row. -/
theorem RowsSpec.max'_movable_lt (hs : RowsSpec f i s) (hf : IsMatching n f)
    (h3 : ThreeFree n f) (hi : i < n) (ho : i < f i) (h : (movable (f i) s).Nonempty) :
    ∀ z ∈ s.2, (movable (f i) s).max' h < z := by
  intro z hz
  obtain ⟨hy, hyp, -⟩ := max'_movable h
  set y := (movable (f i) s).max' h
  refine Nat.lt_of_not_le fun hzy => ?_
  have hne : z ≠ y := fun e => (Finset.disjoint_left.1 hs.disjoint hy) (e ▸ hz)
  obtain ⟨u, ⟨hiu, hfu⟩, hzu, huy, hzu'⟩ := hs.witness y hy z hz (by omega)
  obtain ⟨hiz, hfz⟩ := (hs.mem z).1 (Or.inr hz)
  have hzi : z ≠ i := fun e => by subst e; omega
  exact h3 (f z) (f u) i (by omega) (by omega) hi
    (crosses_of_lt hzu' (by rw [hf.invol]; omega) (by rw [hf.invol, hf.invol]; exact hzu))
    (crosses_of_lt hfu (by rw [hf.invol]; omega) (by rw [hf.invol]; omega))
    (crosses_of_lt hfz (by rw [hf.invol]; omega) (by rw [hf.invol]; omega))

/-- The open chords after an opening point. -/
theorem open_succ_of_lt (hf : IsMatching n f) (ho : i < f i) {x : ℕ} :
    i + 1 ≤ x ∧ f x < i + 1 ↔ (i ≤ x ∧ f x < i) ∨ x = f i := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h₂) with e | e
    · exact Or.inr (by rw [← e, hf.invol])
    · exact Or.inl ⟨by omega, e⟩
  · rintro (⟨h₁, h₂⟩ | rfl)
    · refine ⟨?_, by omega⟩
      rcases eq_or_ne x i with rfl | h
      · omega
      · omega
    · exact ⟨ho, by rw [hf.invol]; omega⟩

/-- The open chords after a closing point. -/
theorem open_succ_of_gt (hf : IsMatching n f) (hc : f i < i) {x : ℕ} :
    i + 1 ≤ x ∧ f x < i + 1 ↔ (i ≤ x ∧ f x < i) ∧ x ≠ i := by
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨⟨by omega, ?_⟩, by omega⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨by omega, by omega⟩⟩
  refine lt_of_le_of_ne (Nat.lt_succ_iff.1 h₂) fun e => ?_
  have := hf.invol x
  rw [e] at this
  omega

/-- The invariant passes a closing point. -/
theorem RowsSpec.step_closer (hs : RowsSpec f i s) (hf : IsMatching n f) (hc : f i < i) :
    RowsSpec f (i + 1) (s.1.erase i, s.2.erase i) where
  mem x := by
    rw [open_succ_of_gt hf hc, ← hs.mem x]
    simp only [Finset.mem_erase]
    tauto
  disjoint := Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
    (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hs.disjoint)
  witness y hy z hz hzy := by
    obtain ⟨hzi, hz⟩ := Finset.mem_erase.1 hz
    obtain ⟨u, hu, h₁, h₂, h₃⟩ := hs.witness y (Finset.mem_of_mem_erase hy) z hz hzy
    have := ((hs.mem z).1 (Or.inr hz)).1
    exact ⟨u, (open_succ_of_gt hf hc).2 ⟨hu, by omega⟩, h₁, h₂, h₃⟩
  column z hz := by
    obtain ⟨hzi, hz⟩ := Finset.mem_erase.1 hz
    have := ((hs.mem z).1 (Or.inr hz)).1
    refine le_trans (Finset.card_le_card ?_) ((hs.column z hz).trans (Finset.card_le_card ?_))
    · exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
      exact ⟨⟨by omega, hx.1⟩, hx.2⟩
  adjacent v hv hv' h := by
    obtain ⟨hv, hvi⟩ := (open_succ_of_gt hf hc).1 hv
    obtain ⟨hv', hvi'⟩ := (open_succ_of_gt hf hc).1 hv'
    obtain ⟨h₁, h₂⟩ := hs.adjacent v hv hv' h
    exact ⟨Finset.mem_erase.2 ⟨hvi, h₁⟩, Finset.mem_erase.2 ⟨hvi', h₂⟩⟩

/-- The invariant passes an opening point that moves nothing. -/
theorem RowsSpec.step_zero (hs : RowsSpec f i s) (hf : IsMatching n f) (ho : i < f i)
    (h : ¬ (movable (f i) s).Nonempty) : RowsSpec f (i + 1) (insert (f i) s.1, s.2) := by
  have hnew : ¬(i ≤ f i ∧ f (f i) < i) := by rw [hf.invol]; omega
  have hA : ∀ x ∈ s.1, f i ≤ x := fun x hx =>
    Nat.le_of_not_lt fun hlt => h ⟨x, Finset.mem_filter.2 ⟨hx, hlt⟩⟩
  constructor
  · intro x
    rw [open_succ_of_lt hf ho, ← hs.mem x]
    simp only [Finset.mem_insert]
    tauto
  · exact Finset.disjoint_insert_left.2 ⟨fun hm => hnew ((hs.mem _).1 (Or.inr hm)), hs.disjoint⟩
  · intro y hy z hz hzy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨f i, (open_succ_of_lt hf ho).2 (Or.inr rfl), hzy, le_rfl, by
        rw [hf.invol]; exact ((hs.mem z).1 (Or.inr hz)).2⟩
    · obtain ⟨u, hu, h₁, h₂, h₃⟩ := hs.witness y hy z hz hzy
      exact ⟨u, (open_succ_of_lt hf ho).2 (Or.inl hu), h₁, h₂, h₃⟩
  · intro z hz
    exact (hs.column z hz).trans
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))
  · intro v hv hv' hlt
    rcases (open_succ_of_lt hf ho).1 hv' with hv' | hv'
    · rcases (open_succ_of_lt hf ho).1 hv with hv | rfl
      · obtain ⟨h₁, h₂⟩ := hs.adjacent v hv hv' hlt
        exact ⟨h₁, Finset.mem_insert_of_mem h₂⟩
      · rw [hf.invol] at hlt
        omega
    · refine ⟨?_, hv' ▸ Finset.mem_insert_self _ _⟩
      rcases (open_succ_of_lt hf ho).1 hv with hv | rfl
      · exact ((hs.mem v).2 hv).resolve_left fun hm => by have := hA v hm; omega
      · omega

/-- The invariant passes an opening point that moves an entry to the second row. -/
theorem RowsSpec.step_one (hs : RowsSpec f i s) (hf : IsMatching n f) (h3 : ThreeFree n f)
    (hi : i < n) (ho : i < f i) (h : (movable (f i) s).Nonempty) :
    RowsSpec f (i + 1) (insert (f i) (s.1.erase ((movable (f i) s).max' h)),
      insert ((movable (f i) s).max' h) s.2) := by
  have hnew : ¬(i ≤ f i ∧ f (f i) < i) := by rw [hf.invol]; omega
  have hB := hs.max'_movable_lt hf h3 hi ho h
  obtain ⟨hy, hyp, hmax⟩ := max'_movable h
  set y := (movable (f i) s).max' h
  have hp : f i ∉ s.1 ∧ f i ∉ s.2 :=
    ⟨fun hm => hnew ((hs.mem _).1 (Or.inl hm)), fun hm => hnew ((hs.mem _).1 (Or.inr hm))⟩
  constructor
  · intro x
    rw [open_succ_of_lt hf ho, ← hs.mem x]
    simp only [Finset.mem_insert, Finset.mem_erase]
    rcases eq_or_ne x y with rfl | hx
    · simp [hy]
    · simp only [hx, ne_eq, not_false_eq_true, true_and, false_or]
      tauto
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_erase] at hx hx'
    rcases hx with rfl | ⟨hxy, hx⟩
    · rcases hx' with e | e
      · omega
      · exact hp.2 e
    · exact (hx'.resolve_left hxy |> Finset.disjoint_left.1 hs.disjoint hx)
  · intro w hw z hz hzw
    have hu := (open_succ_of_lt hf ho (x := f i)).2 (Or.inr rfl)
    rcases Finset.mem_insert.1 hw with rfl | hw
    · refine ⟨f i, hu, hzw, le_rfl, ?_⟩
      rw [hf.invol]
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ((hs.mem y).1 (Or.inl hy)).2
      · exact ((hs.mem z).1 (Or.inr hz)).2
    · obtain ⟨hwy, hw⟩ := Finset.mem_erase.1 hw
      rcases Finset.mem_insert.1 hz with rfl | hz
      · refine ⟨f i, hu, hyp, Nat.le_of_not_lt fun hlt => ?_, ?_⟩
        · have := hmax w hw hlt
          omega
        · rw [hf.invol]
          exact ((hs.mem y).1 (Or.inl hy)).2
      · obtain ⟨u, hu, h₁, h₂, h₃⟩ := hs.witness w hw z hz hzw
        exact ⟨u, (open_succ_of_lt hf ho).2 (Or.inl hu), h₁, h₂, h₃⟩
  · intro z hz
    simp only [Finset.filter_insert]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rw [if_pos le_rfl, if_pos hyp,
        Finset.card_insert_of_notMem (by simp [Finset.disjoint_left.1 hs.disjoint hy]),
        Finset.card_insert_of_notMem (by simp [hp.1]), add_le_add_iff_right,
        Finset.filter_true_of_mem fun x hx => (hB x hx).le]
      rcases s.2.eq_empty_or_nonempty with e | e
      · simp [e]
      · have hm := s.2.min'_mem e
        refine le_trans (le_of_eq ?_) ((hs.column _ hm).trans (Finset.card_le_card ?_))
        · rw [Finset.filter_true_of_mem fun x hx => s.2.min'_le x hx]
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
          have := hB _ hm
          exact ⟨⟨by omega, hx.1⟩, by omega⟩
    · have hzy := hB z hz
      rw [if_neg (by omega)]
      refine (hs.column z hz).trans (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_filter] at hx
      split_ifs <;> simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      · exact Or.inr ⟨⟨by omega, hx.1⟩, hx.2⟩
      · exact ⟨⟨by omega, hx.1⟩, hx.2⟩
  · intro v hv hv' hlt
    rcases (open_succ_of_lt hf ho).1 hv' with hv' | hv'
    · rcases (open_succ_of_lt hf ho).1 hv with hv | rfl
      · obtain ⟨h₁, h₂⟩ := hs.adjacent v hv hv' hlt
        refine ⟨Finset.mem_insert_of_mem h₁,
          Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, h₂⟩)⟩
        have := hB v h₁
        omega
      · rw [hf.invol] at hlt
        omega
    · refine ⟨?_, hv' ▸ Finset.mem_insert_self _ _⟩
      rcases (open_succ_of_lt hf ho).1 hv with hv | rfl
      · rcases (hs.mem v).2 hv with hm | hm
        · have := hmax v hm (by omega)
          exact Finset.mem_insert.2 (Or.inl (by omega))
        · exact Finset.mem_insert_of_mem hm
      · omega

end Insertion

variable {n : ℕ} {f g : ℕ → ℕ}

/-- The step at an opening point. -/
theorem rowStep_opener {i : ℕ} (ho : i < f i) (s : Rows) :
    rowStep f i s = if h : (movable (f i) s).Nonempty then
      (insert (f i) (s.1.erase ((movable (f i) s).max' h)),
        insert ((movable (f i) s).max' h) s.2)
    else (insert (f i) s.1, s.2) :=
  if_neg (by omega)

/-- The rows before every point satisfy the invariant. -/
theorem rows_spec (hf : IsMatching n f) (h3 : ThreeFree n f) :
    ∀ i, i ≤ n → RowsSpec f i (rows f i)
  | 0, _ => ⟨by simp [rows], by simp [rows], by simp [rows], by simp [rows],
      fun v hv => by omega⟩
  | i + 1, hi => by
    have hs := rows_spec hf h3 i (by omega)
    have hne := hf.ne i (by omega)
    change RowsSpec f (i + 1) (rowStep f i _)
    rcases lt_or_gt_of_ne hne with hc | ho
    · rw [rowStep, if_pos hc]
      exact hs.step_closer hf hc
    · rw [rowStep_opener ho]
      split
      · exact hs.step_one hf h3 (by omega) ho _
      · exact hs.step_zero hf ho ‹_›

/-- The second row is no longer than the part of the first above any lower bound of both. -/
theorem RowsSpec.card_le {i : ℕ} {s : Rows} (hs : RowsSpec f i s) {y : ℕ}
    (hy : ∀ z ∈ s.2, y ≤ z) : s.2.card ≤ (s.1.filter (y < ·)).card := by
  rcases s.2.eq_empty_or_nonempty with e | e
  · simp [e]
  · have hm := s.2.min'_mem e
    refine le_trans (le_of_eq ?_) ((hs.column _ hm).trans (Finset.card_le_card ?_))
    · rw [Finset.filter_true_of_mem fun x hx => s.2.min'_le x hx]
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, (hy _ hm).trans_lt hx.2⟩

/-- The weight of the rows is dominant. -/
theorem RowsSpec.rowsWeight_nonneg {i : ℕ} {s : Rows} (hs : RowsSpec f i s) :
    0 ≤ rowsWeight s := by
  have h := (hs.card_le (y := 0) fun z _ => z.zero_le).trans (Finset.card_filter_le ..)
  simp only [rowsWeight, Prod.le_def, Prod.fst_zero, Prod.snd_zero]
  omega

/-- A step changes the weight by the weight of its label, a single one. -/
theorem rowsWeight_succ (hf : IsMatching n f) (h3 : ThreeFree n f) {i : ℕ} (hi : i < n) :
    rowsWeight (rows f (i + 1)) = rowsWeight (rows f i) + wt (stepLabel f i) ∧
      strandOf (stepLabel f i) = .single := by
  have hs := rows_spec hf h3 i hi.le
  have hne := hf.ne i hi
  change rowsWeight (rowStep f i _) = _ ∧ _
  rcases lt_or_gt_of_ne hne with hc | ho
  · rw [rowStep, stepLabel, if_pos hc, if_pos hc]
    rcases (hs.mem i).2 ⟨le_rfl, hc⟩ with hm | hm
    · have hm' := Finset.disjoint_left.1 hs.disjoint hm
      rw [if_neg hm']
      have := Finset.card_erase_add_one hm
      refine ⟨?_, rfl⟩
      simp only [rowsWeight, wt, labelWeight, Finset.erase_eq_of_notMem hm', Prod.mk_add_mk,
        Prod.mk.injEq]
      simp
      omega
    · have hm' := Finset.disjoint_right.1 hs.disjoint hm
      rw [if_pos hm]
      have := Finset.card_erase_add_one hm
      refine ⟨?_, rfl⟩
      simp only [rowsWeight, wt, labelWeight, Finset.erase_eq_of_notMem hm', Prod.mk_add_mk,
        Prod.mk.injEq]
      simp
      omega
  · have hnew : f i ∉ (rows f i).1 := fun hm => by
      have := (hs.mem _).1 (Or.inl hm)
      rw [hf.invol] at this
      omega
    rw [rowStep_opener ho, stepLabel, if_neg (by omega : ¬ f i < i)]
    split_ifs with h
    · obtain ⟨hy, hyp, -⟩ := max'_movable h
      have := Finset.card_erase_add_one hy
      refine ⟨?_, rfl⟩
      simp only [rowsWeight, wt, labelWeight, Prod.mk_add_mk, Prod.mk.injEq,
        Finset.card_insert_of_notMem (fun hm => hnew (Finset.mem_of_mem_erase hm)),
        Finset.card_insert_of_notMem (Finset.disjoint_left.1 hs.disjoint hy)]
      simp
      omega
    · refine ⟨?_, rfl⟩
      simp only [rowsWeight, wt, labelWeight, Prod.mk_add_mk, Prod.mk.injEq,
        Finset.card_insert_of_notMem hnew]
      simp
      omega

/-- The steps at two crossing neighbours. -/
theorem crossingSteps_of_crosses (hf : IsMatching n f) (h3 : ThreeFree n f) {i : ℕ}
    (hi : i + 1 < n) (h : Crosses f i (i + 1)) :
    (stepLabel f i, stepLabel f (i + 1)) ∈ crossingSteps ∧
      ((stepLabel f i, stepLabel f (i + 1)) = (1, 2) → 0 < (rowsWeight (rows f i)).1) := by
  have hs := rows_spec hf h3 i (by omega)
  have hs' := rows_spec hf h3 (i + 1) hi.le
  have hne := hf.ne i (by omega)
  have hne' := hf.ne (i + 1) hi
  have hneq : f i ≠ i + 1 := fun e => h.ne.2 e.symm
  have hne2 : f (i + 1) ≠ i := fun e => hneq (by
    have := hf.invol (i + 1)
    rw [e] at this
    exact this)
  simp only [Crosses, Inside] at h
  rcases lt_or_gt_of_ne hne with hc | ho
  · rcases lt_or_gt_of_ne hne' with hc' | ho'
    · obtain ⟨hB, hA⟩ :=
        hs.adjacent i ⟨le_rfl, hc⟩ ⟨by omega, by omega⟩ (by omega)
      have h2 : i + 1 ∉ (rows f (i + 1)).2 := by
        change i + 1 ∉ (rowStep f i (rows f i)).2
        rw [rowStep, if_pos hc]
        exact fun hm => Finset.disjoint_left.1 hs.disjoint hA (Finset.mem_of_mem_erase hm)
      simp [stepLabel, hc, hc', hB, h2, crossingSteps]
    · omega
  · rcases lt_or_gt_of_ne hne' with hc' | ho'
    · have hopen : i ≤ i + 1 ∧ f (i + 1) < i := ⟨by omega, by omega⟩
      have hl : stepLabel f (i + 1) = 2 ∨ stepLabel f (i + 1) = 3 := by
        simp only [stepLabel, if_pos hc']
        split_ifs <;> simp
      by_cases hm : (movable (f i) (rows f i)).Nonempty
      · have h1 : stepLabel f i = 1 := by
          rw [stepLabel, if_neg (by omega), if_pos hm]
        rcases hl with hl | hl
        · refine ⟨by simp [h1, hl, crossingSteps], fun _ => ?_⟩
          have hB := hs.max'_movable_lt hf h3 (by omega) ho hm
          obtain ⟨hy, -, -⟩ := max'_movable hm
          set y := (movable (f i) (rows f i)).max' hm
          have hcard : ((rows f i).1.filter (y < ·)).card < (rows f i).1.card :=
            Finset.card_lt_card (Finset.filter_ssubset.2 ⟨y, hy, lt_irrefl y⟩)
          have := hs.card_le fun z hz => (hB z hz).le
          simp only [rowsWeight]
          omega
        · exact ⟨by simp [h1, hl, crossingSteps], by simp [h1, hl]⟩
      · have h0 : stepLabel f i = 0 := by
          rw [stepLabel, if_neg (by omega), if_neg hm]
        have hB : i + 1 ∈ (rows f (i + 1)).2 := by
          change i + 1 ∈ (rowStep f i (rows f i)).2
          rw [rowStep_opener ho, dif_neg hm]
          refine ((hs.mem _).2 hopen).resolve_left fun hA => hm ⟨i + 1, ?_⟩
          exact Finset.mem_filter.2 ⟨hA, by omega⟩
        rw [h0]
        simp [stepLabel, hc', hB, crossingSteps]
    · have hlt : f i < f (i + 1) := by
        have := h.1.1 (Or.inl ⟨by omega, by omega⟩)
        have : f (i + 1) ≠ f i := fun e => by
          have := congrArg f e
          rw [hf.invol, hf.invol] at this
          omega
        omega
      have hA : f i ∈ (rows f (i + 1)).1 := by
        change f i ∈ (rowStep f i (rows f i)).1
        rw [rowStep_opener ho]
        split <;> simp
      have hm' : (movable (f (i + 1)) (rows f (i + 1))).Nonempty :=
        ⟨f i, Finset.mem_filter.2 ⟨hA, hlt⟩⟩
      have h1 : stepLabel f (i + 1) = 1 := by
        rw [stepLabel, if_neg (by omega), if_pos hm']
      have hm : ¬ (movable (f i) (rows f i)).Nonempty := fun hm => by
        have hB' := hs'.max'_movable_lt hf h3 hi ho' hm'
        obtain ⟨-, hyp, -⟩ := max'_movable hm
        have hy' : (movable (f i) (rows f i)).max' hm ∈ (rows f (i + 1)).2 := by
          change _ ∈ (rowStep f i (rows f i)).2
          rw [rowStep_opener ho, dif_pos hm]
          exact Finset.mem_insert_self _ _
        have h₁ := hB' _ hy'
        have h₂ := (max'_movable hm').2.2 _ hA hlt
        omega
      have h0 : stepLabel f i = 0 := by
        rw [stepLabel, if_neg (by omega), if_neg hm]
      simp [h0, h1, crossingSteps]

/-- The label of a double strand has the weight of its steps and recovers them. -/
theorem pairLabel_spec : ∀ p ∈ crossingSteps, strandOf (pairLabel p.1 p.2) = .double ∧
    wt (pairLabel p.1 p.2) = wt p.1 + wt p.2 ∧ (pairLabel p.1 p.2 = 6 → p = (1, 2)) ∧
    ∀ r ∈ crossingSteps, pairLabel p.1 p.2 = pairLabel r.1 r.2 → p = r := by
  decide

/-- The double strands of a word begin as those of its first letter and of the rest. -/
theorem forall_crosses_tail {c : Strand} {x : List Strand} {o : ℕ}
    (h : ∀ k, (c :: x)[k]? = some Strand.double →
      Crosses f (o + offset (c :: x) k) (o + offset (c :: x) k + 1)) :
    ∀ k, x[k]? = some Strand.double →
      Crosses f (o + width c + offset x k) (o + width c + offset x k + 1) := by
  intro k hk
  have := h (k + 1) (by simpa using hk)
  simpa [offset, points, add_assoc] using this

/-- The labels of a word form a path that ends at the last rows. -/
theorem fits_pathLabels (hf : IsMatching n f) (h3 : ThreeFree n f) :
    ∀ (x : List Strand) (o : ℕ), o + points x = n →
      (∀ k, x[k]? = some Strand.double → Crosses f (o + offset x k) (o + offset x k + 1)) →
      Fits (rowsWeight (rows f o)) (pathLabels f x o) (rowsWeight (rows f n)) ∧
        strands (pathLabels f x o) = x
  | [], o, ho, _ => by
    simp only [points, List.map_nil, List.sum_nil, add_zero] at ho
    subst ho
    exact ⟨rfl, rfl⟩
  | .single :: x, o, ho, h => by
    simp only [points, List.map_cons, List.sum_cons, width] at ho
    obtain ⟨e, hl⟩ := rowsWeight_succ hf h3 (show o < n by omega)
    obtain ⟨ih, ih'⟩ := fits_pathLabels hf h3 x (o + 1) (by simp only [points]; omega)
      (forall_crosses_tail h)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [← e]
      exact (rows_spec hf h3 _ (by omega)).rowsWeight_nonneg
    · intro h6
      rw [h6] at hl
      simp [strandOf] at hl
    · rw [← e]
      exact ih
    · simp [pathLabels, strands, hl] at ih' ⊢
      exact ih'
  | .double :: x, o, ho, h => by
    simp only [points, List.map_cons, List.sum_cons, width] at ho
    have hX : Crosses f o (o + 1) := by simpa [offset, points] using h 0 rfl
    obtain ⟨hp, h12⟩ := crossingSteps_of_crosses hf h3 (by omega) hX
    obtain ⟨hl, hw, h6, -⟩ := pairLabel_spec _ hp
    obtain ⟨e₁, -⟩ := rowsWeight_succ hf h3 (show o < n by omega)
    obtain ⟨e₂, -⟩ := rowsWeight_succ hf h3 (show o + 1 < n by omega)
    have e : rowsWeight (rows f (o + 2)) =
        rowsWeight (rows f o) + wt (pairLabel (stepLabel f o) (stepLabel f (o + 1))) := by
      rw [hw, e₂, e₁, add_assoc]
    obtain ⟨ih, ih'⟩ := fits_pathLabels hf h3 x (o + 2) (by simp only [points]; omega)
      (forall_crosses_tail h)
    refine ⟨⟨?_, fun h6' => h12 (h6 h6'), ?_⟩, ?_⟩
    · rw [← e]
      exact (rows_spec hf h3 _ (by omega)).rowsWeight_nonneg
    · rw [← e]
      exact ih
    · simp [pathLabels, strands, hl] at ih' ⊢
      exact ih'

/-- The labels of the letters determine those of the points. -/
theorem stepLabel_eq_of_pathLabels_eq (hf : IsMatching n f) (hf3 : ThreeFree n f)
    (hg : IsMatching n g) (hg3 : ThreeFree n g) :
    ∀ (x : List Strand) (o : ℕ), o + points x = n →
      (∀ k, x[k]? = some Strand.double → Crosses f (o + offset x k) (o + offset x k + 1)) →
      (∀ k, x[k]? = some Strand.double → Crosses g (o + offset x k) (o + offset x k + 1)) →
      pathLabels f x o = pathLabels g x o → ∀ i, o ≤ i → i < n → stepLabel f i = stepLabel g i
  | [], o, ho, _, _, _, i, hi, hi' => by
    simp only [points, List.map_nil, List.sum_nil, add_zero] at ho
    omega
  | .single :: x, o, ho, hF, hG, he, i, hi, hi' => by
    simp only [points, List.map_cons, List.sum_cons, width] at ho
    simp only [pathLabels, List.cons.injEq] at he
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact he.1
    · exact stepLabel_eq_of_pathLabels_eq hf hf3 hg hg3 x (o + 1) (by simp only [points]; omega)
        (forall_crosses_tail hF) (forall_crosses_tail hG) he.2 i (by omega) hi'
  | .double :: x, o, ho, hF, hG, he, i, hi, hi' => by
    simp only [points, List.map_cons, List.sum_cons, width] at ho
    simp only [pathLabels, List.cons.injEq] at he
    obtain ⟨hp, -⟩ := crossingSteps_of_crosses hf hf3 (show o + 1 < n by omega)
      (by simpa [offset, points] using hF 0 rfl)
    obtain ⟨hq, -⟩ := crossingSteps_of_crosses hg hg3 (show o + 1 < n by omega)
      (by simpa [offset, points] using hG 0 rfl)
    have hpq := Prod.mk.inj ((pairLabel_spec _ hp).2.2.2 _ hq he.1)
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hpq.1
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt'
    · exact hpq.2
    · exact stepLabel_eq_of_pathLabels_eq hf hf3 hg hg3 x (o + 2) (by simp only [points]; omega)
        (forall_crosses_tail hF) (forall_crosses_tail hG) he.2 i (by omega) hi'

/-- A closing point is a step of label `2` or `3`, an opening point one of label `0` or `1`. -/
theorem stepLabel_lt_two {i : ℕ} : (stepLabel f i).val < 2 ↔ ¬ f i < i := by
  unfold stepLabel
  split_ifs <;> simp_all

/-- The rows after all the points are empty. -/
theorem rows_last (hf : IsMatching n f) (h3 : ThreeFree n f) : rows f n = (∅, ∅) := by
  have hs := rows_spec hf h3 n le_rfl
  have h : ∀ x, ¬(x ∈ (rows f n).1 ∨ x ∈ (rows f n).2) := fun x hx => by
    obtain ⟨h₁, h₂⟩ := (hs.mem x).1 hx
    rw [hf.outside x h₁] at h₂
    omega
  exact Prod.ext (Finset.eq_empty_of_forall_notMem fun x hx => h x (Or.inl hx))
    (Finset.eq_empty_of_forall_notMem fun x hx => h x (Or.inr hx))

/-- The rows before an opening point, and its partner, from the rows after it. -/
theorem rows_before_opener (hf : IsMatching n f) (h3 : ThreeFree n f) {i : ℕ} (hi : i < n)
    (ho : i < f i) :
    (stepLabel f i = 0 ∧ f i ∈ (rows f (i + 1)).1 ∧
      (∀ x ∈ (rows f (i + 1)).1, f i ≤ x) ∧
      rows f i = ((rows f (i + 1)).1.erase (f i), (rows f (i + 1)).2)) ∨
    (stepLabel f i = 1 ∧ ∃ y ∈ (rows f (i + 1)).2, (∀ z ∈ (rows f (i + 1)).2, y ≤ z) ∧
      f i ∈ (rows f (i + 1)).1 ∧ y < f i ∧
      (∀ x ∈ (rows f (i + 1)).1, y < x → f i ≤ x) ∧
      rows f i = (insert y ((rows f (i + 1)).1.erase (f i)), (rows f (i + 1)).2.erase y)) := by
  have hs := rows_spec hf h3 i hi.le
  have hnew : f i ∉ (rows f i).1 := fun hm => by
    have := (hs.mem _).1 (Or.inl hm)
    rw [hf.invol] at this
    omega
  have e : rows f (i + 1) = rowStep f i (rows f i) := rfl
  rw [rowStep_opener ho] at e
  by_cases h : (movable (f i) (rows f i)).Nonempty
  · rw [dif_pos h] at e
    have hB := hs.max'_movable_lt hf h3 hi ho h
    obtain ⟨hy, hyp, hmax⟩ := max'_movable h
    set y := (movable (f i) (rows f i)).max' h with hydef
    refine Or.inr ⟨by rw [stepLabel, if_neg (by omega), if_pos h], y, ?_⟩
    rw [e]
    refine ⟨Finset.mem_insert_self _ _, fun z hz => ?_, Finset.mem_insert_self _ _, hyp,
      fun x hx hyx => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact le_rfl
      · exact (hB z hz).le
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · refine Nat.le_of_not_lt fun hlt => ?_
        have := hmax x (Finset.mem_of_mem_erase hx) hlt
        omega
    · rw [Finset.erase_insert fun hm => hnew (Finset.mem_of_mem_erase hm),
        Finset.insert_erase hy, Finset.erase_insert (Finset.disjoint_left.1 hs.disjoint hy)]
  · rw [dif_neg h] at e
    refine Or.inl ⟨by rw [stepLabel, if_neg (by omega), if_neg h], ?_⟩
    rw [e]
    refine ⟨Finset.mem_insert_self _ _, fun x hx => ?_, by rw [Finset.erase_insert hnew]⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact le_rfl
    · exact Nat.le_of_not_lt fun hlt => h ⟨x, Finset.mem_filter.2 ⟨hx, hlt⟩⟩

/-- The rows before a closing point from the rows after it. -/
theorem rows_before_closer (hf : IsMatching n f) (h3 : ThreeFree n f) {i : ℕ} (hi : i < n)
    (hc : f i < i) :
    (stepLabel f i = 2 ∧ rows f i = ((rows f (i + 1)).1, insert i (rows f (i + 1)).2)) ∨
      (stepLabel f i = 3 ∧ rows f i = (insert i (rows f (i + 1)).1, (rows f (i + 1)).2)) := by
  have hs := rows_spec hf h3 i hi.le
  have e : rows f (i + 1) = ((rows f i).1.erase i, (rows f i).2.erase i) := if_pos hc
  rw [e]
  rcases (hs.mem i).2 ⟨le_rfl, hc⟩ with hm | hm
  · have hm' := Finset.disjoint_left.1 hs.disjoint hm
    exact Or.inr ⟨by rw [stepLabel, if_pos hc, if_neg hm'],
      by rw [Finset.insert_erase hm, Finset.erase_eq_of_notMem hm']⟩
  · have hm' := Finset.disjoint_right.1 hs.disjoint hm
    exact Or.inl ⟨by rw [stepLabel, if_pos hc, if_pos hm],
      by rw [Finset.insert_erase hm, Finset.erase_eq_of_notMem hm']⟩

/-- The labels of the points determine the matching. -/
theorem eq_of_stepLabel_eq (hf : IsMatching n f) (hf3 : ThreeFree n f) (hg : IsMatching n g)
    (hg3 : ThreeFree n g) (h : ∀ i, i < n → stepLabel f i = stepLabel g i) : f = g := by
  have key : ∀ d i, i + d = n → rows f i = rows g i ∧ ∀ j, i ≤ j → j < n → j < f j → f j = g j := by
    intro d
    induction d with
    | zero =>
      intro i hd
      subst hd
      exact ⟨by rw [Nat.add_zero] at *; rw [rows_last hf hf3, rows_last hg hg3],
        fun j hj hj' => absurd hj' (by omega)⟩
    | succ d ih =>
      intro i hd
      obtain ⟨hR, hO⟩ := ih (i + 1) (by omega)
      have hi : i < n := by omega
      have hl := h i hi
      rcases lt_or_gt_of_ne (hf.ne i hi) with hc | ho
      · have hc' : g i < i := Classical.not_not.1 fun hn =>
          absurd (stepLabel_lt_two.2 hn) (by rw [← hl, stepLabel_lt_two]; exact not_not.2 hc)
        refine ⟨?_, fun j hj hj' ho' => ?_⟩
        · rcases rows_before_closer hf hf3 hi hc with ⟨a, b⟩ | ⟨a, b⟩ <;>
            rcases rows_before_closer hg hg3 hi hc' with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
            first
              | exact absurd (a.symm.trans (hl.trans a')) (by decide)
              | rw [b, b', hR]
        · exact hO j (Nat.succ_le_of_lt (lt_of_le_of_ne hj fun e => by subst e; omega)) hj' ho'
      · have ho' : i < g i := by
          have := hg.ne i hi
          have hn : ¬ g i < i := stepLabel_lt_two.1 (hl ▸ stepLabel_lt_two.2 (by omega))
          omega
        have main : rows f i = rows g i ∧ f i = g i := by
          rcases rows_before_opener hf hf3 hi ho with ⟨a, hp, hpm, b⟩ |
              ⟨a, y, hy, hym, hp, hyp, hpm, b⟩ <;>
            rcases rows_before_opener hg hg3 hi ho' with ⟨a', hp', hpm', b'⟩ |
              ⟨a', y', hy', hym', hp', hyp', hpm', b'⟩
          · rw [hR] at hp hpm
            have e := le_antisymm (hpm _ hp') (hpm' _ hp)
            exact ⟨by rw [b, b', hR, e], e⟩
          · exact absurd (a.symm.trans (hl.trans a')) (by decide)
          · exact absurd (a.symm.trans (hl.trans a')) (by decide)
          · rw [hR] at hy hym hp hpm
            obtain rfl := le_antisymm (hym _ hy') (hym' _ hy)
            have e := le_antisymm (hpm _ hp' hyp') (hpm' _ hp hyp)
            exact ⟨by rw [b, b', hR, e], e⟩
        refine ⟨main.1, fun j hj hj' hoj => ?_⟩
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact main.2
        · exact hO j hlt hj' hoj
  have hO := (key n 0 (by omega)).2
  funext i
  rcases lt_or_ge i n with hi | hi
  · rcases lt_or_gt_of_ne (hf.ne i hi) with hc | ho
    · have e := hO (f i) (Nat.zero_le _) (hf.lt i hi) (by rw [hf.invol]; exact hc)
      rw [hf.invol] at e
      conv_rhs => rw [e, hg.invol]
    · exact hO i i.zero_le hi ho
  · rw [hf.outside i hi, hg.outside i hi]

/-- Matchings without three pairwise crossing chords whose double strands cross are sent
injectively to weight paths to zero with the given word. -/
theorem exists_code (x : List Strand) :
    ∃ code : (ℕ → ℕ) → List Label,
      Set.InjOn code {f | IsMatching (points x) f ∧ ThreeFree (points x) f ∧ PairsCross x f} ∧
        ∀ f ∈ {f | IsMatching (points x) f ∧ ThreeFree (points x) f ∧ PairsCross x f},
          Fits 0 (code f) 0 ∧ strands (code f) = x := by
  refine ⟨fun f => pathLabels f x 0, ?_, ?_⟩
  · rintro f ⟨hf, hf3, hfx⟩ g ⟨hg, hg3, hgx⟩ e
    exact eq_of_stepLabel_eq hf hf3 hg hg3 fun i hi =>
      stepLabel_eq_of_pathLabels_eq hf hf3 hg hg3 x 0 (zero_add _)
        (by simpa [PairsCross] using hfx) (by simpa [PairsCross] using hgx) e i i.zero_le hi
  · rintro f ⟨hf, hf3, hfx⟩
    obtain ⟨h, h'⟩ := fits_pathLabels hf hf3 x 0 (zero_add _)
      (by simpa [PairsCross] using hfx)
    refine ⟨?_, h'⟩
    rw [rows_last hf hf3] at h
    simpa [rowsWeight, rows, ← Prod.zero_eq_mk] using h

end Skein.B2
