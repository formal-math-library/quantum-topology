/-
Moving a mark along a component of a tangle diagram: inserting and removing a mark, the word
after a small move, and the local invariance of the morphism of the ribbon category.
-/
import Canon.Lemmas.Tangle.MorseNodeMarks
import Canon.Lemmas.Tangle.Ribbon.TwistBlock
import Canon.Tangle.EndWord

/-!
# Moving a mark along its component

A marked point of a tangle diagram is read as curls on its strand (`TangleB.IsMarkAt`,
`TangleB.IsWordIn`). This file shows that the morphism of the ribbon category given by the word
of a marked diagram does not change when one mark moves a little along its component.

* `TangleB.IsWordIn.insert_mark`, `TangleB.IsWordIn.exists_of_cons`: a mark in general position
  adds its curls at its level, and conversely.
* `TangleB.IsWordIn.eventually_move`: near a position at which the mark is read, the word
  itself does not change.
* `TangleB.IsLayerAt.exists_candidates`: the words of a band around a layer, with a further
  mark near a point of the level of the layer, all have the same morphism.
* `TangleB.IsWordIn.exists_nhds_ofWord_eq`: every interior parameter of a component has a
  neighbourhood in which all positions of the mark that can be read give the same morphism.

The proof of the last statement cuts the diagram at two regular levels around the level of the
point, such that the band between them carries at most one item of the diagram. If the level
of the point is regular, the word does not change. If it carries another mark, the two blocks
of curls are exchanged: they add up on one strand and commute on two. If it carries a node,
the curls pass the slab of the node: on a strand away from the node, along a branch of a
crossing, or from one leg of a cup or a cap to the other.
-/

open Set Filter Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-! ### Marks and the items of a window -/

/-- A mark whose height is not `z` does not change the item of the level `z`. -/
theorem isItemAt_cons_iff {T : TangleB a c} {x₀ x₁ z : ℝ} {M : List (Mark a c)} {m : Mark a c}
    {ws : List (Slab RibbonCat.sig)} (hm : m.height T ≠ z) :
    T.IsItemAt x₀ x₁ (m :: M) z ws ↔ T.IsItemAt x₀ x₁ M z ws := by
  unfold IsItemAt
  constructor
  · rintro (⟨h1, h2⟩ | ⟨m', hm', h1, h2⟩)
    · exact Or.inl ⟨fun m₁ h => h1 m₁ (List.mem_cons_of_mem _ h), h2⟩
    · rcases List.mem_cons.1 hm' with rfl | hm'
      · exact absurd h1.2.2.1 hm
      · exact Or.inr ⟨m', hm', h1, fun m₁ h => h2 m₁ (List.mem_cons_of_mem _ h)⟩
  · rintro (⟨h1, h2⟩ | ⟨m', hm', h1, h2⟩)
    · refine Or.inl ⟨fun m₁ h => ?_, h2⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact hm
      · exact h1 m₁ h
    · refine Or.inr ⟨m', List.mem_cons_of_mem _ hm', h1, fun m₁ h hz => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact absurd hz hm
      · exact h2 m₁ h hz

/-- A mark whose height lies outside a window does not change the word of the window. -/
theorem isWordIn_cons_iff {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {m : Mark a c} {w : List (Slab RibbonCat.sig)} (hm : m.height T ∉ Icc a' b') :
    T.IsWordIn x₀ x₁ a' b' (m :: M) w ↔ T.IsWordIn x₀ x₁ a' b' M w := by
  have hne : ∀ z, a' < z ∧ z < b' → m.height T ≠ z := fun z hz h =>
    hm (h ▸ ⟨hz.1.le, hz.2.le⟩)
  constructor
  · rintro ⟨zs, ws, hs, hb, hf, rfl, hr⟩
    exact ⟨zs, ws, hs, hb, forall₂_imp_of_mem hf fun z hz y hy =>
      (isItemAt_cons_iff (hne z (hb z hz))).1 hy, rfl, fun z hz hzs =>
      ⟨(hr z hz hzs).1, fun m₁ h => (hr z hz hzs).2 m₁ (List.mem_cons_of_mem _ h)⟩⟩
  · rintro ⟨zs, ws, hs, hb, hf, rfl, hr⟩
    refine ⟨zs, ws, hs, hb, forall₂_imp_of_mem hf fun z hz y hy =>
      (isItemAt_cons_iff (hne z (hb z hz))).2 hy, rfl, fun z hz hzs =>
      ⟨(hr z hz hzs).1, fun m₁ h => ?_⟩⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact fun h' => hm (h' ▸ hz)
    · exact (hr z hz hzs).2 m₁ h

/-- A window all of whose levels are regular and carry no mark reads as the empty word. -/
theorem isWordIn_nil {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    (h : ∀ z ∈ Icc a' b', (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z) :
    T.IsWordIn x₀ x₁ a' b' M [] :=
  ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl, fun z hz _ => h z hz⟩

/-- A window with one item, all of whose other levels are regular and carry no mark, reads as
the slabs of this item. -/
theorem isWordIn_of_isItemAt {T : TangleB a c} {x₀ x₁ a' b' z₀ : ℝ} {M : List (Mark a c)}
    {ws : List (Slab RibbonCat.sig)} (hz : a' < z₀ ∧ z₀ < b') (hi : T.IsItemAt x₀ x₁ M z₀ ws)
    (h : ∀ z ∈ Icc a' b', z ≠ z₀ →
      (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z) :
    T.IsWordIn x₀ x₁ a' b' M ws :=
  ⟨[z₀], [ws], List.pairwise_singleton _ _, by simpa using hz,
    List.Forall₂.cons hi List.Forall₂.nil, by simp, fun z hz hzs => h z hz (by simpa using hzs)⟩

/-- The upper side of a window may be moved through regular levels without marks. -/
theorem IsWordIn.move_top {T : TangleB a c} {x₀ x₁ a' b' b'' : ℝ} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' M w) (hab : a' ≤ b')
    (hab' : a' ≤ b'')
    (hreg : ∀ z ∈ uIcc b' b'', (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z) :
    T.IsWordIn x₀ x₁ a' b'' M w := by
  rcases le_total b' b'' with hb | hb
  · have h1 := h.append hab hb (isWordIn_nil fun z hz => hreg z (by rw [uIcc_of_le hb]; exact hz))
    rwa [List.append_nil] at h1
  · obtain ⟨l, hl⟩ := (hreg b'' right_mem_uIcc).1
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := h.exists_split hab' hb hl (hreg b'' right_mem_uIcc).2
    have h3 : w₂ = [] :=
      h2.unique (isWordIn_nil fun z hz => hreg z (by rw [uIcc_of_ge hb]; exact hz))
    rw [h3, List.append_nil]
    exact h1

/-- The lower side of a window may be moved through regular levels without marks. -/
theorem IsWordIn.move_bot {T : TangleB a c} {x₀ x₁ a' a'' b' : ℝ} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' M w) (hab : a' ≤ b')
    (hab' : a'' ≤ b')
    (hreg : ∀ z ∈ uIcc a' a'', (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z) :
    T.IsWordIn x₀ x₁ a'' b' M w := by
  rcases le_total a'' a' with hb | hb
  · have h1 := IsWordIn.append hb hab
      (isWordIn_nil fun z hz => hreg z (by rw [uIcc_of_ge hb]; exact hz)) h
    rwa [List.nil_append] at h1
  · obtain ⟨l, hl⟩ := (hreg a'' right_mem_uIcc).1
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := h.exists_split hb hab' hl (hreg a'' right_mem_uIcc).2
    have h3 : w₁ = [] :=
      h1.unique (isWordIn_nil fun z hz => hreg z (by rw [uIcc_of_le hb]; exact hz))
    rw [h3, List.nil_append]
    exact h2

/-- The levels of the items of a window are isolated: every level has a punctured
neighbourhood of regular levels without marks. -/
theorem IsWordIn.exists_band {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' M w) (z₀ : ℝ) :
    ∃ δ > 0, ∀ z ∈ Icc a' b', z ≠ z₀ → |z - z₀| < δ →
      (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z := by
  obtain ⟨zs, ws, -, -, -, -, hr⟩ := h
  have key : ∃ δ > 0, ∀ z ∈ zs, z ≠ z₀ → δ ≤ |z - z₀| := by
    clear hr
    induction zs with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons z' zs ih =>
      obtain ⟨δ, hδ, h1⟩ := ih
      by_cases hz' : z' = z₀
      · refine ⟨δ, hδ, fun z hz hne => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hz' hne
        · exact h1 z hz hne
      · refine ⟨min δ |z' - z₀|, lt_min hδ (abs_pos.2 (sub_ne_zero.2 hz')), fun z hz hne => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h1 z hz hne)
  obtain ⟨δ, hδ, h1⟩ := key
  exact ⟨δ, hδ, fun z hz hne hlt => hr z hz fun hzs => absurd hlt (not_lt.2 (h1 z hzs hne))⟩

/-- Every level of a window either carries an item or is regular and carries no mark. -/
theorem IsWordIn.isItemAt_or {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' M w) {z : ℝ}
    (hz : z ∈ Icc a' b') :
    (∃ ws, T.IsItemAt x₀ x₁ M z ws) ∨
      ((∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z) := by
  obtain ⟨zs, ws, -, -, hf, -, hr⟩ := h
  by_cases hzs : z ∈ zs
  · obtain ⟨y, -, hy⟩ := exists_of_forall₂_of_mem hf hzs
    exact Or.inl ⟨y, hy⟩
  · exact Or.inr (hr z hz hzs)

/-! ### Inserting and removing a mark -/

/-- A relation between two lists, the first of which is split at one of its entries, splits
the second list in the same way. -/
private theorem exists_of_forall₂_append_cons {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {x : α} {u : List β} (h : List.Forall₂ R (l₁ ++ x :: l₂) u) :
    ∃ u₁ y u₂, u = u₁ ++ y :: u₂ ∧ List.Forall₂ R l₁ u₁ ∧ R x y ∧ List.Forall₂ R l₂ u₂ := by
  induction l₁ generalizing u with
  | nil =>
    obtain ⟨y, u₂, hy, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h
    exact ⟨[], y, u₂, rfl, List.Forall₂.nil, hy, h2⟩
  | cons x' l₁ ih =>
    obtain ⟨y', u', hy', h2, rfl⟩ := List.forall₂_cons_left_iff.1 h
    obtain ⟨u₁, y, u₂, rfl, h3, h4, h5⟩ := ih h2
    exact ⟨y' :: u₁, y, u₂, rfl, List.Forall₂.cons hy' h3, h4, h5⟩

/-- INSERT. A further mark in general position adds its slabs at its level. -/
theorem IsWordIn.insert_mark {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {w₁ w₂ ws : List (Slab RibbonCat.sig)} {m : Mark a c} (ha : a' < m.height T)
    (hb : m.height T < b') (h₁ : T.IsWordIn x₀ x₁ a' (m.height T) M w₁)
    (h₂ : T.IsWordIn x₀ x₁ (m.height T) b' M w₂)
    (hm : T.IsMarkAt x₀ x₁ (m.height T) m ws) :
    T.IsWordIn x₀ x₁ a' b' (m :: M) (w₁ ++ (ws ++ w₂)) := by
  obtain ⟨zs₁, ws₁, hs₁, hb₁, hf₁, rfl, hr₁⟩ := h₁
  obtain ⟨zs₂, ws₂, hs₂, hb₂, hf₂, rfl, hr₂⟩ := h₂
  have hnot₁ : m.height T ∉ zs₁ := fun h => lt_irrefl _ (hb₁ _ h).2
  have hnot₂ : m.height T ∉ zs₂ := fun h => lt_irrefl _ (hb₂ _ h).1
  have hM : ∀ m' ∈ M, m'.height T ≠ m.height T :=
    (hr₁ _ ⟨ha.le, le_rfl⟩ hnot₁).2
  refine ⟨zs₁ ++ m.height T :: zs₂, ws₁ ++ ws :: ws₂, ?_, ?_, ?_, by simp, ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hs₁, ⟨fun z hz => (hb₂ z hz).1, hs₂⟩, fun z hz z' hz' => ?_⟩
    rcases List.mem_cons.1 hz' with rfl | hz'
    · exact (hb₁ z hz).2
    · exact (hb₁ z hz).2.trans (hb₂ z' hz').1
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact ⟨(hb₁ z hz).1, (hb₁ z hz).2.trans hb⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨ha, hb⟩
      · exact ⟨ha.trans (hb₂ z hz).1, (hb₂ z hz).2⟩
  · refine List.rel_append (forall₂_imp_of_mem hf₁ fun z hz y hy =>
      (isItemAt_cons_iff (hb₁ z hz).2.ne').2 hy) (List.Forall₂.cons ?_
      (forall₂_imp_of_mem hf₂ fun z hz y hy => (isItemAt_cons_iff (hb₂ z hz).1.ne).2 hy))
    refine Or.inr ⟨m, List.mem_cons_self, hm, fun m' hm' hz => ?_⟩
    rcases List.mem_cons.1 hm' with rfl | hm'
    · rfl
    · exact absurd hz (hM m' hm')
  · intro z hz hzs
    rw [List.mem_append, List.mem_cons, not_or, not_or] at hzs
    obtain ⟨hz₁, hzm, hz₂⟩ := hzs
    rcases lt_or_gt_of_ne hzm with hlt | hgt
    · obtain ⟨h1, h2⟩ := hr₁ z ⟨hz.1, hlt.le⟩ hz₁
      refine ⟨h1, fun m' hm' => ?_⟩
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact Ne.symm hzm
      · exact h2 m' hm'
    · obtain ⟨h1, h2⟩ := hr₂ z ⟨hgt.le, hz.2⟩ hz₂
      refine ⟨h1, fun m' hm' => ?_⟩
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact Ne.symm hzm
      · exact h2 m' hm'

/-- REMOVE, the converse of `TangleB.IsWordIn.insert_mark`. A mark of a window that is read
and is not repeated in the list of marks sits alone on its level, which is regular; the word
of the window is the word below this level, the curls of the mark and the word above it. -/
theorem IsWordIn.exists_of_cons {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {m : Mark a c} {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' (m :: M) w)
    (hm : m ∉ M) (hz : m.height T ∈ Icc a' b') :
    ∃ w₁ w₂ ws, w = w₁ ++ (ws ++ w₂) ∧ T.IsWordIn x₀ x₁ a' (m.height T) M w₁ ∧
      T.IsWordIn x₀ x₁ (m.height T) b' M w₂ ∧ T.IsMarkAt x₀ x₁ (m.height T) m ws ∧
      (a' < m.height T ∧ m.height T < b') ∧ ∀ m₁ ∈ M, m₁.height T ≠ m.height T := by
  obtain ⟨zs, wss, hs, hb, hf, rfl, hr⟩ := h
  have hmem : m.height T ∈ zs := by
    by_contra hnot
    exact (hr _ hz hnot).2 m List.mem_cons_self rfl
  obtain ⟨zs₁, zs₂, rfl⟩ := List.append_of_mem hmem
  obtain ⟨ws₁, ws, ws₂, rfl, hf₁, hi, hf₂⟩ := exists_of_forall₂_append_cons hf
  rw [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨hs₁, ⟨hgt, hs₂⟩, hlt⟩ := hs
  have hlt₁ : ∀ z ∈ zs₁, z < m.height T := fun z hz => hlt z hz _ List.mem_cons_self
  have hmark : T.IsMarkAt x₀ x₁ (m.height T) m ws ∧ ∀ m₁ ∈ M, m₁.height T ≠ m.height T := by
    rcases hi with ⟨h1, -⟩ | ⟨m', hm', h1, h2⟩
    · exact absurd rfl (h1 m List.mem_cons_self)
    · obtain rfl : m = m' := h2 m List.mem_cons_self rfl
      refine ⟨h1, fun m₁ hm₁ h3 => hm ?_⟩
      rw [← h2 m₁ (List.mem_cons_of_mem _ hm₁) h3]
      exact hm₁
  obtain ⟨L, R, s, xa, xb, -, -, -, -, -, -, -, -, hW⟩ := hmark.1.exists_windows
  have hbm := hb _ hmem
  refine ⟨ws₁.flatten, ws₂.flatten, ws, by simp, ?_, ?_, hmark.1, hbm, hmark.2⟩
  · refine ⟨zs₁, ws₁, hs₁, fun z hz => ⟨(hb z (List.mem_append_left _ hz)).1, hlt₁ z hz⟩,
      forall₂_imp_of_mem hf₁ fun z hz y hy => (isItemAt_cons_iff (hlt₁ z hz).ne').1 hy, rfl,
      fun z hz hzs => ?_⟩
    rcases eq_or_lt_of_le hz.2 with rfl | hlt'
    · exact ⟨⟨_, hW⟩, hmark.2⟩
    · have hnot : z ∉ zs₁ ++ m.height T :: zs₂ := by
        rw [List.mem_append, List.mem_cons]
        rintro (h1 | rfl | h1)
        · exact hzs h1
        · exact lt_irrefl _ hlt'
        · exact lt_irrefl _ (hlt'.trans (hgt z h1))
      obtain ⟨h1, h2⟩ := hr z ⟨hz.1, hz.2.trans hbm.2.le⟩ hnot
      exact ⟨h1, fun m₁ hm₁ => h2 m₁ (List.mem_cons_of_mem _ hm₁)⟩
  · refine ⟨zs₂, ws₂, hs₂, fun z hz => ⟨hgt z hz,
      (hb z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))).2⟩,
      forall₂_imp_of_mem hf₂ fun z hz y hy => (isItemAt_cons_iff (hgt z hz).ne).1 hy, rfl,
      fun z hz hzs => ?_⟩
    rcases eq_or_lt_of_le hz.1 with rfl | hlt'
    · exact ⟨⟨_, hW⟩, hmark.2⟩
    · have hnot : z ∉ zs₁ ++ m.height T :: zs₂ := by
        rw [List.mem_append, List.mem_cons]
        rintro (h1 | rfl | h1)
        · exact lt_irrefl _ (hlt'.trans (hlt₁ z h1))
        · exact lt_irrefl _ hlt'
        · exact hzs h1
      obtain ⟨h1, h2⟩ := hr z ⟨hbm.1.le.trans hz.1, hz.2⟩ hnot
      exact ⟨h1, fun m₁ hm₁ => h2 m₁ (List.mem_cons_of_mem _ hm₁)⟩

/-- A mark that is read and not repeated may be forgotten: the remaining marks are read. -/
theorem IsWordIn.of_cons {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {M : List (Mark a c)}
    {m : Mark a c} {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a' b' (m :: M) w)
    (hm : m ∉ M) : ∃ w₀, T.IsWordIn x₀ x₁ a' b' M w₀ := by
  by_cases hz : m.height T ∈ Icc a' b'
  · obtain ⟨w₁, w₂, ws, -, h1, h2, -, hb, -⟩ := h.exists_of_cons hm hz
    exact ⟨w₁ ++ w₂, h1.append hb.1.le hb.2.le h2⟩
  · exact ⟨w, (isWordIn_cons_iff hz).1 h⟩

/-- The word of a band with a further mark. Let all levels of a window but `z₀` be regular
and without marks, and let the window read as `I`. With a further mark, at a height of the
window, it reads as the curls of the mark followed by `I` when the mark is not above `z₀`,
and as `I` followed by the curls of the mark when it is not below `z₀`. The level of the mark
carries no other mark. -/
theorem IsWordIn.band_cases {T : TangleB a c} {x₀ x₁ a₁ b₁ z₀ : ℝ} {M : List (Mark a c)}
    {I : List (Slab RibbonCat.sig)} (hI : T.IsWordIn x₀ x₁ a₁ b₁ M I)
    (hreg : ∀ z ∈ Icc a₁ b₁, z ≠ z₀ →
      (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z)
    {m : Mark a c} (hm : m ∉ M) (hz : m.height T ∈ Icc a₁ b₁)
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn x₀ x₁ a₁ b₁ (m :: M) w) :
    ∃ ws, T.IsMarkAt x₀ x₁ (m.height T) m ws ∧ (∀ m₁ ∈ M, m₁.height T ≠ m.height T) ∧
      ((m.height T ≤ z₀ ∧ w = ws ++ I) ∨ (z₀ ≤ m.height T ∧ w = I ++ ws)) := by
  obtain ⟨w₁, w₂, ws, rfl, h1, h2, hmark, hb, hM⟩ := h.exists_of_cons hm hz
  obtain ⟨L, R, s, xa, xb, -, -, -, -, -, -, -, -, hW⟩ := hmark.exists_windows
  have hreg' : ∀ z ∈ Icc a₁ b₁, z ≠ z₀ ∨ z = m.height T →
      (∃ l, T.IsLevelWord x₀ x₁ z l) ∧ ∀ m ∈ M, m.height T ≠ z := by
    rintro z hz (hne | rfl)
    · exact hreg z hz hne
    · exact ⟨⟨_, hW⟩, hM⟩
  refine ⟨ws, hmark, hM, ?_⟩
  rcases le_total (m.height T) z₀ with hle | hle
  · refine Or.inl ⟨hle, ?_⟩
    have h3 : w₁ = [] := h1.unique (isWordIn_nil fun z hz' => hreg' z ⟨hz'.1, hz'.2.trans hz.2⟩
      (or_iff_not_imp_right.2 fun hne => (lt_of_lt_of_le (lt_of_le_of_ne hz'.2 hne) hle).ne))
    have h4 : w₂ = I := h2.unique (hI.move_bot (hb.1.trans hb.2).le hb.2.le fun z hz' => by
      rw [uIcc_of_le hb.1.le] at hz'
      exact hreg' z ⟨hz'.1, hz'.2.trans hz.2⟩
        (or_iff_not_imp_right.2 fun hne => (lt_of_lt_of_le (lt_of_le_of_ne hz'.2 hne) hle).ne))
    rw [h3, h4, List.nil_append]
  · refine Or.inr ⟨hle, ?_⟩
    have h3 : w₂ = [] := h2.unique (isWordIn_nil fun z hz' => hreg' z ⟨hz.1.trans hz'.1, hz'.2⟩
      (or_iff_not_imp_right.2 fun hne =>
        (lt_of_le_of_lt hle (lt_of_le_of_ne hz'.1 (Ne.symm hne))).ne'))
    have h4 : w₁ = I := h1.unique (hI.move_top (hb.1.trans hb.2).le hb.1.le fun z hz' => by
      rw [uIcc_of_ge hb.2.le] at hz'
      exact hreg' z ⟨hz.1.trans hz'.1, hz'.2⟩
        (or_iff_not_imp_right.2 fun hne =>
          (lt_of_le_of_lt hle (lt_of_le_of_ne hz'.1 (Ne.symm hne))).ne'))
    rw [h3, h4, List.append_nil]

/-! ### Points of a component and regular levels -/

/-- The points of a component at the interior parameters lie in the open box. -/
theorem comp_mem_of_mem_interior (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t : ℝ}
    (ht : t ∈ interior (familyDomain (a := a) (c := c) κ)) :
    (0 < (T.comp κ t).1 ∧ (T.comp κ t).1 < T.width) ∧
      0 < (T.comp κ t).2.2 ∧ (T.comp κ t).2.2 < T.height := by
  rcases κ with i | j
  · have h1 : interior (familyDomain (a := a) (c := c) (Sum.inl i)) = Ioo 0 1 := interior_Icc
    rw [h1] at ht
    have h := T.arc_mem_openBox i t ht
    exact ⟨⟨h.1, h.2.1⟩, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · have h := T.circle_mem_openBox j t
    exact ⟨⟨h.1, h.2.1⟩, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- A parameter of a component at which the height is strictly between the bottom and the top
of the box is an interior parameter. -/
theorem mem_interior_familyDomain (T : TangleB a c) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ)
    (hz : 0 < (T.comp κ t).2.2 ∧ (T.comp κ t).2.2 < T.height) :
    t ∈ interior (familyDomain (a := a) (c := c) κ) := by
  rcases κ with i | j
  · have h1 : interior (familyDomain (a := a) (c := c) (Sum.inl i)) = Ioo 0 1 := interior_Icc
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    rw [h1]
    refine ⟨lt_of_le_of_ne ht'.1 ?_, lt_of_le_of_ne ht'.2 ?_⟩
    · rintro rfl
      rcases (T.arc_zero_mem i).2.2.2 with h | h
      · exact hz.1.ne' h
      · exact hz.2.ne h
    · rintro rfl
      rcases (T.arc_one_mem i).2.2.2 with h | h
      · exact hz.1.ne' h
      · exact hz.2.ne h
  · have h1 : interior (familyDomain (a := a) (c := c) (Sum.inr j)) = univ := interior_univ
    rw [h1]
    exact mem_univ t

/-- The slabs of a mark at its level are unique. -/
theorem IsMarkAt.unique {T : TangleB a c} {x₀ x₁ z : ℝ} {m : Mark a c}
    {ws ws' : List (Slab RibbonCat.sig)} (h : T.IsMarkAt x₀ x₁ z m ws)
    (h' : T.IsMarkAt x₀ x₁ z m ws') : ws = ws' := by
  obtain ⟨-, -, -, -, -, -, -, L, R, hL, hR, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, L', R', hL', hR', rfl⟩ := h'
  rw [hL.unique hL', hR.unique hR']

/-- A point of a component on a regular level is a possible position of a mark. -/
theorem IsLevelWord.exists_isMarkAt {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsLevelWord x₀ x₁ z l) {m : Mark a c}
    (hdom : m.param ∈ familyDomain (a := a) (c := c) m.comp) (hz : m.height T = z)
    (hx₀ : x₀ < (T.comp m.comp m.param).1) (hx₁ : (T.comp m.comp m.param).1 < x₁) :
    ∃ ws, T.IsMarkAt x₀ x₁ z m ws := by
  have hJ := T.comp_mem_jets m.comp hdom
  have hj₀ : (T.comp m.comp m.param, deriv (T.comp m.comp) m.param) ∈ T.levelJets x₀ x₁ z :=
    ⟨hJ, hz, hx₀, hx₁⟩
  obtain ⟨L, R, -, hL, hR⟩ := h.2.split_of_mem hj₀
  obtain ⟨js, hjs, hpw, hreg, -⟩ := h.2
  refine ⟨_, h.1, hdom, hz, hx₀, hx₁, hreg _ ((hjs _).2 hj₀), fun j hj hpr => ?_, L, R, hL, hR,
    rfl⟩
  have hjx : j.1.1 = (T.comp m.comp m.param).1 := (Prod.ext_iff.1 hpr).1
  have hjz : j.1.2.2 = z := ((Prod.ext_iff.1 hpr).2).trans hz
  by_contra hne
  have hjj : j ≠ (T.comp m.comp m.param, deriv (T.comp m.comp) m.param) := fun h =>
    hne (by rw [h])
  exact fst_ne_of_pairwise_fst_lt hpw ((hjs j).2 ⟨hj, hjz, hjx ▸ hx₀, hjx ▸ hx₁⟩)
    ((hjs _).2 hj₀) hjj hjx

/-- The height along a component is continuous. -/
private theorem tendsto_comp_height (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t₀ : ℝ) :
    Tendsto (fun t => (T.comp κ t).2.2) (𝓝 t₀) (𝓝 (T.comp κ t₀).2.2) :=
  (continuous_snd.comp (continuous_snd.comp (T.comp_contDiff κ).continuous)).continuousAt

/-- The abscissa along a component is continuous. -/
private theorem tendsto_comp_fst (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t₀ : ℝ) :
    Tendsto (fun t => (T.comp κ t).1) (𝓝 t₀) (𝓝 (T.comp κ t₀).1) :=
  (continuous_fst.comp (T.comp_contDiff κ).continuous).continuousAt

/-- A mark may be moved a little along its component: the level of the moved mark reads as
the same curls. -/
theorem IsMarkAt.eventually_param {T : TangleB a c} {x₀ x₁ : ℝ} {κ : Fin a ⊕ Fin c} {t₀ : ℝ}
    {n : ℤ} {ws : List (Slab RibbonCat.sig)}
    (h : T.IsMarkAt x₀ x₁ (T.comp κ t₀).2.2 ⟨κ, t₀, n⟩ ws)
    (hz : 0 < (T.comp κ t₀).2.2 ∧ (T.comp κ t₀).2.2 < T.height) :
    ∀ᶠ t in 𝓝 t₀, t ∈ familyDomain (a := a) (c := c) κ →
      T.IsMarkAt x₀ x₁ (T.comp κ t).2.2 ⟨κ, t, n⟩ ws := by
  obtain ⟨L, R, s, xa, xb, h0a, ham, hmb, hb1, rfl, hA, hM, hB, -⟩ :=
    IsMarkAt.exists_windows (m := ⟨κ, t₀, n⟩) h
  have hcz := T.tendsto_comp_height κ t₀
  have hx : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).1 ∈ Ioo xa xb :=
    (T.tendsto_comp_fst κ t₀).eventually_mem (Ioo_mem_nhds ham hmb)
  have hI : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).2.2 ∈ Icc 0 T.height :=
    hcz.eventually_mem (Icc_mem_nhds hz.1 hz.2)
  filter_upwards [hx, hI, hcz.eventually hA.eventually_nhds, hcz.eventually hM.eventually_nhds,
    hcz.eventually hB.eventually_nhds] with t ht htI hA' hM' hB' hdom
  exact isMarkAt_of_windows (m := ⟨κ, t, n⟩) hdom rfl h0a ht.1 ht.2 hb1 (hA' htI) (hM' htI)
    (hB' htI)

/-- A point of a component on a regular level cuts the word of the level, and a mark near this
point reads as its curls between the two parts of the word. -/
theorem IsLevelWord.exists_eventually_isMarkAt {T : TangleB a c} {x₀ x₁ : ℝ}
    {κ : Fin a ⊕ Fin c} {t₀ : ℝ} {l : List Bool}
    (h : T.IsLevelWord x₀ x₁ (T.comp κ t₀).2.2 l)
    (ht₀ : t₀ ∈ familyDomain (a := a) (c := c) κ)
    (hx : x₀ < (T.comp κ t₀).1 ∧ (T.comp κ t₀).1 < x₁)
    (hz : 0 < (T.comp κ t₀).2.2 ∧ (T.comp κ t₀).2.2 < T.height) (n : ℤ) :
    ∃ (L R : List Bool) (s : Bool), l = L ++ s :: R ∧
      ∀ᶠ t in 𝓝 t₀, t ∈ familyDomain (a := a) (c := c) κ →
        T.IsMarkAt x₀ x₁ (T.comp κ t).2.2 ⟨κ, t, n⟩ (twistSlabs n s L R) := by
  obtain ⟨ws, hws⟩ := h.exists_isMarkAt (m := ⟨κ, t₀, n⟩) ht₀ rfl hx.1 hx.2
  obtain ⟨L, R, s, xa, xb, -, -, -, -, rfl, -, -, -, hW⟩ :=
    IsMarkAt.exists_windows (m := ⟨κ, t₀, n⟩) hws
  exact ⟨L, R, s, h.unique hW, hws.eventually_param hz⟩

/-! ### A point on the level of a layer, away from the node -/

/-- Below a bound `b` there is a number that exceeds `a < b` and finitely many values smaller
than `b`. -/
private theorem exists_between_of_forall_lt {α : Type*} (f : α → ℝ) (l : List α) {a b : ℝ}
    (hab : a < b) (hl : ∀ j ∈ l, f j < b) : ∃ ξ, a < ξ ∧ ξ < b ∧ ∀ j ∈ l, f j < ξ := by
  induction l with
  | nil => exact ⟨(a + b) / 2, by linarith, by linarith, by simp⟩
  | cons j l ih =>
    obtain ⟨ξ, h1, h2, h3⟩ := ih fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')
    have hj : f j < b := hl j List.mem_cons_self
    refine ⟨max ξ ((f j + b) / 2), lt_of_lt_of_le h1 (le_max_left _ _),
      max_lt h2 (by linarith), ?_⟩
    intro j' hj'
    rcases List.mem_cons.1 hj' with rfl | hj'
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact lt_of_lt_of_le (h3 j' hj') (le_max_left _ _)

/-- Above a bound `a` there is a number that is smaller than `b > a` and than finitely many
values larger than `a`. -/
private theorem exists_between_of_forall_gt {α : Type*} (f : α → ℝ) (l : List α) {a b : ℝ}
    (hab : a < b) (hl : ∀ j ∈ l, a < f j) : ∃ ξ, a < ξ ∧ ξ < b ∧ ∀ j ∈ l, ξ < f j := by
  obtain ⟨ξ, h1, h2, h3⟩ := exists_between_of_forall_lt (fun j => -f j) l (neg_lt_neg hab)
    fun j hj => neg_lt_neg (hl j hj)
  exact ⟨-ξ, by linarith, by linarith, fun j hj => by linarith [h3 j hj]⟩

/-- A strand word of a window is cut around one of its points: there are two abscissas, one on
each side of the point, such that the window between them contains only this point, the window
on its left reads the part of the word before the point and the window on its right the part
after it. -/
theorem IsStrandWord.exists_cut {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l) {j₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj₀ : j₀ ∈ T.levelJets x₀ x₁ z) :
    ∃ (L R : List Bool) (ξ ξ' : ℝ), l = L ++ decide (j₀.2.2.2 < 0) :: R ∧ x₀ < ξ ∧
      ξ < j₀.1.1 ∧ j₀.1.1 < ξ' ∧ ξ' < x₁ ∧ T.IsStrandWord x₀ ξ z L ∧
      T.IsLevelWord ξ ξ' z [decide (j₀.2.2.2 < 0)] ∧ T.IsStrandWord ξ' x₁ z R := by
  obtain ⟨js, hjs, hpw, hreg, rfl⟩ := h
  obtain ⟨js₁, js₂, rfl⟩ := List.append_of_mem ((hjs j₀).2 hj₀)
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨hpw₁, ⟨hlt₂, hpw₂⟩, hlt⟩ := hpw
  have hlt₁ : ∀ j ∈ js₁, j.1.1 < j₀.1.1 := fun j hj => hlt j hj j₀ List.mem_cons_self
  obtain ⟨ξ, hξ0, hξ1, hξ⟩ := exists_between_of_forall_lt (fun j => j.1.1) js₁ hj₀.2.2.1 hlt₁
  obtain ⟨ξ', hξ'0, hξ'1, hξ'⟩ := exists_between_of_forall_gt (fun j => j.1.1) js₂ hj₀.2.2.2 hlt₂
  have hmem : ∀ j, j ∈ T.jets → j.1.2.2 = z → x₀ < j.1.1 → j.1.1 < x₁ →
      j ∈ js₁ ∨ j = j₀ ∨ j ∈ js₂ := fun j h1 h2 h3 h4 => by
    have h5 := (hjs j).2 ⟨h1, h2, h3, h4⟩
    rw [List.mem_append, List.mem_cons] at h5
    exact h5
  have hsub : ∀ j, j ∈ js₁ ∨ j = j₀ ∨ j ∈ js₂ → j ∈ T.levelJets x₀ x₁ z := fun j hj =>
    (hjs j).1 (by rw [List.mem_append, List.mem_cons]; exact hj)
  have h01 : ξ < ξ' := hξ1.trans hξ'0
  refine ⟨jetSigns js₁, jetSigns js₂, ξ, ξ', ?_, hξ0, hξ1, hξ'0, hξ'1, ?_, ?_, ?_⟩
  · simp [jetSigns]
  · refine ⟨js₁, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hpw₁,
      fun j hj => hreg j (List.mem_append_left _ hj), rfl⟩
    · have h1 := hsub j (Or.inl hj)
      exact ⟨h1.1, h1.2.1, h1.2.2.1, hξ j hj⟩
    · rcases hmem j hj.1 hj.2.1 hj.2.2.1 (hj.2.2.2.trans (h01.trans hξ'1)) with h1 | rfl | h1
      · exact h1
      · exact absurd hj.2.2.2 (not_lt.2 hξ1.le)
      · exact absurd hj.2.2.2 (not_lt.2 (hξ1.trans (hlt₂ j h1)).le)
  · refine ⟨fun j hj hz => ⟨fun hx => ?_, fun hx => ?_⟩, [j₀],
      fun j => ⟨fun hj => ?_, fun hj => ?_⟩, List.pairwise_singleton _ _, fun j hj => ?_, rfl⟩
    · have hx0 : x₀ < j.1.1 := hx ▸ hξ0
      have hx1 : j.1.1 < x₁ := hx ▸ h01.trans hξ'1
      rcases hmem j hj hz hx0 hx1 with h1 | rfl | h1
      · exact (hξ j h1).ne hx
      · exact hξ1.ne' hx
      · exact (hξ1.trans (hlt₂ j h1)).ne' hx
    · have hx0 : x₀ < j.1.1 := hx ▸ hξ0.trans h01
      have hx1 : j.1.1 < x₁ := hx ▸ hξ'1
      rcases hmem j hj hz hx0 hx1 with h1 | rfl | h1
      · exact ((hlt₁ j h1).trans hξ'0).ne hx
      · exact hξ'0.ne hx
      · exact (hξ' j h1).ne' hx
    · rw [List.mem_singleton] at hj
      subst hj
      exact ⟨hj₀.1, hj₀.2.1, hξ1, hξ'0⟩
    · rcases hmem j hj.1 hj.2.1 (hξ0.trans hj.2.2.1) (hj.2.2.2.trans hξ'1) with h1 | rfl | h1
      · exact absurd hj.2.2.1 (not_lt.2 (hξ j h1).le)
      · exact List.mem_singleton_self _
      · exact absurd hj.2.2.2 (not_lt.2 (hξ' j h1).le)
    · rw [List.mem_singleton] at hj
      subst hj
      exact hreg _ (List.mem_append_right _ List.mem_cons_self)
  · refine ⟨js₂, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hpw₂,
      fun j hj => hreg j (List.mem_append_right _ (List.mem_cons_of_mem _ hj)), rfl⟩
    · have h1 := hsub j (Or.inr (Or.inr hj))
      exact ⟨h1.1, h1.2.1, hξ' j hj, h1.2.2.2⟩
    · rcases hmem j hj.1 hj.2.1 ((hξ0.trans h01).trans hj.2.2.1) hj.2.2.2 with h1 | rfl | h1
      · exact absurd hj.2.2.1 (not_lt.2 ((hlt₁ j h1).trans hξ'0).le)
      · exact absurd hj.2.2.1 (not_lt.2 hξ'0.le)
      · exact h1

/-- FAR, on the left. A point of a component on the level of a layer, on the left of its
node, cuts the left word of the layer; a mark near this point reads as its curls between the
first part of the left word and the rest of the level, which is the source of the layer for a
mark below the level and its target for a mark above. -/
theorem exists_eventually_isMarkAt_left {T : TangleB a c} {x₀ x₁ z₀ x : ℝ}
    {s : Slab RibbonCat.sig} (hc : T.IsClearLevel x₀ x₁ z₀) (hx₁ : x < x₁)
    (hn : T.IsNode (x, z₀) s.gen) (hL : T.IsStrandWord x₀ x z₀ s.left)
    (hR : T.IsStrandWord x x₁ z₀ s.right) (hz : 0 < z₀ ∧ z₀ < T.height)
    {κ : Fin a ⊕ Fin c} {t₀ : ℝ} (ht₀ : t₀ ∈ familyDomain (a := a) (c := c) κ)
    (hκ : (T.comp κ t₀).2.2 = z₀) (hlt : x₀ < (T.comp κ t₀).1 ∧ (T.comp κ t₀).1 < x) (n : ℤ) :
    ∃ (l m : List Bool) (σ : Bool), s.left = l ++ σ :: m ∧
      ∀ᶠ t in 𝓝 t₀, t ∈ familyDomain (a := a) (c := c) κ →
        ((T.comp κ t).2.2 < z₀ → T.IsMarkAt x₀ x₁ (T.comp κ t).2.2 ⟨κ, t, n⟩
          (twistSlabs n σ l (m ++ (s.gen.dom ++ s.right)))) ∧
        (z₀ < (T.comp κ t).2.2 → T.IsMarkAt x₀ x₁ (T.comp κ t).2.2 ⟨κ, t, n⟩
          (twistSlabs n σ l (m ++ (s.gen.cod ++ s.right)))) := by
  have hj₀ : (T.comp κ t₀, deriv (T.comp κ) t₀) ∈ T.levelJets x₀ x z₀ :=
    ⟨T.comp_mem_jets κ ht₀, hκ, hlt.1, hlt.2⟩
  obtain ⟨l, m, ξ, ξ', hs, hξ0, hξ1, hξ'0, hξ'1, hA, hM, hB⟩ := hL.exists_cut hj₀
  have hA' : T.IsLevelWord x₀ ξ z₀ l := ⟨fun j hj hjz => ⟨(hc j hj hjz).1, (hM.1 j hj hjz).1⟩, hA⟩
  have hLay : T.IsLayerAt ξ' x₁ z₀ ⟨m, s.gen, s.right⟩ :=
    ⟨fun j hj hjz => ⟨(hM.1 j hj hjz).2, (hc j hj hjz).2⟩, x, hξ'1, hx₁, hn, hB, hR⟩
  refine ⟨l, m, _, hs, ?_⟩
  have hcz := T.tendsto_comp_height κ t₀
  rw [hκ] at hcz
  have hx : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).1 ∈ Ioo ξ ξ' :=
    (T.tendsto_comp_fst κ t₀).eventually_mem (Ioo_mem_nhds hξ1 hξ'0)
  have hI : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).2.2 ∈ Icc 0 T.height :=
    hcz.eventually_mem (Icc_mem_nhds hz.1 hz.2)
  filter_upwards [hx, hI, hcz.eventually hA'.eventually_nhds,
    hcz.eventually hM.eventually_nhds, hcz.eventually (hLay.eventually_nhds hz)]
    with t ht htI hAt hMt hBt hdom
  exact ⟨fun h => isMarkAt_of_windows (m := ⟨κ, t, n⟩) hdom rfl hξ0 ht.1 ht.2 (hξ'1.trans hx₁)
      (hAt htI) (hMt htI) (hBt.1 h),
    fun h => isMarkAt_of_windows (m := ⟨κ, t, n⟩) hdom rfl hξ0 ht.1 ht.2 (hξ'1.trans hx₁)
      (hAt htI) (hMt htI) (hBt.2 h)⟩

/-- FAR, on the right. A point of a component on the level of a layer, on the right of its
node, cuts the right word of the layer; a mark near this point reads as its curls between the
rest of the level, which is the source of the layer for a mark below the level and its target
for a mark above, and the last part of the right word. -/
theorem exists_eventually_isMarkAt_right {T : TangleB a c} {x₀ x₁ z₀ x : ℝ}
    {s : Slab RibbonCat.sig} (hc : T.IsClearLevel x₀ x₁ z₀) (hx₀ : x₀ < x)
    (hn : T.IsNode (x, z₀) s.gen) (hL : T.IsStrandWord x₀ x z₀ s.left)
    (hR : T.IsStrandWord x x₁ z₀ s.right) (hz : 0 < z₀ ∧ z₀ < T.height)
    {κ : Fin a ⊕ Fin c} {t₀ : ℝ} (ht₀ : t₀ ∈ familyDomain (a := a) (c := c) κ)
    (hκ : (T.comp κ t₀).2.2 = z₀) (hlt : x < (T.comp κ t₀).1 ∧ (T.comp κ t₀).1 < x₁) (n : ℤ) :
    ∃ (m r : List Bool) (σ : Bool), s.right = m ++ σ :: r ∧
      ∀ᶠ t in 𝓝 t₀, t ∈ familyDomain (a := a) (c := c) κ →
        ((T.comp κ t).2.2 < z₀ → T.IsMarkAt x₀ x₁ (T.comp κ t).2.2 ⟨κ, t, n⟩
          (twistSlabs n σ (s.left ++ (s.gen.dom ++ m)) r)) ∧
        (z₀ < (T.comp κ t).2.2 → T.IsMarkAt x₀ x₁ (T.comp κ t).2.2 ⟨κ, t, n⟩
          (twistSlabs n σ (s.left ++ (s.gen.cod ++ m)) r)) := by
  have hj₀ : (T.comp κ t₀, deriv (T.comp κ) t₀) ∈ T.levelJets x x₁ z₀ :=
    ⟨T.comp_mem_jets κ ht₀, hκ, hlt.1, hlt.2⟩
  obtain ⟨m, r, ξ, ξ', hs, hξ0, hξ1, hξ'0, hξ'1, hA, hM, hB⟩ := hR.exists_cut hj₀
  have hB' : T.IsLevelWord ξ' x₁ z₀ r := ⟨fun j hj hjz => ⟨(hM.1 j hj hjz).2, (hc j hj hjz).2⟩, hB⟩
  have hLay : T.IsLayerAt x₀ ξ z₀ ⟨s.left, s.gen, m⟩ :=
    ⟨fun j hj hjz => ⟨(hc j hj hjz).1, (hM.1 j hj hjz).1⟩, x, hx₀, hξ0, hn, hL, hA⟩
  refine ⟨m, r, _, hs, ?_⟩
  have hcz := T.tendsto_comp_height κ t₀
  rw [hκ] at hcz
  have hx : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).1 ∈ Ioo ξ ξ' :=
    (T.tendsto_comp_fst κ t₀).eventually_mem (Ioo_mem_nhds hξ1 hξ'0)
  have hI : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).2.2 ∈ Icc 0 T.height :=
    hcz.eventually_mem (Icc_mem_nhds hz.1 hz.2)
  filter_upwards [hx, hI, hcz.eventually hB'.eventually_nhds,
    hcz.eventually hM.eventually_nhds, hcz.eventually (hLay.eventually_nhds hz)]
    with t ht htI hBt hMt hAt hdom
  exact ⟨fun h => isMarkAt_of_windows (m := ⟨κ, t, n⟩) hdom rfl (hx₀.trans hξ0) ht.1 ht.2 hξ'1
      (hAt.1 h) (hMt htI) (hBt htI),
    fun h => isMarkAt_of_windows (m := ⟨κ, t, n⟩) hdom rfl (hx₀.trans hξ0) ht.1 ht.2 hξ'1
      (hAt.2 h) (hMt htI) (hBt htI)⟩

namespace RibbonCat

/-! ### Words with curls in the ribbon category -/

/-- Two words, each of which is one of two given words with the same morphism, have the same
morphism. -/
theorem ofWord_eq_of_eq_or {X Y : List (Slab sig)}
    (hXY : ∀ (l l' : List Bool) (h : IsPath l X l') (h' : IsPath l Y l'),
      ofWord X h = ofWord Y h')
    {w w' : List (Slab sig)} (hw : w = X ∨ w = Y) (hw' : w' = X ∨ w' = Y) {l l' : List Bool}
    (h : IsPath l w l') (h' : IsPath l w' l') : ofWord w h = ofWord w' h' := by
  rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
  · rfl
  · exact hXY l l' h h'
  · exact (hXY l l' h' h).symm
  · rfl

/-- A part of a word may be replaced by a word with the same morphism. -/
theorem ofWord_eq_of_middle {v w : List Bool} {wb wt x x' : List (Slab sig)}
    (hp : IsPath v (wb ++ (x ++ wt)) w) (hp' : IsPath v (wb ++ (x' ++ wt)) w)
    (hx : ∀ (l l' : List Bool) (h : IsPath l x l') (h' : IsPath l x' l'),
      ofWord x h = ofWord x' h') : ofWord _ hp = ofWord _ hp' := by
  have e : ∀ y : List (Slab sig), y.map (Slab.addLeft [] ∘ Slab.addRight []) = y := fun y => by
    rw [Slab.addLeft_nil, Slab.addRight_nil, Function.id_comp, List.map_id]
  have hq : IsPath v (wb ++ (x.map (Slab.addLeft [] ∘ Slab.addRight []) ++ wt)) w := by
    rw [e]
    exact hp
  have hq' : IsPath v (wb ++ (x'.map (Slab.addLeft [] ∘ Slab.addRight []) ++ wt)) w := by
    rw [e]
    exact hp'
  exact ((ofWord_congr (by rw [e]) hp hq).trans (ofWord_eq_of_window hq hq' hx)).trans
    (ofWord_congr (by rw [e]) hq' hp')

/-- No curls: the mark of multiplicity zero reads as the empty word. -/
theorem twistSlabs_zero (s : Bool) (L R : List Bool) : twistSlabs 0 s L R = [] := by
  simp [twistSlabs]

/-- A path along the curls of a mark of nonzero multiplicity starts and ends at the word of
the level of the mark. -/
theorem eq_of_isPath_twistSlabs {n : ℤ} (hn : n ≠ 0) {s : Bool} {L R X Y : List Bool}
    (h : IsPath (S := sig) X (twistSlabs n s L R) Y) : X = L ++ s :: R ∧ Y = L ++ s :: R := by
  obtain ⟨rfl, h1⟩ := isPath_twistSlabs_iff.1 h
  exact ⟨h1 hn, h1 hn⟩

/-- A slab followed by curls is a path only if there are no curls, unless the target of the
slab has the length of the word of the level of the curls. -/
theorem twistSlabs_eq_nil_of_isPath_cons {n : ℤ} {σ : Bool} {L R l l' : List Bool}
    {s : Slab sig} (h : IsPath l (s :: twistSlabs n σ L R) l')
    (hlen : s.tgt.length ≠ L.length + 1 + R.length) : twistSlabs n σ L R = [] := by
  by_contra hne
  have hn : n ≠ 0 := fun h0 => hne (by rw [h0]; exact twistSlabs_zero σ L R)
  have h1 := (eq_of_isPath_twistSlabs hn h.2).1
  exact hlen (by rw [h1]; simp; omega)

/-- Curls followed by a slab are a path only if there are no curls, unless the source of the
slab has the length of the word of the level of the curls. -/
theorem twistSlabs_eq_nil_of_isPath_append {n : ℤ} {σ : Bool} {L R l l' : List Bool}
    {s : Slab sig} (h : IsPath l (twistSlabs n σ L R ++ [s]) l')
    (hlen : s.src.length ≠ L.length + 1 + R.length) : twistSlabs n σ L R = [] := by
  by_contra hne
  have hn : n ≠ 0 := fun h0 => hne (by rw [h0]; exact twistSlabs_zero σ L R)
  obtain ⟨Y, h1, h2⟩ := isPath_append_iff.1 h
  have h3 := (eq_of_isPath_twistSlabs hn h1).2
  have h4 : Y = s.src := h2.1
  exact hlen (by rw [← h4, h3]; simp; omega)

/-- Two blocks of curls on the same strand commute. -/
theorem ofWord_twist_comm_same (n n' : ℤ) (σ : Bool) (L R : List Bool) {l l' : List Bool}
    (h : IsPath l (twistSlabs n σ L R ++ twistSlabs n' σ L R) l')
    (h' : IsPath l (twistSlabs n' σ L R ++ twistSlabs n σ L R) l') :
    ofWord _ h = ofWord _ h' := by
  by_cases h0 : n = 0 ∧ n' = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rfl
  · have hl : l = L ++ σ :: R ∧ l' = L ++ σ :: R := by
      obtain ⟨Y, h1, h2⟩ := isPath_append_iff.1 h
      by_cases hn : n = 0
      · have hn' : n' ≠ 0 := fun h3 => h0 ⟨hn, h3⟩
        rw [hn, twistSlabs_zero] at h1
        have h3 : l = Y := h1
        rw [h3]
        exact eq_of_isPath_twistSlabs hn' h2
      · obtain ⟨h3, h4⟩ := eq_of_isPath_twistSlabs hn h1
        rw [h4] at h2
        exact ⟨h3, isPath_tgt_unique h2 (isPath_twistSlabs n' σ L R)⟩
    obtain ⟨rfl, rfl⟩ := hl
    rw [ofWord_twist_add n n' σ L R h (isPath_twistSlabs _ σ L R),
      ofWord_twist_add n' n σ L R h' (isPath_twistSlabs _ σ L R)]
    exact ofWord_congr (by rw [add_comm]) _ _

/-- Two blocks of curls on one level commute: on the same strand the curls add up, on
different strands the two blocks pass each other. -/
theorem ofWord_twist_comm (n n' : ℤ) {σ σ' : Bool} {L R L' R' : List Bool}
    (e : L ++ σ :: R = L' ++ σ' :: R') {l l' : List Bool}
    (h : IsPath l (twistSlabs n σ L R ++ twistSlabs n' σ' L' R') l')
    (h' : IsPath l (twistSlabs n' σ' L' R' ++ twistSlabs n σ L R) l') :
    ofWord _ h = ofWord _ h' := by
  rcases List.append_eq_append_iff.1 e with ⟨m, hL, hm⟩ | ⟨m, hL, hm⟩
  · cases m with
    | nil =>
      rw [List.append_nil] at hL
      rw [List.nil_append, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      subst hL
      exact ofWord_twist_comm_same n n' _ _ _ h h'
    | cons τ m =>
      rw [List.cons_append, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      subst hL
      exact ofWord_twist_twist n n' _ _ _ _ _ h h'
  · cases m with
    | nil =>
      rw [List.append_nil] at hL
      rw [List.nil_append, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      subst hL
      exact ofWord_twist_comm_same n n' _ _ _ h h'
    | cons τ m =>
      rw [List.cons_append, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      subst hL
      exact (ofWord_twist_twist n' n _ _ _ _ _ h' h).symm

end RibbonCat

/-! ### A point on the level of a layer -/

/-- The reading of a mark depends only on the marked point and the multiplicity. -/
theorem IsMarkAt.congr_point {T : TangleB a c} {x₀ x₁ z : ℝ} {m m' : Mark a c}
    {ws : List (Slab RibbonCat.sig)} (h : T.IsMarkAt x₀ x₁ z m ws)
    (hd : m'.param ∈ familyDomain (a := a) (c := c) m'.comp)
    (hp : T.comp m'.comp m'.param = T.comp m.comp m.param) (hn : m'.mult = m.mult) :
    T.IsMarkAt x₀ x₁ z m' ws := by
  have hv := T.deriv_comp_eq_of_comp_eq hd h.2.1 hp
  unfold IsMarkAt Mark.height at h ⊢
  rw [hp, hv, hn]
  exact ⟨h.1, hd, h.2.2⟩

/-- Readings of marks near a parameter `τ` of a component give the same readings near every
other parameter of the same point. -/
private theorem eventually_isMarkAt_shift {T : TangleB a c} {x₀ x₁ : ℝ} {κ : Fin a ⊕ Fin c}
    {t₀ τ : ℝ} {k : ℤ} (ht : t₀ = τ + k) (hper : ∀ r, T.comp κ (r + k) = T.comp κ r) {n : ℤ}
    {D : ℝ → Prop} {E : ℝ × ℝ × ℝ → List (Slab RibbonCat.sig) → Prop}
    (h : ∀ᶠ r in 𝓝 τ, D (r - τ) → ∀ ws, E (T.comp κ r) ws →
      T.IsMarkAt x₀ x₁ (T.comp κ r).2.2 ⟨κ, r, n⟩ ws) :
    ∀ᶠ t in 𝓝 t₀, t ∈ familyDomain (a := a) (c := c) κ → D (t - t₀) →
      ∀ ws, E (T.comp κ t) ws → T.IsMarkAt x₀ x₁ (T.comp κ t).2.2 ⟨κ, t, n⟩ ws := by
  have htend : Tendsto (fun t : ℝ => t - k) (𝓝 t₀) (𝓝 τ) := by
    have h1 : Tendsto (fun t : ℝ => t - k) (𝓝 t₀) (𝓝 (t₀ - k)) :=
      (continuous_id.sub continuous_const).continuousAt
    rwa [show t₀ - k = τ by rw [ht]; ring] at h1
  filter_upwards [htend.eventually h] with t h1 hdom hD ws hE
  have hcomp : T.comp κ t = T.comp κ (t - k) := by
    have h2 := hper (t - k)
    rwa [sub_add_cancel] at h2
  have hD' : D (t - k - τ) := by
    rwa [show t - k - τ = t - t₀ by rw [ht]; ring]
  rw [hcomp] at hE ⊢
  exact (h1 hD' ws hE).congr_point hdom hcomp rfl

/-- On the level of a layer, a point of the tangle in the window that is not over the node is a
regular point of the height and is alone over its point of the plane. -/
private theorem strand_aux {T : TangleB a c} {x₀ x₁ z₀ x : ℝ} {L R : List Bool}
    (hL : T.IsStrandWord x₀ x z₀ L) (hR : T.IsStrandWord x x₁ z₀ R)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hjz : j.1.2.2 = z₀) (hx₀ : x₀ < j.1.1)
    (hx₁ : j.1.1 < x₁) (hne : j.1.1 ≠ x) :
    j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, j'.1.2.2 = z₀ → j'.1.1 = j.1.1 → j' = j := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨js, hjs, hpw, hreg, -⟩ := hL
    have hjm : j ∈ js := (hjs j).2 ⟨hj, hjz, hx₀, hlt⟩
    refine ⟨hreg j hjm, fun j' hj' hjz' hjx' => ?_⟩
    by_contra hne'
    exact fst_ne_of_pairwise_fst_lt hpw ((hjs j').2 ⟨hj', hjz', hjx' ▸ hx₀, hjx' ▸ hlt⟩) hjm
      hne' hjx'
  · obtain ⟨js, hjs, hpw, hreg, -⟩ := hR
    have hjm : j ∈ js := (hjs j).2 ⟨hj, hjz, hgt, hx₁⟩
    refine ⟨hreg j hjm, fun j' hj' hjz' hjx' => ?_⟩
    by_contra hne'
    exact fst_ne_of_pairwise_fst_lt hpw ((hjs j').2 ⟨hj', hjz', hjx' ▸ hgt, hjx' ▸ hx₁⟩) hjm
      hne' hjx'

/-- LAYER. Let a point of a component lie on the level of a layer of the whole diagram. There
is a set of words, all with the same morphism of the ribbon category, that contains the word
of the band around the level with a further mark of multiplicity `n` near the point: the curls
of the mark followed by the slab of the layer for a mark below the level, and the slab
followed by the curls for a mark above it. -/
theorem IsLayerAt.exists_candidates {T : TangleB a c} {z₀ : ℝ} {s : Slab RibbonCat.sig}
    (h : T.IsLayerAt 0 T.width z₀ s) (hz : 0 < z₀ ∧ z₀ < T.height) {κ : Fin a ⊕ Fin c}
    {t₀ : ℝ} (ht₀ : t₀ ∈ familyDomain (a := a) (c := c) κ) (hκ : (T.comp κ t₀).2.2 = z₀)
    (n : ℤ) :
    ∃ C : List (Slab RibbonCat.sig) → Prop,
      (∀ᶠ t in 𝓝 t₀, t ∈ familyDomain (a := a) (c := c) κ →
        ∀ ws, T.IsMarkAt 0 T.width (T.comp κ t).2.2 ⟨κ, t, n⟩ ws →
          ((T.comp κ t).2.2 < z₀ → C (ws ++ [s])) ∧ (z₀ < (T.comp κ t).2.2 → C (s :: ws))) ∧
      ∀ w w', C w → C w' → ∀ (l l' : List Bool) (hp : IsPath l w l') (hp' : IsPath l w' l'),
        RibbonCat.ofWord w hp = RibbonCat.ofWord w' hp' := by
  have hlay := h
  obtain ⟨hc, x, hx0, hx1, hn, hL, hR⟩ := h
  have hbox := (T.comp_mem_of_mem_interior κ
    (T.mem_interior_familyDomain ht₀ (by rw [hκ]; exact hz))).1
  have hJ₀ := T.comp_mem_jets κ ht₀
  obtain ⟨Ls, g, Rs⟩ := s
  rcases lt_trichotomy (T.comp κ t₀).1 x with hlt | heq | hgt
  · -- the point is on the left of the node
    obtain ⟨l, m, σ, hs, hev⟩ :=
      exists_eventually_isMarkAt_left hc hx1 hn hL hR hz ht₀ hκ ⟨hbox.1, hlt⟩ n
    have hs' : Ls = l ++ σ :: m := hs
    subst hs'
    refine ⟨fun w => w = twistSlabs n σ l (m ++ (g.dom ++ Rs)) ++ [⟨l ++ σ :: m, g, Rs⟩] ∨
      w = ⟨l ++ σ :: m, g, Rs⟩ :: twistSlabs n σ l (m ++ (g.cod ++ Rs)), ?_, ?_⟩
    · filter_upwards [hev] with t ht hdom ws hws
      exact ⟨fun hlt' => Or.inl (by rw [hws.unique ((ht hdom).1 hlt')]),
        fun hgt' => Or.inr (by rw [hws.unique ((ht hdom).2 hgt')])⟩
    · exact fun w w' hw hw' l₁ l₂ hp hp' => RibbonCat.ofWord_eq_of_eq_or
        (fun l₁ l₂ h h' => RibbonCat.ofWord_twist_left n σ l m Rs g h h') hw hw' hp hp'
  · -- the point is on the node
    have hq : proj (T.comp κ t₀) = (x, z₀) := Prod.ext heq hκ
    cases g with
    | box b =>
      obtain ⟨p, s', t'⟩ := b
      obtain ⟨κ₁, κ₂, τ₁, τ₂, hτ₁, hτ₂, hz₁, hpr, hne, hev₁, hev₂⟩ :=
        IsLayerAt.exists_eventually_isMarkAt_cross hlay hz
      have hb₁ := (T.comp_mem_of_mem_interior κ₁
        (T.mem_interior_familyDomain hτ₁ (by rw [hz₁]; exact hz))).1
      have hz₂ : (T.comp κ₂ τ₂).2.2 = z₀ := (Prod.ext_iff.1 hpr).2.symm.trans hz₁
      have hx₁₂ : (T.comp κ₂ τ₂).1 = (T.comp κ₁ τ₁).1 := (Prod.ext_iff.1 hpr).1.symm
      have hJ₁ := T.comp_mem_jets κ₁ hτ₁
      have hJ₂ := T.comp_mem_jets κ₂ hτ₂
      have hx₁ : (T.comp κ₁ τ₁).1 = x := by
        by_contra hne'
        have h1 := (strand_aux hL hR hJ₁ hz₁ hb₁.1 hb₁.2 hne').2 _ hJ₂ hz₂ hx₁₂
        exact hne (congrArg Prod.fst h1).symm
      have hn' : T.IsCross (x, z₀) p s' t' := hn
      obtain ⟨j, hj, j', hj', -, -, -, hall, -⟩ := hn'
      have h0 := hall _ hJ₀ hq
      have h1 := hall _ hJ₁ (Prod.ext hx₁ hz₁)
      have h2 := hall _ hJ₂ (Prod.ext (hx₁₂.trans hx₁) hz₂)
      have h012 : T.comp κ t₀ = T.comp κ₁ τ₁ ∨ T.comp κ t₀ = T.comp κ₂ τ₂ := by
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          first
          | exact Or.inl (h0.trans h1.symm)
          | exact Or.inr (h0.trans h2.symm)
          | exact absurd (h1.trans h2.symm) hne
      rcases h012 with h01 | h02
      · -- the point is on the first branch of the crossing
        obtain ⟨rfl, k, hk, hper⟩ := T.exists_period_of_comp_eq ht₀ hτ₁ h01
        have hE := eventually_isMarkAt_shift (x₀ := 0) (x₁ := T.width) hk hper (n := n)
          (D := fun d => d ≠ 0)
          (E := fun P ws => (P.2.2 < z₀ ∧ ws = twistSlabs n s' Ls (t' :: Rs)) ∨
            (z₀ < P.2.2 ∧ ws = twistSlabs n s' (Ls ++ [t']) Rs))
          ((eventually_nhdsWithin_iff.1 (hev₁ n)).mono fun r hr hD ws hE => by
            rcases hE with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
            · exact (hr (sub_ne_zero.1 hD)).1 h3
            · exact (hr (sub_ne_zero.1 hD)).2 h3)
        refine ⟨fun w => w = twistSlabs n s' Ls (t' :: Rs) ++ [⟨Ls, .box (p, s', t'), Rs⟩] ∨
          w = ⟨Ls, .box (p, s', t'), Rs⟩ :: twistSlabs n s' (Ls ++ [t']) Rs, ?_, ?_⟩
        · filter_upwards [hE] with t ht hdom ws hws
          refine ⟨fun hlt' => Or.inl ?_, fun hgt' => Or.inr ?_⟩
          · have ht0 : t - t₀ ≠ 0 := fun h0 => by
              rw [sub_eq_zero.1 h0, hκ] at hlt'
              exact lt_irrefl _ hlt'
            rw [hws.unique (ht hdom ht0 _ (Or.inl ⟨hlt', rfl⟩))]
          · have ht0 : t - t₀ ≠ 0 := fun h0 => by
              rw [sub_eq_zero.1 h0, hκ] at hgt'
              exact lt_irrefl _ hgt'
            rw [hws.unique (ht hdom ht0 _ (Or.inr ⟨hgt', rfl⟩))]
        · exact fun w w' hw hw' l₁ l₂ hp hp' => RibbonCat.ofWord_eq_of_eq_or
            (fun l₁ l₂ h h' => RibbonCat.ofWord_twist_cross_fst n p s' t' Ls Rs h h') hw hw' hp hp'
      · -- the point is on the second branch of the crossing
        obtain ⟨rfl, k, hk, hper⟩ := T.exists_period_of_comp_eq ht₀ hτ₂ h02
        have hE := eventually_isMarkAt_shift (x₀ := 0) (x₁ := T.width) hk hper (n := n)
          (D := fun d => d ≠ 0)
          (E := fun P ws => (P.2.2 < z₀ ∧ ws = twistSlabs n t' (Ls ++ [s']) Rs) ∨
            (z₀ < P.2.2 ∧ ws = twistSlabs n t' Ls (s' :: Rs)))
          ((eventually_nhdsWithin_iff.1 (hev₂ n)).mono fun r hr hD ws hE => by
            rcases hE with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
            · exact (hr (sub_ne_zero.1 hD)).1 h3
            · exact (hr (sub_ne_zero.1 hD)).2 h3)
        refine ⟨fun w => w = twistSlabs n t' (Ls ++ [s']) Rs ++ [⟨Ls, .box (p, s', t'), Rs⟩] ∨
          w = ⟨Ls, .box (p, s', t'), Rs⟩ :: twistSlabs n t' Ls (s' :: Rs), ?_, ?_⟩
        · filter_upwards [hE] with t ht hdom ws hws
          refine ⟨fun hlt' => Or.inl ?_, fun hgt' => Or.inr ?_⟩
          · have ht0 : t - t₀ ≠ 0 := fun h0 => by
              rw [sub_eq_zero.1 h0, hκ] at hlt'
              exact lt_irrefl _ hlt'
            rw [hws.unique (ht hdom ht0 _ (Or.inl ⟨hlt', rfl⟩))]
          · have ht0 : t - t₀ ≠ 0 := fun h0 => by
              rw [sub_eq_zero.1 h0, hκ] at hgt'
              exact lt_irrefl _ hgt'
            rw [hws.unique (ht hdom ht0 _ (Or.inr ⟨hgt', rfl⟩))]
        · exact fun w w' hw hw' l₁ l₂ hp hp' => RibbonCat.ofWord_eq_of_eq_or
            (fun l₁ l₂ h h' => RibbonCat.ofWord_twist_cross_snd n p s' t' Ls Rs h h') hw hw' hp hp'
    | cup s' =>
      obtain ⟨κ₁, τ₁, hτ₁, hz₁, hv₁, hev⟩ := IsLayerAt.exists_eventually_isMarkAt_cup hlay hz
      have hb₁ := (T.comp_mem_of_mem_interior κ₁
        (T.mem_interior_familyDomain hτ₁ (by rw [hz₁]; exact hz))).1
      have hJ₁ := T.comp_mem_jets κ₁ hτ₁
      have hx₁ : (T.comp κ₁ τ₁).1 = x := by
        by_contra hne'
        exact (strand_aux hL hR hJ₁ hz₁ hb₁.1 hb₁.2 hne').1 hv₁
      have hn' : T.IsTurn (x, z₀) false s' := hn
      obtain ⟨κ', t', -, -, -, -, -, -, hall⟩ := hn'
      have h01 : T.comp κ t₀ = T.comp κ₁ τ₁ :=
        (hall _ hJ₀ hq).trans (hall _ hJ₁ (Prod.ext hx₁ hz₁)).symm
      obtain ⟨rfl, k, hk, hper⟩ := T.exists_period_of_comp_eq ht₀ hτ₁ h01
      have hE₁ := eventually_isMarkAt_shift (x₀ := 0) (x₁ := T.width) hk hper (n := n)
        (D := fun d => d < 0)
        (E := fun _ ws => ws = if s' then twistSlabs n s' Ls ((!s') :: Rs)
          else twistSlabs n (!s') (Ls ++ [s']) Rs)
        ((eventually_nhdsWithin_iff.1 (hev n).1).mono fun r hr hD ws hE => by
          rw [hE]
          exact hr (sub_neg.1 hD))
      have hE₂ := eventually_isMarkAt_shift (x₀ := 0) (x₁ := T.width) hk hper (n := n)
        (D := fun d => 0 < d)
        (E := fun _ ws => ws = if s' then twistSlabs n (!s') (Ls ++ [s']) Rs
          else twistSlabs n s' Ls ((!s') :: Rs))
        ((eventually_nhdsWithin_iff.1 (hev n).2).mono fun r hr hD ws hE => by
          rw [hE]
          exact hr (sub_pos.1 hD))
      refine ⟨fun w => ∃ X, (X = twistSlabs n s' Ls ((!s') :: Rs) ∨
        X = twistSlabs n (!s') (Ls ++ [s']) Rs) ∧
        (w = X ++ [⟨Ls, .cup s', Rs⟩] ∨ w = ⟨Ls, .cup s', Rs⟩ :: X), ?_, ?_⟩
      · filter_upwards [hE₁, hE₂] with t h1 h2 hdom ws hws
        have hX : (T.comp κ t).2.2 ≠ z₀ → ws = twistSlabs n s' Ls ((!s') :: Rs) ∨
            ws = twistSlabs n (!s') (Ls ++ [s']) Rs := fun hne' => by
          have ht0 : t ≠ t₀ := fun h0 => hne' (by rw [h0, hκ])
          rcases lt_or_gt_of_ne ht0 with hlt' | hgt'
          · rw [hws.unique (h1 hdom (sub_neg.2 hlt') _ rfl)]
            cases s' <;> simp
          · rw [hws.unique (h2 hdom (sub_pos.2 hgt') _ rfl)]
            cases s' <;> simp
        exact ⟨fun hlt' => ⟨ws, hX hlt'.ne, Or.inl rfl⟩, fun hgt' => ⟨ws, hX hgt'.ne', Or.inr rfl⟩⟩
      · intro w w' hw hw' l₁ l₂ hp hp'
        have key : ∀ w, (∃ X, (X = twistSlabs n s' Ls ((!s') :: Rs) ∨
            X = twistSlabs n (!s') (Ls ++ [s']) Rs) ∧
            (w = X ++ [⟨Ls, .cup s', Rs⟩] ∨ w = ⟨Ls, .cup s', Rs⟩ :: X)) → IsPath l₁ w l₂ →
            w = ⟨Ls, .cup s', Rs⟩ :: twistSlabs n s' Ls ((!s') :: Rs) ∨
              w = ⟨Ls, .cup s', Rs⟩ :: twistSlabs n (!s') (Ls ++ [s']) Rs := by
          rintro w ⟨X, hX, rfl | rfl⟩ hpw
          · rcases hX with rfl | rfl
            · have hnil := RibbonCat.twistSlabs_eq_nil_of_isPath_append hpw
                (by simp [Slab.src, Gen.dom]; omega)
              exact Or.inl (by rw [hnil]; rfl)
            · have hnil := RibbonCat.twistSlabs_eq_nil_of_isPath_append hpw
                (by simp [Slab.src, Gen.dom]; omega)
              exact Or.inr (by rw [hnil]; rfl)
          · rcases hX with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
        exact RibbonCat.ofWord_eq_of_eq_or
          (fun l₁ l₂ h h' => RibbonCat.ofWord_cup_twist n s' Ls Rs h h') (key w hw hp)
          (key w' hw' hp') hp hp'
    | cap s' =>
      obtain ⟨κ₁, τ₁, hτ₁, hz₁, hv₁, hev⟩ := IsLayerAt.exists_eventually_isMarkAt_cap hlay hz
      have hb₁ := (T.comp_mem_of_mem_interior κ₁
        (T.mem_interior_familyDomain hτ₁ (by rw [hz₁]; exact hz))).1
      have hJ₁ := T.comp_mem_jets κ₁ hτ₁
      have hx₁ : (T.comp κ₁ τ₁).1 = x := by
        by_contra hne'
        exact (strand_aux hL hR hJ₁ hz₁ hb₁.1 hb₁.2 hne').1 hv₁
      have hn' : T.IsTurn (x, z₀) true s' := hn
      obtain ⟨κ', t', -, -, -, -, -, -, hall⟩ := hn'
      have h01 : T.comp κ t₀ = T.comp κ₁ τ₁ :=
        (hall _ hJ₀ hq).trans (hall _ hJ₁ (Prod.ext hx₁ hz₁)).symm
      obtain ⟨rfl, k, hk, hper⟩ := T.exists_period_of_comp_eq ht₀ hτ₁ h01
      have hE₁ := eventually_isMarkAt_shift (x₀ := 0) (x₁ := T.width) hk hper (n := n)
        (D := fun d => d < 0)
        (E := fun _ ws => ws = if s' then twistSlabs n (!s') Ls (s' :: Rs)
          else twistSlabs n s' (Ls ++ [!s']) Rs)
        ((eventually_nhdsWithin_iff.1 (hev n).1).mono fun r hr hD ws hE => by
          rw [hE]
          exact hr (sub_neg.1 hD))
      have hE₂ := eventually_isMarkAt_shift (x₀ := 0) (x₁ := T.width) hk hper (n := n)
        (D := fun d => 0 < d)
        (E := fun _ ws => ws = if s' then twistSlabs n s' (Ls ++ [!s']) Rs
          else twistSlabs n (!s') Ls (s' :: Rs))
        ((eventually_nhdsWithin_iff.1 (hev n).2).mono fun r hr hD ws hE => by
          rw [hE]
          exact hr (sub_pos.1 hD))
      refine ⟨fun w => ∃ X, (X = twistSlabs n (!s') Ls (s' :: Rs) ∨
        X = twistSlabs n s' (Ls ++ [!s']) Rs) ∧
        (w = X ++ [⟨Ls, .cap s', Rs⟩] ∨ w = ⟨Ls, .cap s', Rs⟩ :: X), ?_, ?_⟩
      · filter_upwards [hE₁, hE₂] with t h1 h2 hdom ws hws
        have hX : (T.comp κ t).2.2 ≠ z₀ → ws = twistSlabs n (!s') Ls (s' :: Rs) ∨
            ws = twistSlabs n s' (Ls ++ [!s']) Rs := fun hne' => by
          have ht0 : t ≠ t₀ := fun h0 => hne' (by rw [h0, hκ])
          rcases lt_or_gt_of_ne ht0 with hlt' | hgt'
          · rw [hws.unique (h1 hdom (sub_neg.2 hlt') _ rfl)]
            cases s' <;> simp
          · rw [hws.unique (h2 hdom (sub_pos.2 hgt') _ rfl)]
            cases s' <;> simp
        exact ⟨fun hlt' => ⟨ws, hX hlt'.ne, Or.inl rfl⟩, fun hgt' => ⟨ws, hX hgt'.ne', Or.inr rfl⟩⟩
      · intro w w' hw hw' l₁ l₂ hp hp'
        have key : ∀ w, (∃ X, (X = twistSlabs n (!s') Ls (s' :: Rs) ∨
            X = twistSlabs n s' (Ls ++ [!s']) Rs) ∧
            (w = X ++ [⟨Ls, .cap s', Rs⟩] ∨ w = ⟨Ls, .cap s', Rs⟩ :: X)) → IsPath l₁ w l₂ →
            w = twistSlabs n (!s') Ls (s' :: Rs) ++ [⟨Ls, .cap s', Rs⟩] ∨
              w = twistSlabs n s' (Ls ++ [!s']) Rs ++ [⟨Ls, .cap s', Rs⟩] := by
          rintro w ⟨X, hX, rfl | rfl⟩ hpw
          · rcases hX with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rcases hX with rfl | rfl
            · have hnil := RibbonCat.twistSlabs_eq_nil_of_isPath_cons hpw
                (by simp [Slab.tgt, Gen.cod]; omega)
              exact Or.inl (by rw [hnil]; rfl)
            · have hnil := RibbonCat.twistSlabs_eq_nil_of_isPath_cons hpw
                (by simp [Slab.tgt, Gen.cod]; omega)
              exact Or.inr (by rw [hnil]; rfl)
        exact RibbonCat.ofWord_eq_of_eq_or
          (fun l₁ l₂ h h' => RibbonCat.ofWord_twist_cap n s' Ls Rs h h') (key w hw hp)
          (key w' hw' hp') hp hp'
  · -- the point is on the right of the node
    obtain ⟨m, r, σ, hs, hev⟩ :=
      exists_eventually_isMarkAt_right hc hx0 hn hL hR hz ht₀ hκ ⟨hgt, hbox.2⟩ n
    have hs' : Rs = m ++ σ :: r := hs
    subst hs'
    refine ⟨fun w => w = twistSlabs n σ (Ls ++ (g.dom ++ m)) r ++ [⟨Ls, g, m ++ σ :: r⟩] ∨
      w = ⟨Ls, g, m ++ σ :: r⟩ :: twistSlabs n σ (Ls ++ (g.cod ++ m)) r, ?_, ?_⟩
    · filter_upwards [hev] with t ht hdom ws hws
      exact ⟨fun hlt' => Or.inl (by rw [hws.unique ((ht hdom).1 hlt')]),
        fun hgt' => Or.inr (by rw [hws.unique ((ht hdom).2 hgt')])⟩
    · exact fun w w' hw hw' l₁ l₂ hp hp' => RibbonCat.ofWord_eq_of_eq_or
        (fun l₁ l₂ h h' => RibbonCat.ofWord_twist_right n σ Ls m r g h h') hw hw' hp hp'

/-! ### Moving a mark along its component -/

/-- MOVE. A mark in general position may be moved a little along its component: the word does
not change. (Without `hm` a second copy of the mark in `M` would stay behind.) -/
theorem IsWordIn.eventually_move {T : TangleB a c} {M : List (Mark a c)} {κ : Fin a ⊕ Fin c}
    {t₀ : ℝ} {n : ℤ} {w : List (Slab RibbonCat.sig)} (hm : (⟨κ, t₀, n⟩ : Mark a c) ∉ M)
    (h : T.IsWordIn 0 T.width 0 T.height (⟨κ, t₀, n⟩ :: M) w) :
    ∀ᶠ t in 𝓝 t₀, T.IsWordIn 0 T.width 0 T.height (⟨κ, t, n⟩ :: M) w := by
  have hcz := T.tendsto_comp_height κ t₀
  by_cases hz : (T.comp κ t₀).2.2 ∈ Icc 0 T.height
  · obtain ⟨w₁, w₂, ws, rfl, h1, h2, hmark, hb, hM⟩ := h.exists_of_cons hm hz
    have hb' : 0 < (T.comp κ t₀).2.2 ∧ (T.comp κ t₀).2.2 < T.height := hb
    have hmark' : T.IsMarkAt 0 T.width (T.comp κ t₀).2.2 ⟨κ, t₀, n⟩ ws := hmark
    have hint := T.mem_interior_familyDomain hmark'.2.1 hb'
    obtain ⟨L, R, s, xa, xb, -, -, -, -, -, -, -, -, hW⟩ := hmark.exists_windows
    obtain ⟨δ₁, hδ₁, hband₁⟩ := h1.exists_band (T.comp κ t₀).2.2
    obtain ⟨δ₂, hδ₂, hband₂⟩ := h2.exists_band (T.comp κ t₀).2.2
    have hreg : ∀ z, 0 ≤ z → z ≤ T.height → |z - (T.comp κ t₀).2.2| < min δ₁ δ₂ →
        (∃ l, T.IsLevelWord 0 T.width z l) ∧ ∀ m ∈ M, m.height T ≠ z := by
      intro z hz0 hz1 hlt
      rcases lt_trichotomy z (T.comp κ t₀).2.2 with h3 | rfl | h3
      · exact hband₁ z ⟨hz0, h3.le⟩ h3.ne (hlt.trans_le (min_le_left _ _))
      · exact ⟨⟨_, hW⟩, hM⟩
      · exact hband₂ z ⟨h3.le, hz1⟩ h3.ne' (hlt.trans_le (min_le_right _ _))
    have hnear : ∀ᶠ t in 𝓝 t₀, |(T.comp κ t).2.2 - (T.comp κ t₀).2.2| < min δ₁ δ₂ := by
      filter_upwards [hcz.eventually (Metric.ball_mem_nhds _ (lt_min hδ₁ hδ₂))] with t ht
      rwa [Real.dist_eq] at ht
    have hI : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).2.2 ∈ Ioo 0 T.height :=
      hcz.eventually_mem (Ioo_mem_nhds hb'.1 hb'.2)
    filter_upwards [hnear, hI, hmark'.eventually_param hb', isOpen_interior.mem_nhds hint]
      with t ht htI htm htint
    have hbetween : ∀ z ∈ uIcc (T.comp κ t₀).2.2 (T.comp κ t).2.2,
        (∃ l, T.IsLevelWord 0 T.width z l) ∧ ∀ m ∈ M, m.height T ≠ z := by
      intro z hz'
      rw [abs_lt] at ht
      rcases mem_uIcc.1 hz' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · refine hreg z (hb'.1.le.trans h3) (h4.trans htI.2.le) ?_
        rw [abs_lt]
        constructor <;> linarith
      · refine hreg z (htI.1.le.trans h3) (h4.trans hb'.2.le) ?_
        rw [abs_lt]
        constructor <;> linarith
    have h1' := h1.move_top hb'.1.le htI.1.le hbetween
    have h2' := h2.move_bot hb'.2.le htI.2.le hbetween
    exact IsWordIn.insert_mark (m := ⟨κ, t, n⟩) htI.1 htI.2 h1' h2' (htm (interior_subset htint))
  · have hev : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).2.2 ∉ Icc 0 T.height :=
      hcz.eventually (isClosed_Icc.isOpen_compl.mem_nhds hz)
    filter_upwards [hev] with t ht
    exact (isWordIn_cons_iff (m := ⟨κ, t, n⟩) ht).2
      ((isWordIn_cons_iff (m := ⟨κ, t₀, n⟩) hz).1 h)

/-- A word with a mark is cut at two regular levels without marks, one below and one above the
mark: the words below and above do not see the mark. -/
theorem IsWordIn.exists_band_split {T : TangleB a c} {x₀ x₁ a' b' a₁ b₁ : ℝ}
    {M : List (Mark a c)} {m : Mark a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsWordIn x₀ x₁ a' b' (m :: M) w) (ha : a' ≤ a₁) (hb : b₁ ≤ b')
    (hm : a₁ < m.height T ∧ m.height T < b₁)
    (hla : (∃ l, T.IsLevelWord x₀ x₁ a₁ l) ∧ ∀ m' ∈ M, m'.height T ≠ a₁)
    (hlb : (∃ l, T.IsLevelWord x₀ x₁ b₁ l) ∧ ∀ m' ∈ M, m'.height T ≠ b₁) :
    ∃ w₁ w₂ w₃, w = w₁ ++ (w₂ ++ w₃) ∧ T.IsWordIn x₀ x₁ a' a₁ M w₁ ∧
      T.IsWordIn x₀ x₁ a₁ b₁ (m :: M) w₂ ∧ T.IsWordIn x₀ x₁ b₁ b' M w₃ := by
  obtain ⟨la, hla'⟩ := hla.1
  obtain ⟨lb, hlb'⟩ := hlb.1
  have hMa : ∀ m' ∈ m :: M, m'.height T ≠ a₁ := by
    intro m' hm'
    rcases List.mem_cons.1 hm' with rfl | hm'
    · exact hm.1.ne'
    · exact hla.2 m' hm'
  have hMb : ∀ m' ∈ m :: M, m'.height T ≠ b₁ := by
    intro m' hm'
    rcases List.mem_cons.1 hm' with rfl | hm'
    · exact hm.2.ne
    · exact hlb.2 m' hm'
  have hab : a₁ ≤ b₁ := (hm.1.trans hm.2).le
  obtain ⟨w₁, w', rfl, h1, h'⟩ := h.exists_split ha (hab.trans hb) hla' hMa
  obtain ⟨w₂, w₃, rfl, h2, h3⟩ := h'.exists_split hab hb hlb' hMb
  exact ⟨w₁, w₂, w₃, rfl, (isWordIn_cons_iff fun hmem => not_lt.2 hmem.2 hm.1).1 h1, h2,
    (isWordIn_cons_iff fun hmem => not_lt.2 hmem.1 hm.2).1 h3⟩

/-- Around the level of an interior point of a component there is a band, between two regular
levels without marks, and a set of words, all with the same morphism of the ribbon category,
that contains the word of the band with a further mark of multiplicity `n` near the point. -/
private theorem exists_band_candidates {T : TangleB a c} {M : List (Mark a c)}
    {w₀ : List (Slab RibbonCat.sig)} (h₀ : T.IsWordIn 0 T.width 0 T.height M w₀)
    (κ : Fin a ⊕ Fin c) (n : ℤ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior (familyDomain (a := a) (c := c) κ)) :
    ∃ (a₁ b₁ : ℝ) (C : List (Slab RibbonCat.sig) → Prop), 0 ≤ a₁ ∧ b₁ ≤ T.height ∧
      a₁ < (T.comp κ t₀).2.2 ∧ (T.comp κ t₀).2.2 < b₁ ∧
      ((∃ l, T.IsLevelWord 0 T.width a₁ l) ∧ ∀ m ∈ M, m.height T ≠ a₁) ∧
      ((∃ l, T.IsLevelWord 0 T.width b₁ l) ∧ ∀ m ∈ M, m.height T ≠ b₁) ∧
      (∀ᶠ t in 𝓝 t₀, (⟨κ, t, n⟩ : Mark a c) ∉ M →
        ∀ w, T.IsWordIn 0 T.width a₁ b₁ (⟨κ, t, n⟩ :: M) w → C w) ∧
      ∀ w w', C w → C w' → ∀ (l l' : List Bool) (hp : IsPath l w l') (hp' : IsPath l w' l'),
        RibbonCat.ofWord w hp = RibbonCat.ofWord w' hp' := by
  obtain ⟨hbx, hbz⟩ := T.comp_mem_of_mem_interior κ ht₀
  have hdom₀ : t₀ ∈ familyDomain (a := a) (c := c) κ := interior_subset ht₀
  have hcz := T.tendsto_comp_height κ t₀
  have hbz' := hbz
  obtain ⟨z₀, hκ⟩ : ∃ z₀, (T.comp κ t₀).2.2 = z₀ := ⟨_, rfl⟩
  rw [hκ] at hbz hcz ⊢
  obtain ⟨δ₀, hδ₀, hband⟩ := h₀.exists_band z₀
  obtain ⟨δ, hδ, hδ₀', hδa, hδb⟩ : ∃ δ > 0, δ < δ₀ ∧ δ < z₀ ∧ δ < T.height - z₀ := by
    have h3 : 0 < min δ₀ (min z₀ (T.height - z₀)) :=
      lt_min hδ₀ (lt_min hbz.1 (sub_pos.2 hbz.2))
    exact ⟨_, half_pos h3, (half_lt_self h3).trans_le (min_le_left _ _),
      (half_lt_self h3).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      (half_lt_self h3).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hreg : ∀ z ∈ Icc (z₀ - δ) (z₀ + δ), z ≠ z₀ →
      (∃ l, T.IsLevelWord 0 T.width z l) ∧ ∀ m ∈ M, m.height T ≠ z := fun z hz hne =>
    hband z ⟨by linarith [hz.1], by linarith [hz.2]⟩ hne
      (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
  have hI : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).2.2 ∈ Ioo (z₀ - δ) (z₀ + δ) :=
    hcz.eventually_mem (Ioo_mem_nhds (by linarith) (by linarith))
  have hint : ∀ᶠ t in 𝓝 t₀, t ∈ familyDomain (a := a) (c := c) κ := by
    filter_upwards [isOpen_interior.mem_nhds ht₀] with t ht using interior_subset ht
  have key : ∃ C : List (Slab RibbonCat.sig) → Prop,
      (∀ᶠ t in 𝓝 t₀, (⟨κ, t, n⟩ : Mark a c) ∉ M →
        ∀ w, T.IsWordIn 0 T.width (z₀ - δ) (z₀ + δ) (⟨κ, t, n⟩ :: M) w → C w) ∧
      ∀ w w', C w → C w' → ∀ (l l' : List Bool) (hp : IsPath l w l') (hp' : IsPath l w' l'),
        RibbonCat.ofWord w hp = RibbonCat.ofWord w' hp' := by
    rcases h₀.isItemAt_or (z := z₀) ⟨hbz.1.le, hbz.2.le⟩ with ⟨ws₀, hitem⟩ | ⟨⟨l₀, hl₀⟩, hunm⟩
    · rcases hitem with ⟨hunm, s, hlay, rfl⟩ | ⟨m', hm', hmark, huniq⟩
      · -- the level of the point carries a node
        have hI₀ : T.IsWordIn 0 T.width (z₀ - δ) (z₀ + δ) M [s] :=
          isWordIn_of_isItemAt ⟨by linarith, by linarith⟩ (Or.inl ⟨hunm, s, hlay, rfl⟩) hreg
        obtain ⟨C, hC, halg⟩ := hlay.exists_candidates hbz hdom₀ hκ n
        refine ⟨C, ?_, halg⟩
        filter_upwards [hC, hI, hint] with t htC htI htdom hm w hw
        obtain ⟨ws, hws, -, hcase⟩ := hI₀.band_cases hreg hm ⟨htI.1.le, htI.2.le⟩ hw
        have hws' : T.IsMarkAt 0 T.width (T.comp κ t).2.2 ⟨κ, t, n⟩ ws := hws
        obtain ⟨L, R, σ, xa, xb, -, -, -, -, -, -, -, -, hW⟩ := hws.exists_windows
        have hne : (T.comp κ t).2.2 ≠ z₀ := fun h0 => by
          have hW' : T.IsLevelWord 0 T.width (T.comp κ t).2.2 (L ++ σ :: R) := hW
          rw [h0] at hW'
          exact hW'.not_isLayerAt s hlay
        rcases hcase with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
        · exact (htC htdom ws hws').1 (lt_of_le_of_ne hle hne)
        · exact (htC htdom ws hws').2 (lt_of_le_of_ne hle (Ne.symm hne))
      · -- the level of the point carries another mark
        have hI₀ : T.IsWordIn 0 T.width (z₀ - δ) (z₀ + δ) M ws₀ :=
          isWordIn_of_isItemAt ⟨by linarith, by linarith⟩ (Or.inr ⟨m', hm', hmark, huniq⟩) hreg
        have hmark' : T.IsMarkAt 0 T.width (m'.height T) m' ws₀ := by
          rw [hmark.2.2.1]
          exact hmark
        obtain ⟨L', R', s', xa, xb, -, -, -, -, rfl, -, -, -, hW'⟩ := hmark'.exists_windows
        have hW₀ : T.IsLevelWord 0 T.width (T.comp κ t₀).2.2 (L' ++ s' :: R') := by
          rw [hκ, ← hmark.2.2.1]
          exact hW'
        obtain ⟨L, R, σ, hl, hev⟩ := hW₀.exists_eventually_isMarkAt hdom₀ hbx hbz' n
        refine ⟨fun w => w = twistSlabs n σ L R ++ twistSlabs m'.mult s' L' R' ∨
          w = twistSlabs m'.mult s' L' R' ++ twistSlabs n σ L R, ?_, ?_⟩
        · filter_upwards [hev, hI, hint] with t htm htI htdom hm w hw
          obtain ⟨ws, hws, -, hcase⟩ := hI₀.band_cases hreg hm ⟨htI.1.le, htI.2.le⟩ hw
          have h3 := hws.unique (htm htdom)
          subst h3
          rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact fun w w' hw hw' l₁ l₂ hp hp' => RibbonCat.ofWord_eq_of_eq_or
            (fun l₁ l₂ h h' => RibbonCat.ofWord_twist_comm n m'.mult hl.symm h h') hw hw' hp hp'
    · -- the level of the point is regular and carries no mark
      have hI₀ : T.IsWordIn 0 T.width (z₀ - δ) (z₀ + δ) M [] := isWordIn_nil fun z hz => by
        by_cases hzz : z = z₀
        · rw [hzz]
          exact ⟨⟨l₀, hl₀⟩, hunm⟩
        · exact hreg z hz hzz
      have hW₀ : T.IsLevelWord 0 T.width (T.comp κ t₀).2.2 l₀ := by
        rw [hκ]
        exact hl₀
      obtain ⟨L, R, σ, -, hev⟩ := hW₀.exists_eventually_isMarkAt hdom₀ hbx hbz' n
      refine ⟨fun w => w = twistSlabs n σ L R, ?_, ?_⟩
      · filter_upwards [hev, hI, hint] with t htm htI htdom hm w hw
        obtain ⟨ws, hws, -, hcase⟩ := hI₀.band_cases hreg hm ⟨htI.1.le, htI.2.le⟩ hw
        have h3 := hws.unique (htm htdom)
        subst h3
        rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact List.append_nil _
        · exact List.nil_append _
      · rintro w w' rfl rfl l₁ l₂ hp hp'
        rfl
  obtain ⟨C, hC, halg⟩ := key
  exact ⟨z₀ - δ, z₀ + δ, C, by linarith, by linarith, by linarith, by linarith,
    hreg _ ⟨le_rfl, by linarith⟩ (by linarith), hreg _ ⟨by linarith, le_rfl⟩ (by linarith),
    hC, halg⟩

/-- **Moving a mark along its component does not change the morphism**, locally. Every
interior parameter of a component has a neighbourhood in which all positions of a mark of
multiplicity `n` that can be read, with the marks `M`, give the same morphism of the ribbon
category. (The two `∉ M` are needed: at a parameter where `M` holds a copy of the moving mark
the pair is read once.) -/
theorem IsWordIn.exists_nhds_ofWord_eq {T : TangleB a c} (M : List (Mark a c))
    (κ : Fin a ⊕ Fin c) (n : ℤ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior (familyDomain (a := a) (c := c) κ)) :
    ∃ U ∈ 𝓝 t₀, ∀ t ∈ U, ∀ t' ∈ U, (⟨κ, t, n⟩ : Mark a c) ∉ M → (⟨κ, t', n⟩ : Mark a c) ∉ M →
      ∀ (w w' : List (Slab RibbonCat.sig)),
        T.IsWordIn 0 T.width 0 T.height (⟨κ, t, n⟩ :: M) w →
        T.IsWordIn 0 T.width 0 T.height (⟨κ, t', n⟩ :: M) w' →
        ∀ (hp : IsPath T.botWord w T.topWord) (hp' : IsPath T.botWord w' T.topWord),
          RibbonCat.ofWord w hp = RibbonCat.ofWord w' hp' := by
  by_cases hex : ∃ w₀, T.IsWordIn 0 T.width 0 T.height M w₀
  · obtain ⟨w₀, h₀⟩ := hex
    obtain ⟨a₁, b₁, C, ha₁, hb₁, haz, hzb, hla, hlb, hC, halg⟩ :=
      exists_band_candidates h₀ κ n ht₀
    have hI : ∀ᶠ t in 𝓝 t₀, (T.comp κ t).2.2 ∈ Ioo a₁ b₁ :=
      (T.tendsto_comp_height κ t₀).eventually_mem (Ioo_mem_nhds haz hzb)
    refine ⟨{t | (T.comp κ t).2.2 ∈ Ioo a₁ b₁ ∧ ((⟨κ, t, n⟩ : Mark a c) ∉ M →
      ∀ w, T.IsWordIn 0 T.width a₁ b₁ (⟨κ, t, n⟩ :: M) w → C w)},
      by filter_upwards [hI, hC] with t h1 h2 using ⟨h1, h2⟩, ?_⟩
    rintro t ⟨htI, htC⟩ t' ⟨htI', htC'⟩ hm hm' w w' hw hw' hp hp'
    obtain ⟨w₁, w₂, w₃, rfl, h1, h2, h3⟩ := hw.exists_band_split ha₁ hb₁ htI hla hlb
    obtain ⟨w₁', w₂', w₃', rfl, h1', h2', h3'⟩ := hw'.exists_band_split ha₁ hb₁ htI' hla hlb
    obtain rfl := h1.unique h1'
    obtain rfl := h3.unique h3'
    exact RibbonCat.ofWord_eq_of_middle hp hp' (halg w₂ w₂' (htC hm w₂ h2) (htC' hm' w₂' h2'))
  · exact ⟨univ, univ_mem, fun t _ t' _ hm _ w _ hw => absurd (hw.of_cons hm) hex⟩

end TangleB
