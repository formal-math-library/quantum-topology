import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.AnnularLink

/-!
# The braid word of the annular curves of a grid diagram

The crossings of a link along the annular curves are the rows that a column crosses. Taken in the
order of their angles they give the letters of the jumps of the columns, so the link is the
closure of the braid word of the grid diagram.
-/

noncomputable section

open Real Set

namespace Canon

/-- Counting from below turns the members of a set between two bounds, in their order, into
consecutive numbers. -/
theorem sort_map_countBelow {n : ℕ} (S : Finset (Fin n)) {lo hi : Fin n} (hlo : lo ∉ S)
    (h : lo ≤ hi) :
    (S.filter (fun r => lo < r ∧ r < hi)).sort.map (fun r => (S.filter (· < r)).card) =
      List.range' (S.filter (· < lo)).card
        ((S.filter (· < hi)).card - (S.filter (· < lo)).card) := by
  set f : Fin n → ℕ := fun r => (S.filter (· < r)).card with hf
  set M := S.filter (fun r => lo < r ∧ r < hi) with hM
  have hmono : ∀ r ∈ S, ∀ r', r < r' → f r < f r' := fun r hr r' hrr' =>
    Finset.card_lt_card ⟨fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hrr'⟩,
      fun hle => by simpa using hle (show r ∈ S.filter (· < r') by simp [hr, hrr'])⟩
  have hle : ∀ r r', r ≤ r' → f r ≤ f r' := fun r r' hrr' => Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans_le hrr'⟩
  have hcard : M.card + f lo = f hi := by
    simp only [hf]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [hM, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, -, hx'⟩ | ⟨hx, hx'⟩)
        · exact ⟨hx, hx'⟩
        · exact ⟨hx, hx'.trans_le h⟩
      · rintro ⟨hx, hx'⟩
        rcases lt_trichotomy x lo with hl | rfl | hl
        · exact Or.inr ⟨hx, hl⟩
        · exact absurd hx hlo
        · exact Or.inl ⟨hx, hl, hx'⟩
    · refine Finset.disjoint_left.2 fun x hx hx' => ?_
      simp only [hM, Finset.mem_filter] at hx hx'
      exact lt_asymm hx.2.1 hx'.2
  have himg : M.image f = Finset.Ico (f lo) (f lo + (f hi - f lo)) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hk
      simp only [hM, Finset.mem_filter] at hr
      have := hle lo r hr.2.1.le
      have := hmono r hr.1 hi hr.2.2
      simp only [Finset.mem_Ico]
      omega
    · rw [Nat.card_Ico, Finset.card_image_of_injOn fun a ha b hb he => ?_]
      · omega
      rcases lt_trichotomy a b with hab | hab | hab
      · exact absurd he (hmono a (Finset.mem_filter.1 ha).1 b hab).ne
      · exact hab
      · exact absurd he (hmono b (Finset.mem_filter.1 hb).1 a hab).ne'
  have hp₁ : (M.sort.map f).Pairwise (· < ·) := by
    refine List.pairwise_map.2
      ((Finset.sortedLT_sort M).pairwise.imp_of_mem fun {a b} ha _ hab => ?_)
    exact hmono a (Finset.mem_filter.1 ((Finset.mem_sort _).1 ha)).1 b hab
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h' h.not_gt) hp₁
    List.pairwise_lt_range' ((List.perm_ext_iff_of_nodup (hp₁.imp fun h => h.ne)
      List.nodup_range').2 fun k => ?_)
  simpa [List.mem_range'_1] using Finset.ext_iff.1 himg k

namespace BraidWord

/-- The letters in range as pairs of a position and a sign. -/
theorem filterMap_letterAt_map {b : ℕ} (p : Bool) (l : List ℕ) (h : ∀ k ∈ l, k + 1 < b) :
    (l.filterMap fun k => letterAt b k p).map (Prod.map Fin.val id) = l.map fun k => (k, p) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have hk : k < b - 1 := by have := h k (List.mem_cons_self ..); omega
    rw [List.filterMap_cons, letterAt_of_lt hk p]
    simp [ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')]

end BraidWord

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) {κ : ℝ}

/-- The rows that pass a column, strictly inside their arcs. -/
def passingRows (t : Fin n) : Finset (Fin n) := (G.activeRows t).erase (G.X t)

/-- The rows crossed by the vertical segment of a column. -/
def crossedRows (t : Fin n) : Finset (Fin n) :=
  (G.passingRows t).filter fun r => min (G.X t) (G.O t) < r ∧ r < max (G.X t) (G.O t)

/-- The crossed rows in the order in which the segment runs through them. -/
def crossedList (t : Fin n) : List (Fin n) :=
  if G.X t ≤ G.O t then (G.crossedRows t).sort else (G.crossedRows t).sort.reverse

/-- The position and sign of the crossing of a column with a row. -/
def cellLetter (p : Fin n × Fin n) : ℕ × Bool :=
  (((G.passingRows p.1).filter (· < p.2)).card, decide (G.O p.1 < G.X p.1))

/-- The order of the crossings along the closed braid. -/
def cellBefore (p q : Fin n × Fin n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ if G.X p.1 ≤ G.O p.1 then p.2 < q.2 else q.2 < p.2)

theorem cellBefore_asymm {p q : Fin n × Fin n} (h : G.cellBefore p q) : ¬ G.cellBefore q p := by
  rintro (h' | ⟨e', h'⟩) <;> rcases h with h | ⟨e, h⟩
  · exact lt_asymm h h'
  · exact h'.ne e.symm
  · exact h.ne e'.symm
  · rw [← e] at h'
    split_ifs at h h' <;> exact lt_asymm h h'

theorem mem_passingRows {t r : Fin n} :
    r ∈ G.passingRows t ↔ InOpenArc (G.O.symm r) (G.X.symm r) t := by
  simp only [passingRows, Finset.mem_erase, mem_activeRows, IsActive]
  constructor
  · rintro ⟨hne, h | rfl⟩
    · exact h
    · simp at hne
  · refine fun h => ⟨?_, Or.inl h⟩
    rintro rfl
    simp [InOpenArc] at h

theorem X_notMem_passingRows (t : Fin n) : G.X t ∉ G.passingRows t :=
  Finset.notMem_erase _ _

theorem O_notMem_passingRows (t : Fin n) : G.O t ∉ G.passingRows t := fun h =>
  G.O_notMem_activeRows t (Finset.mem_of_mem_erase h)

theorem jumpSource_eq (t : Fin n) :
    G.jumpSource t = ((G.passingRows t).filter (· < G.X t)).card := by
  rw [jumpSource]
  congr 1
  ext r
  simp only [Finset.mem_filter, passingRows, Finset.mem_erase]
  exact ⟨fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

theorem jumpTarget_eq (t : Fin n) :
    G.jumpTarget t = ((G.passingRows t).filter (· < G.O t)).card := by
  rw [jumpTarget]
  congr 1
  ext r
  simp only [Finset.mem_filter, passingRows, Finset.mem_erase]
  tauto

theorem mem_crossedList {t r : Fin n} : r ∈ G.crossedList t ↔ r ∈ G.crossedRows t := by
  unfold crossedList
  split_ifs <;> simp

/-- The letters of a jump are those of the rows crossed. -/
theorem map_jumpWord {b : ℕ} (t : Fin n)
    (hb : ∀ r ∈ G.crossedRows t, (G.cellLetter (t, r)).1 + 1 < b) :
    (BraidWord.jumpWord b (G.jumpSource t) (G.jumpTarget t)).map (Prod.map Fin.val id) =
      (G.crossedList t).map fun r => G.cellLetter (t, r) := by
  have hfst : ∀ l : List (Fin n), (l.map fun r => G.cellLetter (t, r)) =
      (l.map fun r => ((G.passingRows t).filter (· < r)).card).map
        fun k => (k, decide (G.O t < G.X t)) := fun l => by
    rw [List.map_map]; rfl
  have hle : ∀ {r r' : Fin n}, r ≤ r' → ((G.passingRows t).filter (· < r)).card ≤
      ((G.passingRows t).filter (· < r')).card := fun h => Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans_le h⟩
  rw [hfst]
  rcases lt_or_gt_of_ne (G.O_ne_X t) with h | h
  · -- downwards
    have hs := sort_map_countBelow (G.passingRows t) (G.O_notMem_passingRows t) h.le
    have hM : G.crossedRows t = (G.passingRows t).filter fun r => G.O t < r ∧ r < G.X t := by
      simp only [crossedRows, min_eq_right h.le, max_eq_left h.le]
    rw [← hM, ← G.jumpTarget_eq, ← G.jumpSource_eq] at hs
    rw [crossedList, if_neg h.not_ge, List.map_reverse, hs, decide_eq_true h]
    rcases (show G.jumpTarget t ≤ G.jumpSource t by
      rw [jumpTarget_eq, jumpSource_eq]; exact hle h.le).eq_or_lt with e | e
    · simp [BraidWord.jumpWord, e]
    rw [BraidWord.jumpWord, if_neg e.not_ge, BraidWord.filterMap_letterAt_map]
    intro k hk
    rw [List.mem_reverse, ← hs, List.mem_map] at hk
    obtain ⟨r, hr, rfl⟩ := hk
    exact hb r ((Finset.mem_sort _).1 hr)
  · -- upwards
    have hs := sort_map_countBelow (G.passingRows t) (G.X_notMem_passingRows t) h.le
    have hM : G.crossedRows t = (G.passingRows t).filter fun r => G.X t < r ∧ r < G.O t := by
      simp only [crossedRows, min_eq_left h.le, max_eq_right h.le]
    rw [← hM, ← G.jumpTarget_eq, ← G.jumpSource_eq] at hs
    rw [crossedList, if_pos h.le, hs, decide_eq_false h.not_gt, BraidWord.jumpWord,
      if_pos (by rw [jumpTarget_eq, jumpSource_eq]; exact hle h.le),
      BraidWord.filterMap_letterAt_map]
    intro k hk
    rw [← hs, List.mem_map] at hk
    obtain ⟨r, hr, rfl⟩ := hk
    exact hb r ((Finset.mem_sort _).1 hr)

/-- All crossings, column by column. -/
def cellList : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun t => (G.crossedList t).map (Prod.mk t)

theorem mem_cellList {p : Fin n × Fin n} : p ∈ G.cellList ↔ p.2 ∈ G.crossedRows p.1 := by
  obtain ⟨t, r⟩ := p
  simp [cellList, mem_crossedList]

theorem pairwise_cellList : G.cellList.Pairwise G.cellBefore := by
  rw [cellList, List.flatMap_def, List.pairwise_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hl
    refine List.pairwise_map.2 ?_
    have hp := (Finset.sortedLT_sort (G.crossedRows t)).pairwise
    unfold crossedList
    split_ifs with h
    · exact hp.imp fun hab => Or.inr ⟨rfl, by rw [if_pos h]; exact hab⟩
    · exact (List.pairwise_reverse.2 hp).imp fun hab => Or.inr ⟨rfl, by rw [if_neg h]; exact hab⟩
  · refine List.pairwise_map.2 ((List.pairwise_lt_finRange n).imp fun {t t'} htt' x hx y hy => ?_)
    simp only [List.mem_map] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, rfl⟩ := hy
    exact Or.inl htt'

theorem map_closureWord (hb : ∀ t, ∀ r ∈ G.crossedRows t,
      (G.cellLetter (t, r)).1 + 1 < G.numStrands) :
    G.closureWord.map (Prod.map Fin.val id) = G.cellList.map G.cellLetter := by
  simp only [closureWord, BraidWord.ofJumps, jumps, List.ofFn_eq_map, cellList, List.map_flatMap,
    List.flatMap_map, List.map_map]
  exact congrArg (fun f => (List.finRange n).flatMap f) (funext fun t => G.map_jumpWord t (hb t))

variable {B : Link} {e : G.Component ≃ Fin B.numComponents}
  (hB : ∀ c t, B.curve (e c) t = G.annularCurve κ c t) (hk : IsSmallTilt κ)
include hB hk

variable {D : LinkDiagram} {strand : Fin D.numCrossings × Bool → Fin B.numComponents × ℝ}
  (hs : D.IsProjectionVia B strand)
include hs

omit hs in
theorem shadow_eq_of_cell {p q : Fin B.numComponents × ℝ}
    (hY : G.annularY (G.annularColumn e p) (G.annularTime e p) =
      G.annularY (G.annularColumn e q) (G.annularTime e q))
    (hX : ∃ k : ℤ, G.annularX κ (G.annularColumn e p) (G.annularTime e p) =
      G.annularX κ (G.annularColumn e q) (G.annularTime e q) + k * n) :
    B.shadow p.1 p.2 = B.shadow q.1 q.2 := by
  obtain ⟨hr, k, hk'⟩ := G.annular_radius_turns hB hk p
  obtain ⟨hr', l, hl⟩ := G.annular_radius_turns hB hk q
  obtain ⟨m, hm⟩ := hX
  refine ((G.annular_isBraided hB hk).shadow_eq_iff _ _ _ _).2 ⟨by rw [hr, hr', hY], k - l + m, ?_⟩
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast G.pos.ne'
  rw [hk', hl, hm]
  push_cast
  field_simp
  ring

/-- At each crossing the upper strand is vertical and the lower one horizontal. -/
theorem crossing_upper (c : Fin D.numCrossings) :
    G.IsAnnularCrossing (G.annularColumn e (strand (c, true)))
      (G.annularColumn e (strand (c, false))) (G.annularTime e (strand (c, true))) ∧
      1 / 2 ≤ G.annularTime e (strand (c, false)) := by
  obtain ⟨hsh, hlt, -⟩ := hs.2.2.1 c
  rcases G.annular_meet_cases hB hk hsh with h | h | ⟨h, h'⟩
  · exact absurd h (hs.isVisitPlacement.not_sameParam_other (c, true))
  · exact h
  · have h₂ : ∀ q : Fin B.numComponents × ℝ,
        B.curve q.1 q.2 2 = sin (2 * π * G.annularTime e q) := fun q => by
      simp [G.curve_eq_annularPoint hB q, annularPoint]
    rw [h₂, h₂] at hlt
    linarith [h.sin_pos, sin_nonpos_of_half_le h' (G.annularTime_mem e _).2]

omit hB hk hs in
/-- The cell of a crossing: the column of the upper strand and the row of the lower one. -/
def crossingCell (strand : Fin D.numCrossings × Bool → Fin B.numComponents × ℝ)
    (e : G.Component ≃ Fin B.numComponents) (c : Fin D.numCrossings) : Fin n × Fin n :=
  (G.annularColumn e (strand (c, true)), G.O (G.annularColumn e (strand (c, false))))

omit hB hk hs in
theorem annularY_strictMono_iff {t r r' : Fin n} {u u' : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 2))
    (hu' : u' ∈ Ioo (0 : ℝ) (1 / 2)) (hr : G.annularY t u = r) (hr' : G.annularY t u' = r')
    (h : u < u') : if G.X t ≤ G.O t then r < r' else r' < r := by
  have hs' := smoothTransition_strictMonoOn (show 2 * u ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith [hu.1], by linarith [hu.2]⟩) (show 2 * u' ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith [hu'.1], by linarith [hu'.2]⟩) (by linarith)
  have he : (r' : ℝ) - r =
      ((G.O t : ℝ) - G.X t) * (smoothTransition (2 * u') - smoothTransition (2 * u)) := by
    rw [← hr, ← hr', annularY, annularY]; ring
  split_ifs with hX
  · have : (G.X t : ℝ) + 1 ≤ G.O t := by
      exact_mod_cast (show G.X t < G.O t from lt_of_le_of_ne hX (G.O_ne_X t).symm)
    exact Fin.lt_def.2 (by exact_mod_cast (show (r : ℝ) < r' by nlinarith))
  · have : (G.O t : ℝ) + 1 ≤ G.X t := by exact_mod_cast (not_le.1 hX)
    exact Fin.lt_def.2 (by exact_mod_cast (show (r' : ℝ) < r by nlinarith))

theorem crossingCell_mem (c : Fin D.numCrossings) :
    (G.crossingCell strand e c).2 ∈ G.crossedRows (G.crossingCell strand e c).1 := by
  obtain ⟨⟨hu, hY, harc⟩, -⟩ := G.crossing_upper hB hk hs c
  set t := G.annularColumn e (strand (c, true))
  set a := G.annularColumn e (strand (c, false))
  refine Finset.mem_filter.2 ⟨G.mem_passingRows.2 ?_, ?_⟩
  · show InOpenArc (G.O.symm (G.O a)) (G.X.symm (G.O a)) t
    rw [G.O.symm_apply_apply]
    exact harc
  have h₀ := smoothTransition.pos_of_pos (show (0 : ℝ) < 2 * G.annularTime e (strand (c, true)) by
    linarith [hu.1])
  have h₁ := smoothTransition.lt_one_of_lt_one
    (show 2 * G.annularTime e (strand (c, true)) < 1 by linarith [hu.2])
  rw [annularY] at hY
  show min (G.X t) (G.O t) < G.O a ∧ G.O a < max (G.X t) (G.O t)
  rcases lt_or_gt_of_ne (G.O_ne_X t) with h | h
  · have : (G.O t : ℝ) + 1 ≤ G.X t := by exact_mod_cast h
    rw [min_eq_right h.le, max_eq_left h.le, Fin.lt_def, Fin.lt_def, ← Nat.cast_lt (α := ℝ),
      ← Nat.cast_lt (α := ℝ), ← hY]
    constructor <;> nlinarith
  · have : (G.X t : ℝ) + 1 ≤ G.O t := by exact_mod_cast h
    rw [min_eq_left h.le, max_eq_right h.le, Fin.lt_def, Fin.lt_def, ← Nat.cast_lt (α := ℝ),
      ← Nat.cast_lt (α := ℝ), ← hY]
    constructor <;> nlinarith

theorem exists_crossing_of_mem {t r : Fin n} (hr : r ∈ G.crossedRows t) :
    ∃ c, G.crossingCell strand e c = (t, r) := by
  obtain ⟨harc, hlo, hhi⟩ : InOpenArc (G.O.symm r) (G.X.symm r) t ∧ _ := by
    simpa [crossedRows, mem_passingRows] using hr
  obtain ⟨a, rfl⟩ : ∃ a, G.O a = r := ⟨G.O.symm r, G.O.apply_symm_apply r⟩
  rw [G.O.symm_apply_apply] at harc
  have h₀ : G.annularY t 0 = G.X t := G.annularY_of_nonpos t le_rfl
  have h₁ : G.annularY t (1 / 2) = G.O t := G.annularY_of_half_le t le_rfl
  obtain ⟨u, hu, hY⟩ : ∃ u ∈ Set.uIcc (0 : ℝ) (1 / 2), G.annularY t u = G.O a := by
    refine intermediate_value_uIcc (G.annularY_contDiff t).continuous.continuousOn ?_
    rw [h₀, h₁]
    rw [Set.mem_uIcc, Nat.cast_le, Nat.cast_le, Nat.cast_le, Nat.cast_le]
    simp only [Fin.lt_def] at hlo hhi
    omega
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
  have hu₀ : 0 < u := hu.1.lt_of_ne fun h => by
    rw [← h, h₀, natCast_fin_inj] at hY
    rw [hY] at hlo hhi
    simp at hlo hhi
    omega
  have hu₁ : u < 1 / 2 := hu.2.lt_of_ne fun h => by
    rw [h, h₁, natCast_fin_inj] at hY
    rw [hY] at hlo hhi
    simp at hlo hhi
    omega
  obtain ⟨w, hw, k, hX⟩ :=
    (G.exists_horizontal_at_vertical_iff hk a t (v := u) ⟨hu₀.le, hu₁⟩).2 harc
  obtain ⟨p, hpc, hpu⟩ := G.exists_annularParam e t (u := u) ⟨hu₀.le, by linarith⟩
  obtain ⟨q, hqc, hqu⟩ := G.exists_annularParam e a (u := w) ⟨by linarith [hw.1], hw.2⟩
  have hsh : B.shadow p.1 p.2 = B.shadow q.1 q.2 := by
    refine G.shadow_eq_of_cell hB hk ?_ ⟨-k, ?_⟩
    · rw [hpc, hpu, hqc, hqu, hY, G.annularY_of_half_le a hw.1]
    · rw [hpc, hpu, hqc, hqu, hX, G.annularX_of_le_half t hu₁.le]
      push_cast
      ring
  have hne : ¬ SameParam p q := fun h => by
    obtain ⟨-, h'⟩ := (G.annular_sameParam_iff hB hk).1 h
    linarith [hw.1, hpu ▸ hqu ▸ h']
  obtain ⟨⟨c, b⟩, hx⟩ := hs.isVisitPlacement.exists_visit (B.isDoublePoint_of_eq hsh.symm
    fun h => hne (SameParam.symm h))
  have hpc' : SameParam (strand (c, b)) p := by
    rw [hx]; exact B.sameParam_fract' p
  obtain ⟨hcol, htime⟩ := (G.annular_sameParam_iff hB hk).1 hpc'
  obtain ⟨hupper, hlower⟩ := G.crossing_upper hB hk hs c
  cases b
  · rw [htime, hpu] at hlower
    linarith
  refine ⟨c, Prod.ext (hcol.trans hpc) (congrArg G.O (Eq.trans ?_ hqc))⟩
  have hsh' : B.shadow (strand (c, false)).1 (strand (c, false)).2 = B.shadow q.1 q.2 :=
    ((hs.2.2.1 c).1.symm.trans (B.shadow_eq_of_sameParam hpc'.symm)).trans hsh
  rcases G.annular_meet_cases hB hk hsh' with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact ((G.annular_sameParam_iff hB hk).1 h).1
  · linarith [h.1.2]
  · linarith [h.1.2, hw.1]

theorem crossingAngle_eq (c : Fin D.numCrossings) :
    B.crossingAngle strand c = ((G.annularColumn e (strand (c, true)) : ℝ) +
      κ * annularTilt (G.annularTime e (strand (c, true))) + 1 / 2) / n := by
  obtain ⟨⟨hu, -, -⟩, -⟩ := G.crossing_upper hB hk hs c
  obtain ⟨-, k, hk'⟩ := G.annular_radius_turns hB hk (strand (c, true))
  rw [G.annularX_of_le_half _ hu.2.le] at hk'
  have b := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc (G.annularTime e (strand (c, true))))
  have hi : (G.annularColumn e (strand (c, true)) : ℝ) + 1 ≤ n := by
    exact_mod_cast (G.annularColumn e (strand (c, true))).isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast G.pos
  rw [Link.crossingAngle, hk', Int.fract_add_intCast, Int.fract_eq_self]
  refine ⟨div_nonneg ?_ hn.le, (div_lt_one hn).2 ?_⟩ <;>
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.annularColumn e (strand (c, true)) : ℕ))]

/-- Crossings of one or different columns come in the order of their angles. -/
theorem cellBefore_of_angle_le {c d : Fin D.numCrossings} (hne : c ≠ d)
    (h : B.crossingAngle strand c ≤ B.crossingAngle strand d) :
    G.cellBefore (G.crossingCell strand e c) (G.crossingCell strand e d) := by
  obtain ⟨⟨hu, hY, -⟩, -⟩ := G.crossing_upper hB hk hs c
  obtain ⟨⟨hu', hY', -⟩, -⟩ := G.crossing_upper hB hk hs d
  rw [G.crossingAngle_eq hB hk hs, G.crossingAngle_eq hB hk hs,
    div_le_div_iff_of_pos_right (by exact_mod_cast G.pos)] at h
  have b := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc (G.annularTime e (strand (c, true))))
  have b' := abs_lt.1 (abs_mul_annularTilt_lt hk.mem_Icc (G.annularTime e (strand (d, true))))
  rcases lt_trichotomy (G.annularColumn e (strand (c, true)))
    (G.annularColumn e (strand (d, true))) with hlt | heq | hgt
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [← heq] at hY' h
    show if G.X (G.annularColumn e (strand (c, true))) ≤ G.O _ then _ else _
    rcases lt_trichotomy (G.annularTime e (strand (c, true)))
      (G.annularTime e (strand (d, true))) with ht | ht | ht
    · exact G.annularY_strictMono_iff hu hu' hY hY' ht
    · exact absurd (congrArg Prod.fst (hs.isVisitPlacement.eq_of_sameParam
        (x := (c, true)) (y := (d, true)) ((G.annular_sameParam_iff hB hk).2 ⟨heq, ht⟩))) hne
    · have := G.annularX_strictMonoOn hk (G.annularColumn e (strand (c, true)))
        ⟨hu'.1.le, by linarith [hu'.2]⟩ ⟨hu.1.le, by linarith [hu.2]⟩ ht
      rw [G.annularX_of_le_half _ hu.2.le, G.annularX_of_le_half _ hu'.2.le] at this
      linarith
  · have : (G.annularColumn e (strand (d, true)) : ℝ) + 1 ≤
        G.annularColumn e (strand (c, true)) := by exact_mod_cast hgt
    linarith

theorem level_eq_cellLetter (c : Fin D.numCrossings) :
    ((G.annular_isBraided hB hk).level strand c, D.isPositive c) =
      G.cellLetter (G.crossingCell strand e c) := by
  obtain ⟨⟨hu, hY, harc⟩, hw⟩ := G.crossing_upper hB hk hs c
  have hc : G.IsAnnularCrossing _ _ _ := ⟨hu, hY, harc⟩
  refine Prod.ext ?_ (Bool.eq_iff_iff.2 ?_)
  · show (G.annular_isBraided hB hk).numOuter _ _ = _
    rw [Link.crossingRadius, (G.annular_radius_turns hB hk _).1, G.crossingAngle_eq hB hk hs]
    set t := G.annularColumn e (strand (c, true))
    set u := G.annularTime e (strand (c, true))
    rw [G.numOuter_eq_card hB hk (R := (G.passingRows t).filter (· < G.O
      (G.annularColumn e (strand (c, false)))))]
    · rfl
    · intro i v hv hray hlt
      rcases lt_or_ge v (1 / 2) with hv' | hv'
      · obtain ⟨k, hk'⟩ := hray
        rw [← G.annularX_of_le_half t hu.2.le] at hk'
        obtain ⟨rfl, rfl⟩ := G.vertical_eq_of_congr hk ⟨hv.1, hv'.le⟩ ⟨hu.1.le, hu.2.le⟩ hk'
        linarith
      · refine ⟨hv', Finset.mem_filter.2 ⟨G.mem_passingRows.2 ?_, ?_⟩⟩
        · rw [G.O.symm_apply_apply]
          exact (G.exists_horizontal_at_vertical_iff hk i t ⟨hu.1.le, hu.2⟩).1
            ⟨v, ⟨hv', hv.2⟩, hray⟩
        · rw [G.annularY_of_half_le i hv', hY] at hlt
          exact Fin.lt_def.2 (by exact_mod_cast hlt)
    · intro a ha
      obtain ⟨ha, hlt⟩ := Finset.mem_filter.1 ha
      refine ⟨?_, (G.exists_horizontal_at_vertical_iff hk a t ⟨hu.1.le, hu.2⟩).2 ?_⟩
      · rw [hY]
        exact_mod_cast hlt
      · simpa [mem_passingRows, componentPerm] using ha
  · rw [(hs.2.2.1 c).2.2, (G.planeCross_annular_crossing hB hk (hs.2.2.1 c).1 hc hw).2]
    exact (decide_eq_true_iff).symm

/-- The letters of the braid word read off the link are those of the crossed rows. -/
theorem map_braidWord :
    ((G.annular_isBraided hB hk).braidWord hs.isVisitPlacement).map (Prod.map Fin.val id) =
      G.cellList.map G.cellLetter := by
  set l := List.ofFn fun j => G.crossingCell strand e (Tuple.sort (B.crossingAngle strand) j)
    with hl
  have hw : ((G.annular_isBraided hB hk).braidWord hs.isVisitPlacement).map (Prod.map Fin.val id) =
      l.map G.cellLetter := by
    simp only [hl, Link.IsBraided.braidWord, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j =>
      G.level_eq_cellLetter hB hk hs (Tuple.sort (B.crossingAngle strand) j))
  have hp : l.Pairwise G.cellBefore := List.pairwise_ofFn.2 fun i j hij =>
    G.cellBefore_of_angle_le hB hk hs
      ((Tuple.sort (B.crossingAngle strand)).injective.ne hij.ne)
      (Tuple.monotone_sort (B.crossingAngle strand) hij.le)
  have hnd : ∀ {l' : List (Fin n × Fin n)}, l'.Pairwise G.cellBefore → l'.Nodup := fun h =>
    h.imp fun {a b} hab (e : a = b) => G.cellBefore_asymm hab (by subst e; exact hab)
  rw [hw, List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd h' (G.cellBefore_asymm h)) hp
    G.pairwise_cellList ((List.perm_ext_iff_of_nodup (hnd hp) (hnd G.pairwise_cellList)).2
      fun p => ?_)]
  rw [mem_cellList, hl, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact G.crossingCell_mem hB hk hs _
  · intro h
    obtain ⟨c, hc⟩ := G.exists_crossing_of_mem hB hk hs h
    exact ⟨(Tuple.sort (B.crossingAngle strand)).symm c, by simpa using hc⟩

omit hs in
/-- A link along the annular curves of a grid diagram projects to the closure of its braid
word. -/
theorem represents_closureWord : G.closureWord.closureDiagram.Represents B := by
  obtain ⟨D, hgen, strand, hs⟩ := (G.annular_isGeneric hB hk).exists_isProjectionOf
  set hb := G.annular_isBraided hB hk
  have key : ∀ {m : ℕ}, Fintype.card hb.Sheet = m → ∀ w : BraidWord m,
      w.map (Prod.map Fin.val id) = (hb.braidWord hs.isVisitPlacement).map (Prod.map Fin.val id) →
        w.closureDiagram.IsProjectionOf B := by
    rintro m rfl w hw
    rw [List.map_injective_iff.2
      (Fin.val_injective.prodMap Function.injective_id) hw]
    exact hb.isProjectionOf_braidWord hgen hs
  refine ⟨B, B.isIsotopic_refl, key (G.card_sheet_eq_numStrands hB hk) _ ?_⟩
  rw [G.map_braidWord hB hk hs, map_closureWord]
  intro t r hr
  obtain ⟨c, hc⟩ := G.exists_crossing_of_mem hB hk hs hr
  rw [← G.card_sheet_eq_numStrands hB hk, ← hc, ← G.level_eq_cellLetter hB hk hs c]
  exact hb.level_add_one_lt hs.isVisitPlacement c

omit hs in
/-- A link along the annular curves of a grid diagram is the closure of its braid word. -/
theorem isClosure_of_annularCurve :
    BraidGroup.IsClosure (BraidGroup.ofWord G.closureWord) B :=
  ⟨G.closureWord, rfl, G.represents_closureWord hB hk⟩

end GridDiagram

end Canon
