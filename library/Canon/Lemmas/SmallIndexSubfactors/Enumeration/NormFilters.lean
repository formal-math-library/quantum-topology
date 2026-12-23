/-
The norm test as filters of the search.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.PositiveDefinite
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Translate

/-!
# The norm filters

The filters that drop a state with part of its next depth as soon as one of its two graphs has a
piece of norm squared at least `p / q`. The form `p ‖z‖² - q ‖B z‖²` on the vertices at an even
distance below the last whole depth is reduced once to that depth; a further vertex subtracts
the square of its row. The filters are sound at every offset of the search for eigenvalues with
`d ^ 2 * q < p`.

* `SmallIndexSubfactors.Enumeration.normFilters`: the filters.
* `SmallIndexSubfactors.Enumeration.soundFrom_normFilters`: their soundness.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

/-- The labels of a truncation at an even distance below its last depth. -/
def classLabels (T : List (List (List ℕ))) : List (ℕ × ℕ) :=
  (pieceLabels T).filter fun a => a.1 % 2 == T.length % 2

/-- The labels of a truncation at an odd distance below its last depth. -/
def otherLabels (T : List (List (List ℕ))) : List (ℕ × ℕ) :=
  (pieceLabels T).filter fun a => a.1 % 2 != T.length % 2

/-- The number of vertices of the last depth of a truncation. -/
def topSize (T : List (List (List ℕ))) : ℕ :=
  (T.map List.length).getLastD 1

/-- The quadratic form `p ‖z‖²` in `n` variables. -/
def scalarForm (p : ℕ) : ℕ → List (ℕ × List ℕ)
  | 0 => []
  | n + 1 => (p, []) :: scalarForm p n

/-- The form of a truncation on the vertices of `classLabels`, reduced to the last depth. -/
noncomputable def reducedForm (p q : ℕ) (T : List (List (List ℕ))) : ℕ × List (ℕ × List ℕ) :=
  reduce ((classLabels T).length - topSize T) (q,
    withRows q (scalarForm p (classLabels T).length)
      ((otherLabels T).map fun b => (classLabels T).map fun a => pieceEntry T a b))

/-- The test that stored depths with further rows on top stay below norm squared `p / q`. -/
noncomputable def withinNorm (p q : ℕ) (T : List (List (List ℕ))) (rows : List (List ℕ)) : Bool :=
  isPosDef (withRows (reducedForm p q T).1 (reducedForm p q T).2 rows)

/-- The filters by the norm at the bound `p / q`. A finished state needs no test: each depth was
tested with all its vertices. -/
noncomputable def normFilters (p q : ℕ) : StateFilters where
  paired s u := withinNorm p q (s.map LevelUnits.leftRows) (u.map Prod.fst) &&
    withinNorm p q (s.map LevelUnits.rightRows) (u.map Prod.snd)
  orbitLeft s u := withinNorm p q (s.map LevelUnits.leftRows) (u.flatMap unitRows)
  orbitRight s u := withinNorm p q (s.map LevelUnits.rightRows) (u.flatMap unitRows)
  whole _ := true

/-- The form `p ‖z‖²`. -/
theorem formValue_scalarForm (p : ℕ) : ∀ {n : ℕ} {z : List ℝ}, z.length ≤ n →
    formValue (scalarForm p n) z = p * (z.map (· ^ 2)).sum
  | n, [], _ => by cases n <;> simp [scalarForm, formValue]
  | n + 1, x :: z, h => by
    rw [scalarForm, formValue, formValue_scalarForm p (by simpa using h), List.map_cons,
      List.sum_cons]
    cases z <;> simp [linValue, mul_add]

/-- The scalar form has `n` variables. -/
theorem length_scalarForm (p : ℕ) : ∀ n, (scalarForm p n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (length_scalarForm p n)

/-- A linear form with entries `e` as a sum over positions. -/
theorem linValue_map {α : Type*} (e : α → ℕ) : ∀ (l : List α) (z : List ℝ),
    linValue (l.map e) z = ∑ i : Fin l.length, (e l[i.1] : ℝ) * z.getD i 0
  | [], z => by cases z <;> simp [linValue]
  | a :: l, [] => by simp [linValue]
  | a :: l, x :: z => by
    rw [List.map_cons, linValue, linValue_map e l z]
    simp [Fin.sum_univ_succ]

/-- A sum over a list as a sum over its positions. -/
theorem sum_map_eq_sum_getElem {α : Type*} (f : α → ℝ) (l : List α) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.1] :=
  (Fin.sum_univ_fun_getElem l f).symm

/-- The labels of a longer truncation. -/
theorem labelsFrom_append (ss ss' : List ℕ) : ∀ j,
    labelsFrom j (ss ++ ss') = labelsFrom j ss ++ labelsFrom (j + ss.length) ss' := by
  induction ss with
  | nil => exact fun j => rfl
  | cons s ss ih =>
    intro j
    rw [List.cons_append, labelsFrom, labelsFrom, ih, List.append_assoc, List.length_cons,
      show j + (ss.length + 1) = j + 1 + ss.length by omega]

/-- One further depth adds its labels at the end. -/
theorem pieceLabels_concat (T : List (List (List ℕ))) (rows : List (List ℕ)) :
    pieceLabels (T ++ [rows]) =
      pieceLabels T ++ (List.range rows.length).map fun i => (T.length + 1, i) := by
  rw [pieceLabels, List.map_append, ← List.cons_append, labelsFrom_append]
  simp [pieceLabels, labelsFrom]

/-- The last depth gives the last labels. -/
theorem exists_pieceLabels_eq (T : List (List (List ℕ))) :
    ∃ lower, pieceLabels T = lower ++ (List.range (topSize T)).map (fun i => (T.length, i)) ∧
      ∀ a ∈ lower, a.1 < T.length := by
  induction T using List.reverseRecOn with
  | nil => exact ⟨[], rfl, by simp⟩
  | append_singleton T rows _ =>
    refine ⟨pieceLabels T, by simp [pieceLabels_concat, topSize], fun a ha => ?_⟩
    obtain ⟨-, h⟩ := mem_labelsFrom ha
    by_contra hlt
    rw [List.length_append, List.length_singleton] at hlt
    rw [List.getD_eq_default _ _ (by simp; omega)] at h
    omega

/-- An entry between old depths is not changed by a further depth. -/
theorem pieceEntry_concat {T : List (List (List ℕ))} (rows : List (List ℕ)) {a b : ℕ × ℕ}
    (ha : a.1 ≤ T.length) (hb : b.1 ≤ T.length) :
    pieceEntry (T ++ [rows]) a b = pieceEntry T a b := by
  unfold pieceEntry
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rfl

/-- The squares of the entries of a vector, summed by position. -/
theorem sum_getD_sq : ∀ {n : ℕ} {z : List ℝ}, z.length ≤ n →
    ∑ i : Fin n, z.getD i 0 ^ 2 = (z.map (· ^ 2)).sum
  | n, [], _ => by simp
  | n + 1, x :: z, h => by
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons,
      ← sum_getD_sq (n := n) (z := z) (by simpa using h)]
    simp

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- The rows of the new depth see only the last whole depth. -/
theorem linValue_classLabels_concat (T : List (List (List ℕ))) (rows : List (List ℕ)) {k : ℕ}
    (hk : k < rows.length) (hlen : rows[k].length = topSize T) (z : List ℝ) :
    linValue ((classLabels T).map fun a =>
        pieceEntry (T ++ [rows]) a (T.length + 1, k)) z =
      linValue (rows[k]) (z.drop ((classLabels T).length - topSize T)) := by
  obtain ⟨lower, hl, hlt⟩ := exists_pieceLabels_eq T
  have hcls : classLabels T = (lower.filter fun a => a.1 % 2 == T.length % 2) ++
      (List.range (topSize T)).map fun i => (T.length, i) := by
    rw [classLabels, hl, List.filter_append]
    exact congrArg (_ ++ ·) (List.filter_eq_self.2 fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      simp)
  rw [hcls, List.map_append, List.length_append, List.length_map, List.length_range,
    Nat.add_sub_cancel, List.map_map]
  have hlow : (lower.filter fun a => a.1 % 2 == T.length % 2).map
      (fun a => pieceEntry (T ++ [rows]) a (T.length + 1, k)) =
      List.replicate (lower.filter fun a => a.1 % 2 == T.length % 2).length 0 :=
    List.eq_replicate_iff.2 ⟨by rw [List.length_map], fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := hlt a (List.mem_filter.1 ha).1
      rw [pieceEntry, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]⟩
  have htop : (List.range (topSize T)).map ((fun a =>
      pieceEntry (T ++ [rows]) a (T.length + 1, k)) ∘ fun i => (T.length, i)) =
      rows[k] :=
    List.ext_getElem (by simp [hlen]) fun i h1 h2 => by
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [pieceEntry, if_pos rfl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
        List.getD_cons_zero, List.getD_eq_getElem _ _ hk,
        List.getD_eq_getElem _ _ (by simpa using h2)]
  rw [hlow, htop]
  exact linValue_replicate_zero_append _ _ _

/-- A piece of the graph on a truncation with further rows on top passes the norm test. -/
theorem withinNorm_of_embedding (hG : G.IsGraded d) {p q : ℕ} (hpq : d ^ 2 * q < p)
    (T : List (List (List ℕ))) (rows : List (List ℕ)) (htop : ∀ r ∈ rows, r.length = topSize T)
    (f : Fin (pieceMatrix (T ++ [rows])).length ↪ V)
    (hf : ∀ i j : Fin (pieceMatrix (T ++ [rows])).length,
      entry (pieceMatrix (T ++ [rows])) i j ≤ nearAdj G (f i) (f j)) :
    withinNorm p q T rows = true := by
  have hlen : (pieceMatrix (T ++ [rows])).length = (pieceLabels (T ++ [rows])).length :=
    List.length_map _
  have hC : (classLabels T) ⊆ pieceLabels (T ++ [rows]) := fun a ha => by
    rw [pieceLabels_concat]
    exact List.mem_append_left _ (List.mem_filter.1 ha).1
  let O : List (ℕ × ℕ) :=
    otherLabels T ++ (List.range rows.length).map fun i => (T.length + 1, i)
  have hO : O ⊆ pieceLabels (T ++ [rows]) := fun a ha => by
    rw [pieceLabels_concat]
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ (List.mem_filter.1 ha).1
    · exact List.mem_append_right _ ha
  have hold : ∀ a ∈ pieceLabels T, a.1 ≤ T.length := fun a ha => by
    obtain ⟨lower, hl, hlt⟩ := exists_pieceLabels_eq T
    rcases List.mem_append.1 (hl ▸ ha) with ha | ha
    · exact (hlt a ha).le
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      rfl
  have hCnd : (classLabels T).Nodup := (nodup_labelsFrom _ _).filter _
  have hOnd : O.Nodup := List.nodup_append.2 ⟨(nodup_labelsFrom _ _).filter _,
    List.nodup_range.map fun _ _ h => (Prod.ext_iff.1 h).2, fun a ha b hb => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      rintro rfl
      have := hold _ (List.mem_filter.1 ha).1
      simp at this⟩
  let pos : {a // a ∈ pieceLabels (T ++ [rows])} → Fin (pieceMatrix (T ++ [rows])).length :=
    fun a => ⟨(pieceLabels (T ++ [rows])).idxOf a.1, hlen ▸ List.idxOf_lt_length_iff.2 a.2⟩
  have hpos : Function.Injective pos := fun a c h =>
    Subtype.ext ((List.idxOf_inj a.2).1 (Fin.ext_iff.1 h))
  let fC : Fin (classLabels T).length ↪ V :=
    ⟨fun i => f (pos ⟨_, hC (List.getElem_mem i.isLt)⟩), fun i j h => Fin.ext
      (hCnd.getElem_inj_iff.1 (Subtype.ext_iff.1 (hpos (f.injective h))))⟩
  let fO : Fin O.length ↪ V :=
    ⟨fun i => f (pos ⟨_, hO (List.getElem_mem i.isLt)⟩), fun i j h => Fin.ext
      (hOnd.getElem_inj_iff.1 (Subtype.ext_iff.1 (hpos (f.injective h))))⟩
  let old := (otherLabels T).map fun b => (classLabels T).map fun a => pieceEntry T a b
  have key : ∀ z : List ℝ, z.length ≤ (classLabels T).length →
      (old.map fun r => linValue r z ^ 2).sum +
        (rows.map fun r => linValue r (z.drop ((classLabels T).length - topSize T)) ^ 2).sum ≤
          d ^ 2 * (z.map (· ^ 2)).sum := by
    intro z hz
    have hbound := sum_sq_step_le hG fC fO
      (fun i j => pieceEntry (T ++ [rows]) (classLabels T)[i.1] O[j.1]) (fun i j => by
        have := hf (pos ⟨_, hC (List.getElem_mem i.isLt)⟩) (pos ⟨_, hO (List.getElem_mem j.isLt)⟩)
        rw [entry_pieceMatrix _ (hlen ▸ Fin.isLt _) (hlen ▸ Fin.isLt _)] at this
        simp only [pos] at this
        rwa [List.getElem_idxOf, List.getElem_idxOf] at this) fun i => z.getD i 0
    have hval : ∀ j : Fin O.length, ∑ i : Fin (classLabels T).length,
        (pieceEntry (T ++ [rows]) (classLabels T)[i.1] O[j.1] : ℝ) * z.getD i 0 =
          linValue ((classLabels T).map fun a => pieceEntry (T ++ [rows]) a O[j.1]) z :=
      fun j => (linValue_map (fun a => pieceEntry (T ++ [rows]) a O[j.1]) _ z).symm
    simp only [hval] at hbound
    have hsq : ∑ i : Fin (classLabels T).length, z.getD i 0 ^ 2 = (z.map (· ^ 2)).sum := by
      exact sum_getD_sq hz
    rw [← sum_map_eq_sum_getElem (fun b => linValue ((classLabels T).map fun a =>
      pieceEntry (T ++ [rows]) a b) z ^ 2), List.map_append, List.sum_append, List.map_map,
      hsq] at hbound
    have hnew : ((List.range rows.length).map ((fun b => linValue ((classLabels T).map fun a =>
        pieceEntry (T ++ [rows]) a b) z ^ 2) ∘ fun i => (T.length + 1, i))).sum =
        (rows.map fun r =>
          linValue r (z.drop ((classLabels T).length - topSize T)) ^ 2).sum := by
      refine congrArg List.sum (List.ext_getElem (by simp) fun k h1 h2 => ?_)
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [linValue_classLabels_concat T rows (by simpa using h2) (htop _ (List.getElem_mem _))]
    have hold' : ((otherLabels T).map fun b => linValue ((classLabels T).map fun a =>
        pieceEntry (T ++ [rows]) a b) z ^ 2) = ((otherLabels T).map fun b =>
          (classLabels T).map fun a => pieceEntry T a b).map fun r => linValue r z ^ 2 := by
      rw [List.map_map]
      refine List.map_congr_left fun b hb => ?_
      simp only [Function.comp_apply]
      congr 2
      refine List.map_congr_left fun a ha => ?_
      rw [pieceEntry_concat rows (hold a (List.mem_filter.1 ha).1)
        (hold b (List.mem_filter.1 hb).1)]
    rwa [hnew, hold'] at hbound
  have hle : ∀ z : List ℝ, z.length ≤ (scalarForm p (classLabels T).length).length →
      q * (old.map fun r => linValue r z ^ 2).sum ≤
        formValue (scalarForm p (classLabels T).length) z := fun z hz => by
    rw [length_scalarForm] at hz
    rw [formValue_scalarForm p hz]
    have h1 := mul_le_mul_of_nonneg_left (key z hz) (Nat.cast_nonneg q)
    have h2 := mul_le_mul_of_nonneg_right hpq.le
      (List.sum_nonneg (l := z.map (· ^ 2)) fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact sq_nonneg y)
    have h3 : (0 : ℝ) ≤
        (rows.map fun r => linValue r (z.drop ((classLabels T).length - topSize T)) ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
        exact sq_nonneg _
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  refine isPosDef_withRows_reduce (fun z hz hne => ?_) (by
    rw [length_withRows, length_scalarForm]; omega)
  rw [length_withRows, length_scalarForm] at hz
  have hsum : (0 : ℝ) < (z.map (· ^ 2)).sum := by
    obtain ⟨w, hw, hw0⟩ := hne
    refine lt_of_lt_of_le (pow_two_pos_of_ne_zero hw0)
      (List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem hw))
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact sq_nonneg y
  rw [formValue_withRows _ _ _ _ (by rwa [length_scalarForm]) hle, formValue_scalarForm p hz]
  have h1 := mul_le_mul_of_nonneg_left (key z hz) (Nat.cast_nonneg q)
  have h2 := mul_lt_mul_of_pos_right hpq hsum
  simp only [old] at h1
  nlinarith

/-- Whole levels recorded from one vertex of depth `m`, with vertices of the next depth, pass the
norm test. -/
theorem withinNorm_levelRow (hG : G.IsGraded d) {p q m : ℕ} (hpq : d ^ 2 * q < p)
    (T : List (List (List ℕ))) (lv : ℕ → List V) (h0 : (lv 0).length = 1)
    (hlv : ∀ i, i ≤ T.length → IsLevelList G (m + i) (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    (ws : List V) (hws : ws.Nodup) (hw : ∀ w ∈ ws, G.depth w = m + T.length + 1) :
    withinNorm p q T (ws.map (levelRow G (lv T.length))) = true := by
  obtain ⟨b₀, hb₀⟩ := List.length_eq_one_iff.1 h0
  obtain ⟨f, -, hf⟩ := exists_embedding_pieceMatrix_next hG lv hb₀ hlv hrows hws hw
  have htop : (lv T.length).length = topSize T := by
    rcases Nat.eq_zero_or_pos T.length with h | h
    · rw [h, h0, topSize, List.eq_nil_of_length_eq_zero h]
      rfl
    · obtain ⟨T', last, rfl⟩ : ∃ T' last, T = T' ++ [last] :=
        ⟨T.dropLast, T.getLast (by rintro rfl; simp at h), (List.dropLast_append_getLast _).symm⟩
      have := hrows T'.length (by simp)
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at this
      simp [topSize, this]
  refine withinNorm_of_embedding hG hpq T _ (fun r hr => ?_) f hf
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hr
  rw [levelRow, List.length_map, htop]

/-- A list with the values of a function in some order comes from the arguments in that order. -/
theorem exists_perm_of_perm_map {α β : Type*} {f : α → β} {u w : List β} (h : u.Perm w) :
    ∀ {ws : List α}, ws.map f = w → ∃ ws' : List α, ws'.Perm ws ∧ ws'.map f = u := by
  induction h with
  | nil => exact fun {ws} hw => ⟨ws, List.Perm.refl _, hw⟩
  | cons x _ ih =>
    intro ws hw
    obtain ⟨a, ws₀, rfl, ha, hw₀⟩ := List.map_eq_cons_iff.1 hw
    obtain ⟨ws', hp, hm⟩ := ih hw₀
    exact ⟨a :: ws', hp.cons a, by simp [ha, hm]⟩
  | swap x y l =>
    intro ws hw
    obtain ⟨a, ws₀, rfl, ha, hw₀⟩ := List.map_eq_cons_iff.1 hw
    obtain ⟨b, ws₁, rfl, hb, hw₁⟩ := List.map_eq_cons_iff.1 hw₀
    exact ⟨b :: a :: ws₁, List.Perm.swap _ _ _, by simp [ha, hb, hw₁]⟩
  | trans _ _ ih₁ ih₂ =>
    intro ws hw
    obtain ⟨ws₂, hp₂, hm₂⟩ := ih₂ hw
    obtain ⟨ws₁, hp₁, hm₁⟩ := ih₁ hm₂
    exact ⟨ws₁, hp₁.trans hp₂, hm₁⟩

variable {V' : Type*} {G' : WGraph V'} {d' : ℝ}

/-- The norm filters are sound at every offset. -/
theorem soundFrom_normFilters (hG : G.IsGraded d) (hG' : G'.IsGraded d') {p q : ℕ}
    (hpq : d ^ 2 * q < p) (hpq' : d' ^ 2 * q < p) (D : DepthMatching G G') (m : ℕ) :
    (normFilters p q).SoundFrom D m := by
  classical
  have hrows : ∀ {lv lv'} {s : List LevelUnits}, IsTruncationFrom D m lv lv' s →
      (∀ i, i < (s.map LevelUnits.leftRows).length →
        (s.map LevelUnits.leftRows).getD i [] = (lv (i + 1)).map (levelRow G (lv i))) ∧
      ∀ i, i < (s.map LevelUnits.rightRows).length →
        (s.map LevelUnits.rightRows).getD i [] = (lv' (i + 1)).map (levelRow G' (lv' i)) := by
    intro lv lv' s h
    constructor <;> intro i hi <;> rw [List.length_map] at hi <;>
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
    · exact (h.describes i hi).rows_eq.1
    · exact (h.describes i hi).rows_eq.2
  have left : ∀ {lv lv'} {s : List LevelUnits}, IsTruncationFrom D m lv lv' s →
      ∀ ws : List V, ws.Nodup → (∀ w ∈ ws, G.depth w = m + s.length + 1) →
        withinNorm p q (s.map LevelUnits.leftRows) (ws.map (levelRow G (lv s.length))) = true :=
    fun {lv lv' s} h ws hws hw => by
      have := withinNorm_levelRow hG hpq (m := m) (s.map LevelUnits.leftRows) lv
        h.length_left
        (fun i hi => h.isLevelList_left i (by simpa using hi)) (hrows h).1 ws hws
        (by simpa using hw)
      rwa [List.length_map] at this
  have right : ∀ {lv lv'} {s : List LevelUnits}, IsTruncationFrom D m lv lv' s →
      ∀ ws : List V', ws.Nodup → (∀ w ∈ ws, G'.depth w = m + s.length + 1) →
        withinNorm p q (s.map LevelUnits.rightRows) (ws.map (levelRow G' (lv' s.length))) =
          true :=
    fun {lv lv' s} h ws hws hw => by
      have := withinNorm_levelRow hG' hpq' (m := m) (s.map LevelUnits.rightRows) lv'
        h.length_right
        (fun i hi => h.isLevelList_right i (by simpa using hi)) (hrows h).2 ws hws
        (by simpa using hw)
      rwa [List.length_map] at this
  constructor
  · intro lv lv' s h hodd ws hws u hu
    obtain ⟨ws', hp, rfl⟩ := exists_perm_of_perm_map hu rfl
    have hws' := hp.nodup_iff.2 hws
    simp only [normFilters, Bool.and_eq_true, List.map_map]
    constructor
    · have := left h (ws'.map Subtype.val) (hws'.map Subtype.val_injective) fun w hw => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
        exact v.2
      rwa [List.map_map] at this
    · have := right h (ws'.map fun v => (D.across _ hodd v).1)
        (hws'.map (Subtype.val_injective.comp (D.across _ hodd).injective)) fun w hw => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
          exact (D.across _ hodd v).2
      rwa [List.map_map] at this
  · intro lv lv' s h _ os hos u hu
    obtain ⟨os', hp, rfl⟩ := exists_perm_of_perm_map hu rfl
    simp only [normFilters, flatMap_unitRows_map_orbitUnit]
    have := left h ((os'.flatMap (orbitList (D.left _))).map Subtype.val)
      (((hp.flatMap_right _).nodup_iff.2 hos).map Subtype.val_injective) fun w hw => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
        exact v.2
    rwa [List.map_map] at this
  · intro lv lv' s h _ os hos u hu
    obtain ⟨os', hp, rfl⟩ := exists_perm_of_perm_map hu rfl
    simp only [normFilters, flatMap_unitRows_map_orbitUnit]
    have := right h ((os'.flatMap (orbitList (D.right _))).map Subtype.val)
      (((hp.flatMap_right _).nodup_iff.2 hos).map Subtype.val_injective) fun w hw => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
        exact v.2
    rwa [List.map_map] at this
  · exact fun _ _ _ _ => rfl

end SmallIndexSubfactors.Enumeration
