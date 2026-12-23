import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Multisets
import Canon.Lemmas.SmallIndexSubfactors.NormBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.GetD

/-!
# One generating step for weighted graded graphs

The level above an enumerated level of a weighted graded graph is, in some order, one of the
lists that the generator prints: lists of rows of edge numbers to the level below, each row
non-zero with squares of sum at most `k`, each column within the same bound. The same holds for
the two steps of the classification of principal graph pairs: at an odd depth a vertex is added
to each of the two graphs at once, at an even depth a self-dual vertex or a pair of dual ones.

## Main results

* `SmallIndexSubfactors.Enumeration.exists_pairedLevel_mem_multisets`: completeness of the step
  that adds vertices to two graphs at once.
* `SmallIndexSubfactors.Enumeration.exists_orbitLevel_mem_multisets`: completeness of the step
  that adds orbits of an involution.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ} {k n : ℕ}

/-- The list enumerates the vertices of one depth, each once. -/
def IsLevelList (G : WGraph V) (n : ℕ) (l : List V) : Prop :=
  l.Nodup ∧ ∀ v, v ∈ l ↔ G.depth v = n

/-- The numbers of edges from a vertex to the vertices of a list. -/
def levelRow (G : WGraph V) (prev : List V) (w : V) : List ℕ :=
  prev.map fun p => G.adj p w

/-- The lists of length `m` of natural numbers whose squares add up to at most `k`. -/
def boundedRows (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => ((List.range (k + 1)).filter fun a => Nat.ble (a * a) k).flatMap fun a =>
      (boundedRows (k - a * a) m).map (a :: ·)

/-- The rows a new vertex may have: not all zero, squares adding up to at most `k`. -/
def candidateRows (k m : ℕ) : List (List ℕ) :=
  (boundedRows k m).filter fun r => r.any fun a => a != 0

/-- The column test: at position `i` the squares already used, `used i`, and the squares of the
entries of the rows at `i` add up to at most `k`. It runs through the columns by recursors on
the operations of `Nat`, which are cheaper for the kernel to evaluate. -/
noncomputable def columnsWithin (k : ℕ) (used : List ℕ) : List (List ℕ) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool) (fun _ => true)
    (fun u _ f rows =>
      Nat.ble (List.rec (motive := fun _ => ℕ) u
          (fun r _ t => Nat.add (Nat.mul (r.headD 0) (r.headD 0)) t) rows) k &&
        f (List.rec (motive := fun _ => List (List ℕ)) [] (fun r _ t => r.tail :: t) rows)) used

/-- The column test position by position. -/
theorem columnsWithin_eq (k : ℕ) : ∀ (used : List ℕ) (rows : List (List ℕ)),
    columnsWithin k used rows = (List.range used.length).all fun i =>
      Nat.ble (used.getD i 0 + (rows.map fun r => r.getD i 0 * r.getD i 0).sum) k
  | [], _ => rfl
  | u :: used, rows => by
    have hsum : ∀ rows : List (List ℕ), (List.rec (motive := fun _ => ℕ) u
        (fun r _ t => Nat.add (Nat.mul (r.headD 0) (r.headD 0)) t) rows) =
        u + (rows.map fun r => r.getD 0 0 * r.getD 0 0).sum := fun rows => by
      induction rows with
      | nil => rfl
      | cons r rows ih =>
        change Nat.add (Nat.mul (r.headD 0) (r.headD 0)) _ = _
        rw [ih, List.map_cons, List.sum_cons, show r.headD 0 = r.getD 0 0 by cases r <;> rfl,
          Nat.add_eq, Nat.mul_eq]
        omega
    have htail : ∀ rows : List (List ℕ), (List.rec (motive := fun _ => List (List ℕ)) []
        (fun r _ t => r.tail :: t) rows) = rows.map List.tail := fun rows => by
      induction rows with
      | nil => rfl
      | cons r rows ih => simp [ih]
    have htail_getD : ∀ (r : List ℕ) i, r.tail.getD i 0 = r.getD (i + 1) 0 := fun r i => by
      cases r <;> simp
    change (_ && columnsWithin k used _) = _
    rw [columnsWithin_eq k used, hsum, htail, List.length_cons, List.range_succ_eq_map,
      List.all_cons, List.all_map]
    simp only [Function.comp_def, List.map_map, htail_getD, List.getD_cons_zero,
      List.getD_cons_succ, Nat.succ_eq_add_one]

/-- Every list within the bound is listed. -/
theorem mem_boundedRows : ∀ {k : ℕ} {r : List ℕ},
    (r.map fun a => a * a).sum ≤ k → r ∈ boundedRows k r.length
  | k, [], _ => by simp [boundedRows]
  | k, a :: r, h => by
    rw [List.map_cons, List.sum_cons] at h
    have ha : a ≤ a * a := Nat.le_mul_self a
    simp only [List.length_cons, boundedRows, List.mem_flatMap, List.mem_filter, List.mem_range,
      Nat.ble_eq, List.mem_map]
    exact ⟨a, ⟨by omega, by omega⟩, r, mem_boundedRows (by omega), rfl⟩

/-- The row of a vertex to a list of its lower neighbours is a candidate. -/
theorem levelRow_mem_candidateRows (hG : G.IsGraded d) (hk : d ^ 2 < k + 1) {prev : List V}
    (hprev : IsLevelList G n prev) {w : V} (hw : G.depth w = n + 1) :
    levelRow G prev w ∈ candidateRows k prev.length := by
  classical
  refine List.mem_filter.2 ⟨?_, ?_⟩
  · have hlen : (levelRow G prev w).length = prev.length := List.length_map _
    rw [← hlen]
    refine mem_boundedRows ?_
    simp only [levelRow, List.map_map]
    rw [← List.sum_toFinset _ hprev.1]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun p hp => ?_)
      (sum_sq_nearAdj_le_nat hG hk w prev.toFinset)
    rw [List.mem_toFinset, hprev.2] at hp
    rw [Function.comp_apply, nearAdj_comm hG, nearAdj_of_succ (by omega), sq]
  · obtain ⟨p, hp, hpw⟩ := hG.exists_parent w (by omega)
    exact List.any_eq_true.2 ⟨G.adj p w, List.mem_map.2 ⟨p, (hprev.2 p).2 (by omega), rfl⟩,
      bne_iff_ne.2 hpw⟩

/-- The rows of finitely many vertices one level up pass the column test. -/
theorem columnsWithin_levelRow (hG : G.IsGraded d) (hk : d ^ 2 < k + 1) {prev below : List V}
    (hprev : IsLevelList G n prev) (hbelow : below.Nodup)
    (hdepth : ∀ u ∈ below, G.depth u + 1 = n) {ws : List V} (hws : ws.Nodup)
    (hw : ∀ w ∈ ws, G.depth w = n + 1) :
    columnsWithin k (prev.map fun p => ((levelRow G below p).map fun a => a * a).sum)
      (ws.map (levelRow G prev)) = true := by
  classical
  rw [columnsWithin_eq, List.all_eq_true]
  intro i hi
  rw [List.mem_range, List.length_map] at hi
  rw [Nat.ble_eq, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, levelRow,
    List.map_map, List.map_map]
  have hp : G.depth prev[i] = n := (hprev.2 _).1 (List.getElem_mem hi)
  have hdis : Disjoint below.toFinset ws.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset] at hv hv'
    have := hdepth v hv
    have := hw v hv'
    omega
  refine le_trans (le_of_eq ?_)
    (sum_sq_nearAdj_le_nat hG hk prev[i] (below.toFinset ∪ ws.toFinset))
  rw [Finset.sum_union hdis, List.sum_toFinset _ hbelow, List.sum_toFinset _ hws]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun u hu => ?_))
    (congrArg List.sum (List.map_congr_left fun w hw' => ?_))
  · rw [Function.comp_apply, nearAdj_comm hG, nearAdj_of_succ (by have := hdepth u hu; omega), sq]
  · rw [Function.comp_apply, List.getD_eq_getElem _ _ (by simpa [levelRow] using hi),
      nearAdj_of_succ (by have := hw w hw'; omega), sq]
    simp [levelRow]

/-- The vertices of one depth of a weighted graded graph form a finite type. -/
@[instance_reducible]
noncomputable def levelFintype (hG : G.IsGraded d) (n : ℕ) : Fintype {v // G.depth v = n} :=
  (hG.finite_depth n).fintype

/-- With `d ^ 2 < k + 1` a depth has at most `k` times as many vertices as the one below. -/
theorem card_level_le_mul_length (hG : G.IsGraded d) (hk : d ^ 2 < k + 1) {prev : List V}
    (hprev : IsLevelList G n prev) [Fintype {v // G.depth v = n + 1}] :
    Fintype.card {v // G.depth v = n + 1} ≤ k * prev.length := by
  classical
  rw [Fintype.card, ← Finset.card_map (Function.Embedding.subtype _),
    ← List.toFinset_card_of_nodup hprev.1]
  exact card_succ_level_le hG hk _ _ (fun w => by rw [List.mem_toFinset]; exact hprev.2 w)
    fun w hw => by obtain ⟨⟨w', hw'⟩, -, rfl⟩ := Finset.mem_map.1 hw; exact hw'

/-- An enumeration of the vertices of one depth as a list of vertices. -/
theorem isLevelList_map_val {la : List {v // G.depth v = n}} (h : la.Nodup)
    (h' : ∀ a, a ∈ la) : IsLevelList G n (la.map Subtype.val) :=
  ⟨h.map Subtype.val_injective, fun v =>
    ⟨fun hv => by obtain ⟨⟨w, hw⟩, -, rfl⟩ := List.mem_map.1 hv; exact hw,
      fun hv => List.mem_map.2 ⟨⟨v, hv⟩, h' _, rfl⟩⟩⟩

/-- A sub-multiset of the values on a finite type is the list of values on distinct points, up
to order. -/
theorem exists_nodup_perm_map {α β : Type*} [Fintype α] (key : α → β) {l : List β}
    (h : (l : Multiset β) ≤ (Finset.univ : Finset α).val.map key) :
    ∃ la : List α, la.Nodup ∧ l.Perm (la.map key) := by
  obtain ⟨lu, hlu⟩ : ∃ lu : List α, (lu : Multiset α) = (Finset.univ : Finset α).val :=
    ⟨_, Multiset.coe_toList _⟩
  have hnd : lu.Nodup := Multiset.coe_nodup.1 (hlu ▸ Finset.univ.nodup)
  rw [← hlu, Multiset.map_coe, Multiset.coe_le] at h
  obtain ⟨l', hperm, hsub⟩ := h
  obtain ⟨la, hla, rfl⟩ := List.sublist_map_iff.1 hsub
  exact ⟨la, hla.nodup hnd, hperm.symm⟩

/-- The column test does not depend on the order of the rows. -/
theorem columnsWithin_perm (k : ℕ) (used : List ℕ) {r r' : List (List ℕ)} (h : r.Perm r') :
    columnsWithin k used r = columnsWithin k used r' := by
  simp only [columnsWithin_eq, fun i => (h.map fun r : List ℕ => r.getD i 0 * r.getD i 0).sum_eq]

/-- **Completeness for two graphs matched at one depth.** With a matching of the vertices of
depth `n + 1` of two graphs, the pairs of rows are, in some order, one of the lists of the
generator. -/
theorem exists_pairedLevel_mem_multisets (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (hk : d ^ 2 < k + 1) (hk' : d' ^ 2 < k + 1) {prev : List V} {prev' : List V'}
    (hprev : IsLevelList G n prev) (hprev' : IsLevelList G' n prev')
    (τ : {v // G.depth v = n + 1} ≃ {v // G'.depth v = n + 1})
    {cands : List (List ℕ × List ℕ)}
    (hcands : ∀ r ∈ candidateRows k prev.length, ∀ r' ∈ candidateRows k prev'.length,
      (∃ v, r = levelRow G prev v.1 ∧ r' = levelRow G' prev' (τ v).1) → (r, r') ∈ cands)
    {P : List (List ℕ × List ℕ) → Bool}
    (hP : ∀ ws : List {v // G.depth v = n + 1}, ws.Nodup → ∀ l : List (List ℕ × List ℕ),
      l.Perm (ws.map fun v => (levelRow G prev v.1, levelRow G' prev' (τ v).1)) → P l = true) :
    ∃ next next', IsLevelList G (n + 1) next ∧ IsLevelList G' (n + 1) next' ∧
      ∃ ws : List {v // G.depth v = n + 1}, next = ws.map Subtype.val ∧
        next' = ws.map (fun v => (τ v).1) ∧
        (next.map (levelRow G prev)).zip (next'.map (levelRow G' prev')) ∈
          multisets P (k * prev.length) cands [] := by
  have := levelFintype hG (n + 1)
  obtain ⟨l, hl, hl'⟩ := exists_mem_multisets (P := P) (N := k * prev.length) (cands := cands)
    (m := (Finset.univ : Finset {v // G.depth v = n + 1}).val.map
      fun v => (levelRow G prev v.1, levelRow G' prev' (τ v).1))
    (fun x hx => by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
      exact hcands _ (levelRow_mem_candidateRows hG hk hprev v.2) _
        (levelRow_mem_candidateRows hG' hk' hprev' (τ v).2) ⟨v, rfl, rfl⟩)
    (by rw [Multiset.card_map]; exact card_level_le_mul_length hG hk hprev)
    fun l hl => by
      obtain ⟨la, hnd, hperm⟩ := exists_nodup_perm_map _ hl
      exact hP la hnd l hperm
  obtain ⟨la, hnd, hall, hla⟩ := exists_list_map_eq _ hl'
  refine ⟨_, _, isLevelList_map_val hnd hall, ?_, la, rfl, rfl, ?_⟩
  · have := isLevelList_map_val (hnd.map τ.injective)
      fun a => List.mem_map.2 ⟨τ.symm a, hall _, τ.apply_symm_apply a⟩
    rwa [List.map_map] at this
  · rw [List.map_map, List.map_map, List.zip_map']
    exact hla ▸ hl

/-- The rows that a unit of an involution stands for, one per vertex. -/
def unitRows {β : Type*} : β ⊕ β × β → List β
  | Sum.inl r => [r]
  | Sum.inr (r, r') => [r, r']

/-- The units a level with an involution may have: a candidate row for a fixed vertex, or two
candidate rows, the first not after the second, for two vertices exchanged. -/
def orbitCandidates (cands : List (List ℕ)) : List (List ℕ ⊕ List ℕ × List ℕ) :=
  cands.map Sum.inl ++
    cands.tails.flatMap fun t => t.head?.toList.flatMap fun r => t.map fun r' => Sum.inr (r, r')

/-- The units stand for the values at the points of the orbits written out. -/
theorem flatMap_unitRows_map_orbitUnit {α β : Type*} [DecidableEq α] (τ : α → α) (key : α → β) :
    ∀ os : List α,
      (os.map (orbitUnit τ key)).flatMap unitRows = (os.flatMap (orbitList τ)).map key
  | [] => rfl
  | v :: os => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append,
      flatMap_unitRows_map_orbitUnit τ key os]
    congr 1
    rw [orbitUnit, orbitList]
    split_ifs <;> rfl

/-- Two members of a list, the first not after the second, occur as head and member of a tail. -/
theorem inr_mem_orbitCandidates {cands : List (List ℕ)} {r r' : List ℕ} (hr : r ∈ cands)
    (hr' : r' ∈ cands) (h : cands.idxOf r ≤ cands.idxOf r') :
    Sum.inr (r, r') ∈ orbitCandidates cands := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨cands.drop (cands.idxOf r),
    (List.mem_tails _ _).2 (List.drop_suffix _ _), ?_⟩)
  have hlt : cands.idxOf r < cands.length := List.idxOf_lt_length_iff.2 hr
  refine List.mem_flatMap.2 ⟨r, ?_, List.mem_map.2 ⟨r', ?_, rfl⟩⟩
  · rw [List.head?_drop, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    exact List.mem_singleton.2 rfl
  · have hlt' : cands.idxOf r' < cands.length := List.idxOf_lt_length_iff.2 hr'
    rw [List.mem_iff_getElem]
    exact ⟨cands.idxOf r' - cands.idxOf r, by rw [List.length_drop]; omega,
      by rw [List.getElem_drop]; simp [Nat.add_sub_cancel' h]⟩

/-- **Completeness with an involution.** With an involution of the vertices of depth `n + 1`, the
units of its orbits are, in some order, one of the lists of the generator, for any test that
holds on distinct whole orbits. -/
theorem exists_orbitLevel_mem_multisets (hG : G.IsGraded d) (hk : d ^ 2 < k + 1) {prev : List V}
    (hprev : IsLevelList G n prev) [DecidableEq {v // G.depth v = n + 1}]
    {τ : {v // G.depth v = n + 1} → {v // G.depth v = n + 1}} (hτ : ∀ v, τ (τ v) = v)
    {P : List (List ℕ ⊕ List ℕ × List ℕ) → Bool}
    (hP : ∀ os : List {v // G.depth v = n + 1}, (os.flatMap (orbitList τ)).Nodup → ∀ l,
      l.Perm (os.map (orbitUnit τ fun v => levelRow G prev v.1)) → P l = true) :
    ∃ os : List {v // G.depth v = n + 1},
      IsLevelList G (n + 1) ((os.flatMap (orbitList τ)).map Subtype.val) ∧
        os.map (orbitUnit τ fun v => levelRow G prev v.1) ∈
          multisets P (k * prev.length) (orbitCandidates (candidateRows k prev.length)) [] := by
  classical
  have := levelFintype hG (n + 1)
  let key : {v // G.depth v = n + 1} → List ℕ := fun v => levelRow G prev v.1
  let C := candidateRows k prev.length
  have hC : ∀ v, key v ∈ C := fun v => levelRow_mem_candidateRows hG hk hprev v.2
  let e := Fintype.equivFin {v // G.depth v = n + 1}
  let N := Fintype.card {v // G.depth v = n + 1}
  obtain ⟨R, hR⟩ := exists_orbit_reps hτ (fun v => C.idxOf (key v) * N + e v) (by
    intro v w hvw
    have h : (C.idxOf (key v) * N + e v) % N = (C.idxOf (key w) * N + e w) % N :=
      congrArg (· % N) hvw
    simp only [Nat.mul_add_mod_self_right] at h
    rw [Nat.mod_eq_of_lt (e v).isLt, Nat.mod_eq_of_lt (e w).isLt] at h
    exact e.injective (Fin.ext h))
  have hR₁ : ∀ v, v ∈ R ∨ τ v ∈ R := fun v => (hR v).2.1
  have hR₂ : ∀ v ∈ R, τ v ∈ R → τ v = v := fun v => (hR v).2.2
  obtain ⟨l, hl, hl'⟩ := exists_mem_multisets (P := P) (N := k * prev.length)
    (cands := orbitCandidates C) (m := R.val.map (orbitUnit τ key))
    (fun x hx => by
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hx
      rw [orbitUnit]
      split_ifs with hfix
      · exact List.mem_append_left _ (List.mem_map.2 ⟨_, hC v, rfl⟩)
      · refine inr_mem_orbitCandidates (hC _) (hC _) ?_
        have h : C.idxOf (key v) * N + e v ≤ C.idxOf (key (τ v)) * N + e (τ v) :=
          (hR v).1.1 hv
        by_contra hlt
        have h1 : (C.idxOf (key (τ v)) + 1) * N ≤ C.idxOf (key v) * N :=
          Nat.mul_le_mul_right N (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have := (e (τ v)).isLt
        omega)
    (by
      rw [Multiset.card_map]
      exact le_trans (Finset.card_le_univ R) (card_level_le_mul_length hG hk hprev))
    fun l hl => by
      have hsubR : (R.val.map (orbitUnit τ key)) =
          (Finset.univ : Finset {v // v ∈ R}).val.map fun v => orbitUnit τ key v.1 := by
        rw [Finset.univ_eq_attach, Finset.attach_val]
        exact (Multiset.attach_map_val' _ _).symm
      rw [hsubR] at hl
      obtain ⟨la, hnd, hperm⟩ := exists_nodup_perm_map _ hl
      refine hP (la.map Subtype.val) ?_ l ?_
      · refine List.nodup_flatMap.2 ⟨fun v _ => ?_, ?_⟩
        · rw [orbitList]
          split_ifs with hfix
          · simp
          · simp [Ne.symm hfix]
        · refine List.pairwise_map.2 (hnd.imp fun {v w} hvw => ?_)
          intro x hx hx'
          have hx1 : x = v.1 ∨ x = τ v.1 := by
            rw [orbitList] at hx
            split_ifs at hx <;> simp at hx <;> tauto
          have hx2 : x = w.1 ∨ x = τ w.1 := by
            rw [orbitList] at hx'
            split_ifs at hx' <;> simp at hx' <;> tauto
          refine hvw (Subtype.ext ?_)
          rcases hx1 with rfl | rfl <;> rcases hx2 with h2 | h2
          · exact h2
          · exact (hR₂ _ w.2 (h2 ▸ v.2)) ▸ h2
          · exact (hR₂ _ v.2 (h2 ▸ w.2)) ▸ h2
          · rw [← hτ v.1, h2, hτ]
      · rw [List.map_map]; exact hperm
  obtain ⟨os, hos, hnd, hall⟩ := exists_orbit_list hτ hR₁ hR₂ key hl'
  exact ⟨os, isLevelList_map_val hnd hall, hos ▸ hl⟩

end SmallIndexSubfactors.Enumeration
