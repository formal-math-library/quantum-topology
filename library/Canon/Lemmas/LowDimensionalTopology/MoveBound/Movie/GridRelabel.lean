/-
Grid diagrams of movies with the points or the pages renamed.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.GridOf
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.GeneralisedExchange

/-!
# Renamed points and pages

If a second movie has the births and deaths of the first at renamed vertices, or at renamed pages,
then a grid of the first with the columns, or the rows, reordered is a grid of the second.  Where
the new order exchanges two neighbouring blocks of points, each of which is closed under the
events of one interval of time, this is a generalised exchange; where it moves the events on one
side of an interval of points past those on the other, the rows commute.

## Main results

* `LowDimensionalTopology.Movie.GridChart.relabelCols`
* `LowDimensionalTopology.Movie.GridChart.exists_rotateCols`
* `LowDimensionalTopology.Movie.GridChart.exists_exchange`
* `LowDimensionalTopology.Movie.GridChart.exists_relabelRows`
* `LowDimensionalTopology.Movie.GridChart.exists_partitionRows`
-/

open Finset Function Grid Grid.Diagram LowDimensionalTopology.GridMoves

namespace LowDimensionalTopology.Movie

variable {M M' T T' n : ℕ}

/-- The places at which an increasing sequence is below a bound are the first ones. -/
theorem lt_iff_lt_card_filter {o : Fin n → ℕ} (ho : StrictMono o) (d : ℕ) (r : Fin n) :
    o r < d ↔ (r : ℕ) < (univ.filter fun q => o q < d).card :=
  (lt_card_filter_iff (P := fun q => o q < d)
    (fun _ _ hab hb => lt_of_le_of_lt (ho.monotone hab) hb) r).symm

/-- An exchange of two blocks reverses exactly the pairs with one column in each. -/
theorem blockSwap_lt_iff {a b d : ℕ} (h : a ≤ b ∧ b ≤ d ∧ d ≤ n) {i j : Fin n} (hij : i < j) :
    blockSwap a b d h j < blockSwap a b d h i ↔ InBlock a b i ∧ InBlock b d j := by
  rw [Fin.lt_def] at hij
  simp only [blockSwap, InBlock, Equiv.coe_fn_mk, Fin.lt_def]
  split_ifs <;> omega

variable [NeZero T] {G : Diagram n} {m : Movie M T}

namespace GridChart

variable (c : GridChart G m)

include c in
/-- The columns of the points below a bound are the first ones. -/
theorem col_lt_iff (x : ℕ) (i : Fin n) :
    (c.col i : ℕ) < x ↔ (i : ℕ) < #(univ.filter fun j => (c.col j : ℕ) < x) :=
  lt_iff_lt_card_filter (o := fun i => (c.col i : ℕ))
    (Fin.val_strictMono.comp c.strictMono_col) x i

include c in
/-- A column is a vertex. -/
theorem col_mem_linkPts (i : Fin n) : c.col i ∈ m.linkPts := (c.exists_col _).1 ⟨i, rfl⟩

include c in
/-- A changed point of the event of a row is at one of its decorations. -/
theorem mem_changedAt_row {r : Fin n} {p : Fin M} :
    p ∈ m.changedAt (c.row r) ↔ p = c.col (G.O.symm r) ∨ p = c.col (G.X.symm r) := by
  simp [c.changedAt_row]

/-- A grid diagram of a movie whose points are renamed, for a permutation of the columns that sorts
the new names. -/
def relabelCols {m' : Movie M' T} {π : Fin M → Fin M'} (σ : Equiv.Perm (Fin n))
    (hσ : StrictMono fun i => π (c.col (σ.symm i))) (hL : m'.linkPts = m.linkPts.image π)
    (hev : ∀ t, m'.IsBirthAt t ∨ m'.IsDeathAt t ↔ m.IsBirthAt t ∨ m.IsDeathAt t)
    (hch : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → m'.changedAt t = (m.changedAt t).image π) :
    GridChart (GridMoves.relabelCols G σ) m' where
  col i := π (c.col (σ.symm i))
  row := c.row
  start := c.start
  strictMono_col := hσ
  exists_col p := by
    rw [hL, mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, c.col_mem_linkPts _, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, rfl⟩ := (c.exists_col q).2 hq
      exact ⟨σ i, by simp⟩
  strictMono_row := c.strictMono_row
  exists_row t := by rw [hev, c.exists_row]
  col_mem_O i := by
    rw [hch _ ((c.exists_row _).1 ⟨_, rfl⟩)]
    refine mem_image_of_mem π ?_
    simpa [GridMoves.relabelCols, ← Equiv.Perm.inv_def] using c.col_mem_O (σ.symm i)
  col_mem_X i := by
    rw [hch _ ((c.exists_row _).1 ⟨_, rfl⟩)]
    refine mem_image_of_mem π ?_
    simpa [GridMoves.relabelCols, ← Equiv.Perm.inv_def] using c.col_mem_X (σ.symm i)

include c in
/-- **A rotation of the order of the points** costs one cyclic permutation. -/
theorem exists_rotateCols {m' : Movie M' T} {π : Fin M → Fin M'}
    (hinj : Set.InjOn π m.linkPts) (hL : m'.linkPts = m.linkPts.image π)
    (hev : ∀ t, m'.IsBirthAt t ∨ m'.IsDeathAt t ↔ m.IsBirthAt t ∨ m.IsDeathAt t)
    (hch : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → m'.changedAt t = (m.changedAt t).image π)
    {a : ℕ} (hπ : ∀ p ∈ m.linkPts, ∀ q ∈ m.linkPts, p < q → (π q < π p ↔ (p : ℕ) < a ∧ a ≤ q))
    [NeZero n] :
    ∃ G' : Diagram n, G.IsCyclicPermutation G' ∧ ∃ c' : GridChart G' m', c'.start = c.start := by
  set k := #(univ.filter fun i => (c.col i : ℕ) < a) with hk
  have hkn : k ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hiff : ∀ i, (c.col i : ℕ) < a ↔ (i : ℕ) < k :=
    c.col_lt_iff a
  set e : Fin n := ⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩ with he
  have hσ : ∀ i : Fin n, ((i + e : Fin n) : ℕ) =
      if (i : ℕ) + k < n then i + k else i + k - n := fun i => by
    rw [Fin.val_add, he]
    rcases hkn.eq_or_lt with h | h
    · simp [h, Nat.mod_eq_of_lt i.isLt]
    · simp only [Nat.mod_eq_of_lt h]
      split_ifs with hi
      · exact Nat.mod_eq_of_lt hi
      · rw [Nat.mod_eq_sub_mod (not_lt.1 hi), Nat.mod_eq_of_lt]
        omega
  have hmono : StrictMono fun i => π (c.col ((finCycle e).symm.symm i)) := by
    intro i j hij
    simp only [Equiv.symm_symm, finCycle_apply]
    set u := i + e with hu
    set v := j + e with hv
    have hi := hσ i
    have hj := hσ j
    rw [← hu] at hi
    rw [← hv] at hj
    rw [Fin.lt_def] at hij
    have hne : π (c.col u) ≠ π (c.col v) := fun h => by
      have h' := congrArg Fin.val (c.strictMono_col.injective
        (hinj (c.col_mem_linkPts u) (c.col_mem_linkPts v) h))
      split_ifs at hi hj <;> omega
    rcases lt_trichotomy u v with h | h | h
    · refine hne.lt_or_gt.resolve_right fun hlt => ?_
      have := (hπ _ (c.col_mem_linkPts u) _ (c.col_mem_linkPts v) (c.strictMono_col h)).1 hlt
      have h1 := (hiff u).1 this.1
      have h2 := mt (hiff v).2 (not_lt.2 this.2)
      rw [Fin.lt_def] at h
      split_ifs at hi hj <;> omega
    · exact absurd (by rw [h]) hne
    · refine (hπ _ (c.col_mem_linkPts v) _ (c.col_mem_linkPts u) (c.strictMono_col h)).2 ⟨?_, ?_⟩
      · rw [hiff]
        rw [Fin.lt_def] at h
        split_ifs at hi hj <;> omega
      · rw [← not_lt, hiff]
        rw [Fin.lt_def] at h
        split_ifs at hi hj <;> omega
  refine ⟨_, ⟨0, e, ?_, ?_⟩, c.relabelCols (finCycle e).symm hmono hL hev hch, rfl⟩ <;>
    exact Equiv.ext fun i => by simp [GridMoves.relabelCols, ← Equiv.Perm.inv_def]

include c in
/-- **An exchange of two neighbouring blocks of points**, the second closed under the events of the
first `D` pages from `s` on and the first under the later ones, costs one cyclic permutation and
the commutations of a generalised exchange. -/
theorem exists_exchange {m' : Movie M' T} {π : Fin M → Fin M'}
    (hinj : Set.InjOn π m.linkPts) (hL : m'.linkPts = m.linkPts.image π)
    (hev : ∀ t, m'.IsBirthAt t ∨ m'.IsDeathAt t ↔ m.IsBirthAt t ∨ m.IsDeathAt t)
    (hch : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → m'.changedAt t = (m.changedAt t).image π)
    {a b d : ℕ} (habd : a ≤ b ∧ b ≤ d)
    (hπ : ∀ p ∈ m.linkPts, ∀ q ∈ m.linkPts, p < q →
      (π q < π p ↔ InBlock a b p ∧ InBlock b d q))
    (s : ZMod T) (D : ℕ)
    (hfirst : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → (t - s).val < D →
      ∀ p ∈ m.changedAt t, ∀ q ∈ m.changedAt t, InBlock b d p → InBlock b d q)
    (hlast : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → D ≤ (t - s).val →
      ∀ p ∈ m.changedAt t, ∀ q ∈ m.changedAt t, InBlock a b p → InBlock a b q)
    [NeZero n] :
    ∃ G₁ G' : Diagram n, G.IsCyclicPermutation G₁ ∧ CommutesWithin (3 * (n * n / 4)) G₁ G' ∧
      ∃ c' : GridChart G' m', c'.start = s := by
  obtain ⟨G₁, hG₁, c₁, hs₁, -⟩ := c.exists_rotate s
  set cut : ℕ → ℕ := fun x => #(univ.filter fun i => (c₁.col i : ℕ) < x) with hcut
  have hiff : ∀ x i, (c₁.col i : ℕ) < x ↔ (i : ℕ) < cut x := c₁.col_lt_iff
  have hblock : ∀ x y i, InBlock x y (c₁.col i) ↔ InBlock (cut x) (cut y) i := fun x y i => by
    simp only [InBlock, ← not_lt, hiff]
  have hle : ∀ x y, x ≤ y → cut x ≤ cut y := fun x y hxy =>
    card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      omega
  have h : cut a ≤ cut b ∧ cut b ≤ cut d ∧ cut d ≤ n :=
    ⟨hle _ _ habd.1, hle _ _ habd.2, (card_le_univ _).trans_eq (Fintype.card_fin n)⟩
  set l := #(univ.filter fun r => (c₁.row r - c₁.start).val < D) with hl
  have hlevel : ∀ r, (c₁.row r - c₁.start).val < D ↔ (r : ℕ) < l :=
    lt_iff_lt_card_filter c₁.strictMono_row D
  have hexch : IsExchangeable G₁ (cut a) (cut b) (cut d) l := fun r => by
    have hev' := (c₁.exists_row (c₁.row r)).1 ⟨r, rfl⟩
    have hO : c₁.col (G₁.O.symm r) ∈ m.changedAt (c₁.row r) := c₁.mem_changedAt_row.2 (.inl rfl)
    have hX : c₁.col (G₁.X.symm r) ∈ m.changedAt (c₁.row r) := c₁.mem_changedAt_row.2 (.inr rfl)
    simp only [← hblock]
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · have hD := (hlevel r).2 hr
      rw [hs₁] at hD
      exact ⟨hfirst _ hev' hD _ hO _ hX, hfirst _ hev' hD _ hX _ hO⟩
    · have hD := mt (hlevel r).1 (not_lt.2 hr)
      rw [hs₁, not_lt] at hD
      exact ⟨hlast _ hev' hD _ hO _ hX, hlast _ hev' hD _ hX _ hO⟩
  refine ⟨G₁, _, hG₁, commutesWithin_exchangeBlocks h hexch,
    c₁.relabelCols (blockSwap (cut a) (cut b) (cut d) h) ?_ hL hev hch, hs₁⟩
  intro i j hij
  simp only
  set σ := blockSwap (cut a) (cut b) (cut d) h
  obtain ⟨u, rfl⟩ := σ.surjective i
  obtain ⟨v, rfl⟩ := σ.surjective j
  simp only [Equiv.symm_apply_apply]
  have hne : π (c₁.col u) ≠ π (c₁.col v) := fun e => hij.ne (congrArg σ
    (c₁.strictMono_col.injective (hinj (c₁.col_mem_linkPts u) (c₁.col_mem_linkPts v) e)))
  rcases lt_trichotomy u v with huv | huv | huv
  · refine hne.lt_or_gt.resolve_right fun hlt => ?_
    have := (hπ _ (c₁.col_mem_linkPts u) _ (c₁.col_mem_linkPts v) (c₁.strictMono_col huv)).1 hlt
    rw [hblock, hblock] at this
    exact lt_asymm hij ((blockSwap_lt_iff h huv).2 this)
  · exact absurd (by rw [huv]) hne
  · refine (hπ _ (c₁.col_mem_linkPts v) _ (c₁.col_mem_linkPts u) (c₁.strictMono_col huv)).2 ?_
    rw [hblock, hblock]
    exact (blockSwap_lt_iff h huv).1 hij

variable [NeZero T']

/-- A grid diagram of a movie whose pages are renamed, for a permutation of the rows that sorts
the new names from the new first page on. -/
def relabelRows {m' : Movie M T'} {ρ : ZMod T → ZMod T'} (s' : ZMod T') (τ : Equiv.Perm (Fin n))
    (hτ : StrictMono fun r => (ρ (c.row (τ.symm r)) - s').val) (hL : m'.linkPts = m.linkPts)
    (hev : ∀ t', m'.IsBirthAt t' ∨ m'.IsDeathAt t' ↔
      ∃ t, (m.IsBirthAt t ∨ m.IsDeathAt t) ∧ ρ t = t')
    (hch : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → m'.changedAt (ρ t) = m.changedAt t) :
    GridChart (GridMoves.relabelRows G τ) m' where
  col := c.col
  row r := ρ (c.row (τ.symm r))
  start := s'
  strictMono_col := c.strictMono_col
  exists_col p := by rw [hL, c.exists_col]
  strictMono_row := hτ
  exists_row t' := by
    rw [hev]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨_, (c.exists_row _).1 ⟨_, rfl⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨r, rfl⟩ := (c.exists_row t).2 ht
      exact ⟨τ r, by simp⟩
  col_mem_O i := by
    rw [hch _ ((c.exists_row _).1 ⟨_, rfl⟩)]
    simpa [GridMoves.relabelRows] using c.col_mem_O i
  col_mem_X i := by
    rw [hch _ ((c.exists_row _).1 ⟨_, rfl⟩)]
    simpa [GridMoves.relabelRows] using c.col_mem_X i

/-- **Renamed pages.** Some reordering of the rows gives a grid of the movie with the renamed
events. -/
theorem exists_relabelRows {m' : Movie M T'} {ρ : ZMod T → ZMod T'}
    (hρ : Set.InjOn ρ {t | m.IsBirthAt t ∨ m.IsDeathAt t}) (hL : m'.linkPts = m.linkPts)
    (hev : ∀ t', m'.IsBirthAt t' ∨ m'.IsDeathAt t' ↔
      ∃ t, (m.IsBirthAt t ∨ m.IsDeathAt t) ∧ ρ t = t')
    (hch : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → m'.changedAt (ρ t) = m.changedAt t)
    (s' : ZMod T') :
    ∃ (τ : Equiv.Perm (Fin n)) (c' : GridChart (GridMoves.relabelRows G τ) m'),
      c'.start = s' ∧ c'.col = c.col ∧ ∀ r, c'.row (τ r) = ρ (c.row r) := by
  set f : Fin n → ℕ := fun r => (ρ (c.row r) - s').val with hf
  have hmono : StrictMono fun r => (ρ (c.row (Tuple.sort f r)) - s').val := by
    refine (Tuple.monotone_sort f).strictMono_of_injective fun i j h => ?_
    exact (Tuple.sort f).injective (c.row_injective (hρ ((c.exists_row _).1 ⟨_, rfl⟩)
      ((c.exists_row _).1 ⟨_, rfl⟩) (sub_left_injective (ZMod.val_injective T' h))))
  exact ⟨(Tuple.sort f).symm, c.relabelRows s' _ (by simpa using hmono) hL hev hch, rfl, rfl,
    fun r => by simp [GridChart.relabelRows]⟩

include c in
/-- **Events on the two sides of an interval of points pass one another**, at the cost of one
cyclic permutation and at most a quarter of the square of the grid number of commutations. -/
theorem exists_partitionRows {m' : Movie M T'} {ρ : ZMod T → ZMod T'}
    (hρ : Set.InjOn ρ {t | m.IsBirthAt t ∨ m.IsDeathAt t}) (hL : m'.linkPts = m.linkPts)
    (hev : ∀ t', m'.IsBirthAt t' ∨ m'.IsDeathAt t' ↔
      ∃ t, (m.IsBirthAt t ∨ m.IsDeathAt t) ∧ ρ t = t')
    (hch : ∀ t, m.IsBirthAt t ∨ m.IsDeathAt t → m'.changedAt (ρ t) = m.changedAt t)
    (s : ZMod T) (s' : ZMod T') {a b : ℕ} {side : Prop}
    (hrev : ∀ t t', m.IsBirthAt t ∨ m.IsDeathAt t → m.IsBirthAt t' ∨ m.IsDeathAt t' →
      (t - s).val < (t' - s).val → (ρ t' - s').val < (ρ t - s').val →
      (∀ p ∈ m.changedAt t, InBlock a b p ↔ side) ∧ ∀ q ∈ m.changedAt t', InBlock a b q ↔ ¬side)
    [NeZero n] :
    ∃ G₁ G' : Diagram n, G.IsCyclicPermutation G₁ ∧ CommutesWithin (n * n / 4) G₁ G' ∧
      ∃ c' : GridChart G' m', c'.start = s' := by
  classical
  obtain ⟨G₁, hG₁, c₁, hs₁, -⟩ := c.exists_rotate s
  obtain ⟨τ, c', hs', -, hrow⟩ := c₁.exists_relabelRows hρ hL hev hch s'
  have key : ∀ r r', r < r' → τ r' < τ r →
      (∀ p ∈ m.changedAt (c₁.row r), InBlock a b p ↔ side) ∧
        ∀ q ∈ m.changedAt (c₁.row r'), InBlock a b q ↔ ¬side := fun r r' h h' => by
    refine hrev _ _ ((c₁.exists_row _).1 ⟨_, rfl⟩) ((c₁.exists_row _).1 ⟨_, rfl⟩) ?_ ?_
    · simpa [hs₁] using c₁.strictMono_row h
    · simpa [hrow, hs'] using c'.strictMono_row h'
  refine ⟨G₁, _, hG₁, (commutesWithin_relabelRows G₁ τ fun r r' h h' => ?_).mono ?_, c', hs'⟩
  · obtain ⟨hr, hr'⟩ := key r r' h h'
    have hne : ∀ u, G₁.O.symm u ≠ G₁.X.symm u := fun u e => c₁.col_ne u (congrArg c₁.col e)
    set x := #(univ.filter fun i => (c₁.col i : ℕ) < a)
    set y := #(univ.filter fun i => (c₁.col i : ℕ) < b)
    have hblock : ∀ i, InBlock a b (c₁.col i) ↔ InBlock x y i := fun i => by
      simp only [InBlock, ← not_lt]
      rw [c₁.col_lt_iff a i, c₁.col_lt_iff b i]
    have e1 := (hblock _).symm.trans (hr _ (c₁.mem_changedAt_row.2 (.inl rfl)))
    have e2 := (hblock _).symm.trans (hr _ (c₁.mem_changedAt_row.2 (.inr rfl)))
    have e3 := (hblock _).symm.trans (hr' _ (c₁.mem_changedAt_row.2 (.inl rfl)))
    have e4 := (hblock _).symm.trans (hr' _ (c₁.mem_changedAt_row.2 (.inr rfl)))
    by_cases hside : side
    · exact (onOneArc_of_block (e1.2 hside) (e2.2 hside) (fun h => e3.1 h hside)
        (fun h => e4.1 h hside) (hne r) (hne r')).1
    · exact (onOneArc_of_block (e3.2 hside) (e4.2 hside) (mt e1.1 hside) (mt e2.1 hside)
        (hne r') (hne r)).2
  · refine card_le_quarter_sq
      (univ.filter fun r => InBlock a b (c₁.col (G₁.O.symm r)) ↔ side) ?_
    rintro ⟨r, r'⟩ hp
    simp only [reversals, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hr, hr'⟩ := key r r' hp.1 hp.2
    simp only [mem_product, mem_compl, mem_filter, mem_univ, true_and]
    refine ⟨hr _ (c₁.mem_changedAt_row.2 (.inl rfl)), fun h => ?_⟩
    have := hr' _ (c₁.mem_changedAt_row.2 (.inl rfl))
    tauto

end GridChart

end LowDimensionalTopology.Movie
