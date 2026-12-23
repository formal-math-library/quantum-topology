/-
The residues of the beta-numbers of an alcove diagram, and the separation of alcove diagrams by
the residues of the cells that can be added to them.
-/
import Canon.Lemmas.Young.Alcove
import Canon.Lemmas.Young.Covers
import Mathlib.Order.Fin.Basic

/-!
# Residues of alcove diagrams

For a Young diagram `μ` with at most `n` rows the numbers `β_i = μ_i + (n - 1 - i)`, `i < n`,
are strictly decreasing. If `μ` is an alcove diagram of level `K` they lie in a window of length
`n + K - 1`, so their residues modulo `l = n + K` form a set `B(μ)` of `n` elements of `ℤ/l`.
Adding a cell in the row `i` replaces `β_i` by `β_i + 1`; the content of the cell is
`β_i - (n - 1)`; and the new diagram is again an alcove diagram exactly when the residue of
`β_i + 1` is not in `B(μ)`.

* `YoungDiagram.beta`, `YoungDiagram.betaSet`: the numbers `β_i` and the set `B(μ)`.
* `YoungDiagram.IsAlcove.eq_of_betaSet_eq`: two alcove diagrams with the same number of cells
  and the same set `B` are equal.
* `YoungDiagram.IsAlcove.isAlcove_iff_notMem_betaSet`: the criterion for adding a cell.
* `YoungDiagram.eq_of_rel_of_isAlcove`: **separation**. A relation between alcove diagrams with
  the same number of cells, such that every way of adding a cell to the first diagram inside
  the alcove is matched by a way of adding a cell of the same content modulo `n + K` to the
  second, with related results, relates only equal diagrams.
-/

namespace YoungDiagram

variable {n K : ℕ} {μ ν : YoungDiagram} {x : ℕ × ℕ}

/-- The number `β_i = μ_i + (n - 1 - i)` of the row of index `i` of a diagram, for `n` rows. -/
def beta (n : ℕ) (μ : YoungDiagram) (i : ℕ) : ℕ :=
  μ.rowLen i + (n - 1 - i)

/-- The numbers `β_i`, `i < n`, are strictly decreasing. -/
theorem beta_lt_beta (μ : YoungDiagram) {i j : ℕ} (hij : i < j) (hj : j < n) :
    beta n μ j < beta n μ i := by
  have := μ.rowLen_anti i j hij.le
  unfold beta
  omega

/-- The numbers `β_i`, `i < n`, of an alcove diagram lie in a window of length `n + K - 1`. -/
theorem IsAlcove.beta_le (h : IsAlcove n K μ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    beta n μ i + 1 ≤ beta n μ j + (n + K) := by
  have h1 := μ.rowLen_le_rowLen_zero i
  have h2 := μ.rowLen_anti j (n - 1) (by omega)
  have h3 := h.2
  unfold beta
  omega

/-- Two natural numbers in a window of length less than `l` with the same residue modulo `l`
are equal. -/
theorem eq_of_natCast_zmod_eq {l a b : ℕ} (hab : a ≤ b) (h : b < a + l)
    (hc : (a : ZMod l) = (b : ZMod l)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hab] at hc
  by_contra hne
  have := Nat.le_of_dvd (by omega) hc
  omega

/-- The numbers `β_i`, `i < n`, of an alcove diagram have different residues modulo `n + K`. -/
theorem IsAlcove.eq_of_beta_cast_eq (h : IsAlcove n K μ) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hc : (beta n μ i : ZMod (n + K)) = (beta n μ j : ZMod (n + K))) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have h1 := μ.beta_lt_beta hlt hj
    have h2 := h.beta_le hi hj
    exact absurd (eq_of_natCast_zmod_eq h1.le (by omega) hc.symm) h1.ne
  · exact heq
  · have h1 := μ.beta_lt_beta hgt hi
    have h2 := h.beta_le hj hi
    exact absurd (eq_of_natCast_zmod_eq h1.le (by omega) hc) h1.ne

/-- The set of the residues modulo `l` of the numbers `β_i`, `i < n`. -/
def betaSet (n l : ℕ) (μ : YoungDiagram) : Finset (ZMod l) :=
  (Finset.range n).image fun i => (beta n μ i : ZMod l)

/-- A residue `s` lies in `betaSet n l μ` exactly when it is the residue modulo `l` of a number
`beta n μ i` with `i < n`. -/
theorem mem_betaSet {l : ℕ} {s : ZMod l} :
    s ∈ betaSet n l μ ↔ ∃ i, i < n ∧ (beta n μ i : ZMod l) = s := by
  simp only [betaSet, Finset.mem_image, Finset.mem_range]

/-- The set `B(μ)` of an alcove diagram has `n` elements. -/
theorem IsAlcove.card_betaSet (h : IsAlcove n K μ) : (betaSet n (n + K) μ).card = n := by
  rw [betaSet, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hc
  exact h.eq_of_beta_cast_eq (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hc

/-- The lengths of the first `n` rows of a diagram with at most `n` rows add up to its number
of cells. -/
theorem sum_rowLen (hμ : μ.colLen 0 ≤ n) : ∑ i ∈ Finset.range n, μ.rowLen i = μ.card := by
  have h : (μ.cells : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.range n) := by
    intro c hc
    have h1 : (c.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) ((mem_cells _).1 hc)
    rw [mem_iff_lt_colLen] at h1
    exact Finset.mem_coe.2 (Finset.mem_range.2 (lt_of_lt_of_le h1 hμ))
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise h]
  exact Finset.sum_congr rfl fun i _ => μ.rowLen_eq_card

/-- For a diagram with at most `n` rows, the numbers `beta n μ i`, `i < n`, add up to the number of
cells of `μ` plus the sum of the numbers `n - 1 - i`. -/
theorem sum_beta (hμ : μ.colLen 0 ≤ n) :
    ∑ i ∈ Finset.range n, beta n μ i = μ.card + ∑ i ∈ Finset.range n, (n - 1 - i) := by
  unfold beta
  rw [Finset.sum_add_distrib, sum_rowLen hμ]

/-- Two alcove diagrams with the same number of cells and the same residues of the numbers
`β_i`, the last number of the first being at most that of the second, have the same numbers
`β_i`. -/
theorem IsAlcove.beta_eq_of_betaSet_eq (hμ : IsAlcove n K μ) (hν : IsAlcove n K ν)
    (hc : μ.card = ν.card) (hB : betaSet n (n + K) μ = betaSet n (n + K) ν)
    (hle : beta n μ (n - 1) ≤ beta n ν (n - 1)) {i : ℕ} (hi : i < n) :
    beta n μ i = beta n ν i := by
  -- every number of `μ` has its residue among the numbers of `ν`, at a larger number
  have hex : ∀ i : Fin n, ∃ j : Fin n,
      (beta n ν j : ZMod (n + K)) = (beta n μ i : ZMod (n + K)) := by
    intro i
    have h1 : (beta n μ i : ZMod (n + K)) ∈ betaSet n (n + K) ν := by
      rw [← hB]
      exact mem_betaSet.2 ⟨i, i.isLt, rfl⟩
    obtain ⟨j, hj, hj'⟩ := mem_betaSet.1 h1
    exact ⟨⟨j, hj⟩, hj'⟩
  choose σ hσ using hex
  have hge : ∀ i : Fin n, beta n μ i ≤ beta n ν (σ i) := by
    intro i
    by_contra hlt
    have h1 := hμ.beta_le i.isLt (show n - 1 < n by have := i.isLt; omega)
    have h2 : beta n ν (n - 1) ≤ beta n ν (σ i) := by
      rcases Nat.lt_or_ge (σ i).val (n - 1) with h3 | h3
      · exact (ν.beta_lt_beta h3 (by have := i.isLt; omega)).le
      · have h4 : ((σ i : Fin n) : ℕ) = n - 1 := by have := (σ i).isLt; omega
        rw [h4]
    exact hlt (eq_of_natCast_zmod_eq (by omega) (by omega) (hσ i)).ge
  have hinj : Function.Injective σ := by
    intro i i' h
    have h1 : (beta n μ i : ZMod (n + K)) = (beta n μ i' : ZMod (n + K)) := by
      rw [← hσ i, ← hσ i', h]
    exact Fin.ext (hμ.eq_of_beta_cast_eq i.isLt i'.isLt h1)
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.1 hinj
  have hsum : ∑ i : Fin n, beta n μ i = ∑ i : Fin n, beta n ν (σ i) := by
    rw [Function.Bijective.sum_comp hbij (fun j => beta n ν j), Fin.sum_univ_eq_sum_range
      (fun i => beta n μ i), Fin.sum_univ_eq_sum_range (fun i => beta n ν i), sum_beta hμ.1,
      sum_beta hν.1, hc]
  have heq : ∀ i : Fin n, beta n μ i = beta n ν (σ i) := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => hge i).1 hsum i (Finset.mem_univ i)
  -- `σ` is increasing, hence the identity
  have hmono : StrictMono σ := by
    intro i i' hii'
    by_contra hnot
    have h1 := μ.beta_lt_beta (show i.val < i'.val from hii') i'.isLt
    rw [heq i, heq i'] at h1
    rcases (not_lt.1 hnot).lt_or_eq with h2 | h2
    · have := ν.beta_lt_beta (show (σ i').val < (σ i).val from h2) (σ i).isLt
      omega
    · rw [h2] at h1
      exact lt_irrefl _ h1
  have hid : ∀ i : Fin n, (σ i : ℕ) = i := fun i =>
    Fin.coe_orderIso_apply (hmono.orderIsoOfSurjective σ hbij.2) i
  have := heq ⟨i, hi⟩
  rw [hid ⟨i, hi⟩] at this
  exact this

/-- Two alcove diagrams with the same number of cells and the same set `B` are equal. -/
theorem IsAlcove.eq_of_betaSet_eq (hμ : IsAlcove n K μ) (hν : IsAlcove n K ν)
    (hc : μ.card = ν.card) (hB : betaSet n (n + K) μ = betaSet n (n + K) ν) : μ = ν := by
  have hrow : ∀ i, μ.rowLen i = ν.rowLen i := by
    intro i
    rcases Nat.lt_or_ge i n with hi | hi
    · have h1 : beta n μ i = beta n ν i := by
        rcases le_total (beta n μ (n - 1)) (beta n ν (n - 1)) with hle | hle
        · exact hμ.beta_eq_of_betaSet_eq hν hc hB hle hi
        · exact (hν.beta_eq_of_betaSet_eq hμ hc.symm hB.symm hle hi).symm
      unfold beta at h1
      omega
    · rw [hμ.rowLen_eq_zero hi, hν.rowLen_eq_zero hi]
  refine YoungDiagram.ext (Finset.ext fun c => ?_)
  rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, hrow]

/-- The numbers `β_i` of a diagram with one cell more: that of the row of the new cell grows by
one. -/
theorem beta_of_cells_eq_insert (hx : μ.IsAddable x) (hν : ν.cells = insert x μ.cells)
    (i : ℕ) : beta n ν i = if i = x.1 then beta n μ i + 1 else beta n μ i := by
  unfold beta
  rw [rowLen_of_cells_eq_insert hx hν i]
  split_ifs <;> omega

/-- The content of an addable cell in the first `n` rows is the number `β` of its row minus
`n - 1`. -/
theorem IsAddable.content_eq (hx : μ.IsAddable x) (hxn : x.1 < n) :
    (x.2 : ℤ) - x.1 = (beta n μ x.1 : ℤ) - ((n - 1 : ℕ) : ℤ) := by
  rw [hx.snd_eq]
  unfold beta
  omega

/-- The set `B` of a diagram with one cell more than an alcove diagram: the residue of the
number `β` of the row of the new cell is replaced by the next residue. -/
theorem IsAlcove.betaSet_of_cells_eq_insert (h : IsAlcove n K μ) (hx : μ.IsAddable x)
    (hxn : x.1 < n) (hν : ν.cells = insert x μ.cells) :
    betaSet n (n + K) ν = insert ((beta n μ x.1 + 1 : ℕ) : ZMod (n + K))
      ((betaSet n (n + K) μ).erase (beta n μ x.1 : ZMod (n + K))) := by
  ext s
  rw [Finset.mem_insert, Finset.mem_erase, mem_betaSet, mem_betaSet]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [beta_of_cells_eq_insert hx hν i]
    by_cases hix : i = x.1
    · rw [if_pos hix, hix]
      exact Or.inl rfl
    · rw [if_neg hix]
      exact Or.inr ⟨fun hc => hix (h.eq_of_beta_cast_eq hi hxn hc), i, hi, rfl⟩
  · rintro (rfl | ⟨hne, i, hi, rfl⟩)
    · refine ⟨x.1, hxn, ?_⟩
      rw [beta_of_cells_eq_insert hx hν x.1, if_pos rfl]
    · refine ⟨i, hi, ?_⟩
      rw [beta_of_cells_eq_insert hx hν i, if_neg]
      rintro rfl
      exact hne rfl

/-- **The criterion for adding a cell.** A diagram with one cell more than an alcove diagram,
the new cell in the first `n ≥ 2` rows, is an alcove diagram exactly when the residue of
`β + 1`, for the number `β` of the row of the new cell, is not the residue of one of the
numbers `β_i`. -/
theorem IsAlcove.isAlcove_iff_notMem_betaSet (hn : 2 ≤ n) (h : IsAlcove n K μ)
    (hx : μ.IsAddable x) (hxn : x.1 < n) (hν : ν.cells = insert x μ.cells) :
    IsAlcove n K ν ↔
      ((beta n μ x.1 + 1 : ℕ) : ZMod (n + K)) ∉ betaSet n (n + K) μ := by
  rw [isAlcove_iff_of_cells_eq_insert hn h hx hν, mem_betaSet]
  constructor
  · rintro ⟨-, h0⟩ ⟨j, hj, hc⟩
    rcases Nat.lt_or_ge x.1 j with hlt | hge
    · -- the number of a lower row is smaller
      have h1 := μ.beta_lt_beta hlt hj
      have h2 := h.beta_le hxn hj
      have h3 : beta n μ x.1 + 1 < beta n μ j + (n + K) := by
        rcases Nat.eq_zero_or_pos x.1 with hx0 | hx0
        · have h4 := h0 hx0
          have h5 := μ.rowLen_anti j (n - 1) (by omega)
          unfold beta
          rw [hx0]
          omega
        · have h4 := μ.beta_lt_beta (show x.1 - 1 < x.1 by omega) hxn
          have h5 := h.beta_le (show x.1 - 1 < n by omega) hj
          omega
      have h6 : beta n μ j = beta n μ x.1 + 1 := eq_of_natCast_zmod_eq (by omega) h3 hc
      omega
    · rcases hge.lt_or_eq with hlt | heq
      · -- the number of a higher row is larger than `β + 1`
        have h1 : beta n μ x.1 + 1 < beta n μ j := by
          have h2 := hx.rowLen_lt_of_lt hlt
          unfold beta
          omega
        have h2 := h.beta_le hj hxn
        exact absurd (eq_of_natCast_zmod_eq h1.le (by omega) hc.symm) h1.ne
      · rw [heq] at hc
        have h6 : beta n μ x.1 = beta n μ x.1 + 1 :=
          eq_of_natCast_zmod_eq (Nat.le_succ _) (by omega) hc
        omega
  · intro hnot
    refine ⟨hxn, fun hx0 => ?_⟩
    by_contra hge
    apply hnot
    refine ⟨n - 1, by omega, ?_⟩
    have h1 : beta n μ x.1 + 1 = beta n μ (n - 1) + (n + K) := by
      have := h.2
      unfold beta
      rw [hx0]
      omega
    rw [h1, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The cell at the end of a row of index `i < n` can be added when the residue of `β_i + 1`
is not the residue of one of the numbers `β_j`. -/
theorem isAddable_of_notMem_betaSet {l i : ℕ} (hi : i < n)
    (h : ((beta n μ i + 1 : ℕ) : ZMod l) ∉ betaSet n l μ) : μ.IsAddable (i, μ.rowLen i) := by
  refine ⟨fun hm => lt_irrefl _ (mem_iff_lt_rowLen.1 hm), ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact Or.inl h0
    · right
      rw [mem_iff_lt_rowLen]
      by_contra hge
      apply h
      refine mem_betaSet.2 ⟨i - 1, by omega, ?_⟩
      have h1 := μ.rowLen_anti (i - 1) i (Nat.sub_le _ _)
      have h2 : beta n μ (i - 1) = beta n μ i + 1 := by
        unfold beta
        simp only at hge
        omega
      rw [h2]
  · rcases Nat.eq_zero_or_pos (μ.rowLen i) with h0 | h0
    · exact Or.inl h0
    · right
      rw [mem_iff_lt_rowLen]
      simp only
      omega

/-- **Separation of alcove diagrams.** Let `R` be a relation between Young diagrams such that
related diagrams have the same number of cells and, whenever `μ` and `μ'` are related and `ν`
is an alcove diagram with one cell more than `μ`, there is an alcove diagram `ν'` with one cell
more than `μ'`, related to `ν`, whose new cell has the content of the new cell of `ν` modulo
`n + K`. Then two related alcove diagrams are equal. -/
theorem eq_of_rel_of_isAlcove (hn : 2 ≤ n) (R : YoungDiagram → YoungDiagram → Prop)
    (hcard : ∀ {μ μ' : YoungDiagram}, R μ μ' → μ.card = μ'.card)
    (hstep : ∀ {μ μ' : YoungDiagram}, R μ μ' → ∀ ν : YoungDiagram, μ ⋖ ν → IsAlcove n K ν →
      ∃ ν' : YoungDiagram, μ' ⋖ ν' ∧ IsAlcove n K ν' ∧ R ν ν' ∧
        ∀ x ∈ ν, x ∉ μ → ∀ x' ∈ ν', x' ∉ μ' →
          ((((x.2 : ℤ) - x.1 : ℤ)) : ZMod (n + K)) = ((((x'.2 : ℤ) - x'.1 : ℤ)) : ZMod (n + K)))
    {μ μ' : YoungDiagram} (hμ : IsAlcove n K μ) (hμ' : IsAlcove n K μ') (h : R μ μ') :
    μ = μ' := by
  have hone : (1 : ZMod (n + K)) ≠ 0 := by
    have : Fact (1 < n + K) := ⟨by omega⟩
    exact one_ne_zero
  -- adding the cell of a row whose number can move: the same residue moves in both diagrams
  have hop : ∀ (μ μ' : YoungDiagram), IsAlcove n K μ → IsAlcove n K μ' → R μ μ' →
      ∀ i, i < n → ((beta n μ i + 1 : ℕ) : ZMod (n + K)) ∉ betaSet n (n + K) μ →
      (beta n μ i : ZMod (n + K)) ∈ betaSet n (n + K) μ' ∧
      ∃ ν ν' : YoungDiagram, IsAlcove n K ν ∧ IsAlcove n K ν' ∧ R ν ν' ∧
        betaSet n (n + K) ν = insert ((beta n μ i + 1 : ℕ) : ZMod (n + K))
          ((betaSet n (n + K) μ).erase (beta n μ i : ZMod (n + K))) ∧
        betaSet n (n + K) ν' = insert ((beta n μ i + 1 : ℕ) : ZMod (n + K))
          ((betaSet n (n + K) μ').erase (beta n μ i : ZMod (n + K))) := by
    intro μ μ' hμ hμ' hR i hi hend
    have hx := isAddable_of_notMem_betaSet hi hend
    have hxμ : ((i, μ.rowLen i) : ℕ × ℕ) ∉ μ := hx.1
    set ν := μ.insertCell (i, μ.rowLen i) hx.2.1 hx.2.2 with hνdef
    have hν : ν.cells = insert (i, μ.rowLen i) μ.cells := rfl
    have hcov : μ ⋖ ν := covBy_iff.2 ⟨cells_subset_iff.1 (hν ▸ Finset.subset_insert _ _), by
      change ν.cells.card = μ.cells.card + 1
      rw [hν, Finset.card_insert_of_notMem (fun hm => hxμ ((mem_cells _).1 hm))]⟩
    have hνal : IsAlcove n K ν := (hμ.isAlcove_iff_notMem_betaSet hn hx hi hν).2 hend
    obtain ⟨ν', hcov', hν'al, hRν, hres⟩ := hstep hR ν hcov hνal
    obtain ⟨x', hx'μ', hν', hu, hl⟩ :=
      exists_cell_of_le_of_card (covBy_iff.1 hcov').1 (covBy_iff.1 hcov').2
    have hx' : μ'.IsAddable x' := ⟨hx'μ', hu, hl⟩
    have hx'ν' : x' ∈ ν' := (mem_cells _).1 (hν' ▸ Finset.mem_insert_self x' μ'.cells)
    have hx'n : x'.1 < n := hν'al.fst_lt hx'ν'
    have hr := hres (i, μ.rowLen i) ((mem_cells _).1 (hν ▸ Finset.mem_insert_self _ _)) hxμ
      x' hx'ν' hx'μ'
    rw [hx.content_eq hi, hx'.content_eq hx'n] at hr
    have hr' : (beta n μ i : ZMod (n + K)) = (beta n μ' x'.1 : ZMod (n + K)) := by
      have := congrArg (fun t => t + (((n - 1 : ℕ) : ℤ) : ZMod (n + K))) hr
      simpa using this
    refine ⟨mem_betaSet.2 ⟨x'.1, hx'n, hr'.symm⟩, ν, ν', hνal, hν'al, hRν,
      hμ.betaSet_of_cells_eq_insert hx hi hν, ?_⟩
    rw [hμ'.betaSet_of_cells_eq_insert hx' hx'n hν', Nat.cast_add, Nat.cast_add, hr']
  -- a run of residues of `μ` starting at a residue that `μ'` lacks cannot end
  have key : ∀ (k : ℕ) (μ μ' : YoungDiagram), IsAlcove n K μ → IsAlcove n K μ' → R μ μ' →
      ∀ s : ZMod (n + K), s ∉ betaSet n (n + K) μ' →
        (∀ j : ℕ, j ≤ k → s + (j : ZMod (n + K)) ∈ betaSet n (n + K) μ) →
        s + ((k + 1 : ℕ) : ZMod (n + K)) ∉ betaSet n (n + K) μ → False := by
    intro k
    induction k with
    | zero =>
      intro μ μ' hμ hμ' hR s hs hrun hend
      have h0 := hrun 0 le_rfl
      rw [Nat.cast_zero, add_zero] at h0
      obtain ⟨i, hi, rfl⟩ := mem_betaSet.1 h0
      have hend' : ((beta n μ i + 1 : ℕ) : ZMod (n + K)) ∉ betaSet n (n + K) μ := by
        rw [Nat.cast_add]
        exact hend
      exact hs (hop μ μ' hμ hμ' hR i hi hend').1
    | succ k ih =>
      intro μ μ' hμ hμ' hR s hs hrun hend
      have h0 := hrun 0 (Nat.zero_le _)
      rw [Nat.cast_zero, add_zero] at h0
      obtain ⟨i, hi, hbi⟩ := mem_betaSet.1 (hrun (k + 1) le_rfl)
      have hend' : ((beta n μ i + 1 : ℕ) : ZMod (n + K)) ∉ betaSet n (n + K) μ := by
        rw [Nat.cast_add, hbi]
        have : s + ((k + 1 + 1 : ℕ) : ZMod (n + K)) =
            s + ((k + 1 : ℕ) : ZMod (n + K)) + ((1 : ℕ) : ZMod (n + K)) := by
          push_cast
          ring
        rw [← this]
        exact hend
      obtain ⟨-, ν, ν', hνal, hν'al, hRν, hBν, hBν'⟩ := hop μ μ' hμ hμ' hR i hi hend'
      have hlast : ((beta n μ i + 1 : ℕ) : ZMod (n + K)) =
          s + ((k + 1 + 1 : ℕ) : ZMod (n + K)) := by
        rw [Nat.cast_add, hbi]
        push_cast
        ring
      rw [hlast, hbi] at hBν hBν'
      refine ih ν ν' hνal hν'al hRν s ?_ ?_ ?_
      · rw [hBν', Finset.mem_insert, Finset.mem_erase]
        rintro (h1 | h1)
        · exact hend (h1 ▸ h0)
        · exact hs h1.2
      · intro j hj
        rw [hBν, Finset.mem_insert, Finset.mem_erase]
        refine Or.inr ⟨fun h1 => hend ?_, hrun j (by omega)⟩
        have h2 : s + ((k + 1 + 1 : ℕ) : ZMod (n + K)) = s + ((j + 1 : ℕ) : ZMod (n + K)) := by
          have h3 : s + ((j + 1 : ℕ) : ZMod (n + K)) = s + (j : ZMod (n + K)) + 1 := by
            push_cast
            ring
          rw [h3, h1]
          push_cast
          ring
        rw [h2]
        exact hrun (j + 1) (by omega)
      · rw [hBν, Finset.mem_insert, Finset.mem_erase]
        rintro (h1 | h1)
        · apply hone
          have h2 : s + ((k + 1 + 1 : ℕ) : ZMod (n + K)) =
              s + ((k + 1 : ℕ) : ZMod (n + K)) + 1 := by
            push_cast
            ring
          rw [h2] at h1
          exact (add_eq_left.1 h1.symm)
        · exact h1.1 rfl
  -- hence the residues of `μ` are residues of `μ'`
  have hsub : betaSet n (n + K) μ ⊆ betaSet n (n + K) μ' := by
    intro s hs
    by_contra hs'
    have : NeZero (n + K) := ⟨by omega⟩
    have hex : ∃ d : ℕ, s + ((d + 1 : ℕ) : ZMod (n + K)) ∉ betaSet n (n + K) μ := by
      by_contra hall
      have hall' : ∀ d : ℕ, s + ((d + 1 : ℕ) : ZMod (n + K)) ∈ betaSet n (n + K) μ :=
        fun d => by_contra fun hd => hall ⟨d, hd⟩
      have huniv : betaSet n (n + K) μ = Finset.univ := by
        refine Finset.eq_univ_of_forall fun t => ?_
        have ht : t = s + (((t - s).val : ℕ) : ZMod (n + K)) := by
          rw [ZMod.natCast_zmod_val]
          ring
        rcases Nat.eq_zero_or_pos (t - s).val with h0 | h0
        · rw [ht, h0, Nat.cast_zero, add_zero]
          exact hs
        · obtain ⟨d, hd⟩ : ∃ d, (t - s).val = d + 1 := ⟨(t - s).val - 1, by omega⟩
          rw [ht, hd]
          exact hall' d
      have h1 : betaSet n (n + K) μ' = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        have h2 := hμ.card_betaSet
        rw [huniv] at h2
        rw [hμ'.card_betaSet]
        exact h2.symm
      exact hs' (h1 ▸ Finset.mem_univ s)
    classical
    refine key (Nat.find hex) μ μ' hμ hμ' h s hs' (fun j hj => ?_) (Nat.find_spec hex)
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, Nat.cast_zero, add_zero]
      exact hs
    · obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
      exact by_contra fun hd => Nat.find_min hex (show d < Nat.find hex by omega) hd
  exact hμ.eq_of_betaSet_eq hμ' (hcard h)
    (Finset.eq_of_subset_of_card_le hsub (by rw [hμ.card_betaSet, hμ'.card_betaSet]))

end YoungDiagram
