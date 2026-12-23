/-
The edges of the fusion graphs of the orthogonal and symplectic groups, by weights in the alcove.
-/
import Canon.BMW.RootOfUnity
import Canon.Lemmas.BoxRule.YoungDiagram

/-!
# The edges of the fusion graph in the alcove

The labels of the fusion categories of the orthogonal and symplectic groups at a root of unity are
the diagrams with weights in its alcove, and two of them are joined in the fusion graph when one
arises from the other by adding a box, except for the two diagrams of `O(3)` of the largest spin.

## Main results

* `Supplements.adjacent_iff_colLen`: diagrams that differ by a box, by their columns.
* `Supplements.IsDetProduct.adjacent`: products with the determinant keep such pairs.
* `Supplements.fusionAdj_iff_alcove`: the edges of the fusion graph.
-/

open YoungDiagram TubaWenzl BWMAlgebra

namespace Supplements

variable {m ℓ : ℕ} {lam mu lam' mu' : YoungDiagram}

/-- One diagram arises from another by adding a box when one column is longer by one. -/
theorem le_and_card_iff_colLen : (lam ≤ mu ∧ mu.card = lam.card + 1) ↔
    ∃ j, ∀ k, mu.colLen k = lam.colLen k + if k = j then 1 else 0 := by
  have insert_iff : ∀ i j, mu.cells = insert (i, j) lam.cells ↔
      ∀ a b, a < mu.colLen b ↔ a = i ∧ b = j ∨ a < lam.colLen b := fun i j => by
    simp only [Finset.ext_iff, Finset.mem_insert, mem_cells, Prod.forall, mem_iff_lt_colLen,
      Prod.mk.injEq]
  constructor
  · rintro ⟨hle, hcard⟩
    obtain ⟨⟨i, j⟩, hij, hins, -⟩ := exists_cell_of_le_of_card hle hcard
    rw [insert_iff] at hins
    rw [mem_iff_lt_colLen] at hij
    refine ⟨j, fun k => ?_⟩
    have := hins i k
    have := hins (lam.colLen k) k
    have := hins (lam.colLen k + 1) k
    have := hins (mu.colLen k) k
    split_ifs with h
    · subst h
      omega
    · omega
  · rintro ⟨j, hj⟩
    have h1 := (insert_iff (lam.colLen j) j).2 fun a b => by
      rw [hj]
      split_ifs with h
      · subst h
        omega
      · simp [h]
    refine ⟨cells_subset_iff.1 (h1 ▸ Finset.subset_insert _ _), ?_⟩
    rw [YoungDiagram.card, h1, Finset.card_insert_of_notMem]
    rw [mem_cells, mem_iff_lt_colLen]
    exact lt_irrefl _

/-- Two diagrams differ by a box when one of their columns differs by one. -/
theorem adjacent_iff_colLen : Adjacent lam mu ↔
    (∃ j, ∀ k, mu.colLen k = lam.colLen k + if k = j then 1 else 0) ∨
      ∃ j, ∀ k, lam.colLen k = mu.colLen k + if k = j then 1 else 0 :=
  or_congr le_and_card_iff_colLen le_and_card_iff_colLen

/-- Two diagrams with one row each that differ by a box have rows of different lengths. -/
theorem rowLen_ne_of_adjacent (h : lam.colLen 0 ≤ 1) (h' : mu.colLen 0 ≤ 1) (ha : Adjacent lam mu) :
    lam.rowLen 0 ≠ mu.rowLen 0 := fun hr => by
  rw [eq_hrow_of_colLen_le_one h, eq_hrow_of_colLen_le_one h', hr] at ha
  rcases ha with ⟨-, ha⟩ | ⟨-, ha⟩ <;> omega

/-! ### Products with the determinant -/

/-- The relation has no direction. -/
theorem IsDetProduct.symm (h : IsDetProduct m lam mu) : IsDetProduct m mu lam :=
  ⟨(add_comm _ _).trans h.1, fun j => (h.2 j).symm⟩

/-- A diagram with at most `m` boxes in the first two columns has a product with the determinant. -/
theorem exists_isDetProduct (h : lam.colLen 0 + lam.colLen 1 ≤ m) :
    ∃ mu, IsDetProduct m lam mu := by
  have hmem : ∀ c : ℕ × ℕ, c ∈ (lam.cells.filter fun c => c.2 ≠ 0) ∪
      Finset.range (m - lam.colLen 0) ×ˢ {0} ↔
        c.1 < if c.2 = 0 then m - lam.colLen 0 else lam.colLen c.2 := fun c => by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton, mem_cells, mem_iff_lt_colLen]
    split_ifs with h0 <;> simp [h0]
  let mu : YoungDiagram := ⟨_, fun c c' hle hc => (hmem c').2 <| by
    have h1 := (hmem c).1 hc
    have h2 : c'.1 ≤ c.1 := hle.1
    have h3 : c'.2 ≤ c.2 := hle.2
    have h4 := lam.colLen_anti c'.2 c.2 h3
    by_cases h5 : c.2 = 0
    · rw [if_pos h5] at h1
      rw [if_pos (by omega)]
      omega
    · rw [if_neg h5] at h1
      have := lam.colLen_anti 1 c.2 (by omega)
      split_ifs <;> omega⟩
  have hcol : ∀ j, mu.colLen j = if j = 0 then m - lam.colLen 0 else lam.colLen j := fun j =>
    eq_of_forall_lt_iff fun i => by rw [← mem_iff_lt_colLen]; exact hmem (i, j)
  exact ⟨mu, by rw [hcol, if_pos rfl]; omega, fun j => by rw [hcol, if_neg j.succ_ne_zero]⟩

/-- Products with the determinant have the same rows in the part that the restriction keeps. -/
theorem IsDetProduct.restrictedRow_eq (h : IsDetProduct m lam mu) (i : ℕ) :
    restrictedRow m lam i = restrictedRow m mu i := by
  have h0 := h.1
  rw [restrictedRow, restrictedRow]
  by_cases hi : i < min (lam.colLen 0) (mu.colLen 0)
  · rw [if_pos (by omega), if_pos (by omega)]
    refine eq_of_forall_lt_iff fun j => ?_
    rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mem_iff_lt_colLen]
    rcases j with _ | j
    · omega
    · rw [h.2]
  · rw [if_neg (by omega), if_neg (by omega)]

/-- Products with the determinant keep pairs of diagrams that differ by a box. -/
theorem IsDetProduct.adjacent (h : IsDetProduct m lam lam') (h' : IsDetProduct m mu mu')
    (ha : Adjacent lam mu) : Adjacent lam' mu' := by
  have key : ∀ {a b a' b' : YoungDiagram}, IsDetProduct m a a' → IsDetProduct m b b' →
      (∃ j, ∀ k, b.colLen k = a.colLen k + if k = j then 1 else 0) → Adjacent a' b' := by
    rintro a b a' b' ha hb ⟨_ | j, hj⟩
    · refine adjacent_iff_colLen.2 (.inr ⟨0, fun k => ?_⟩)
      rcases k with _ | k
      · have := hj 0
        have := ha.1
        have := hb.1
        simp only [if_true] at *
        omega
      · rw [← ha.2, ← hb.2, hj]
        simp
    · refine adjacent_iff_colLen.2 (.inl ⟨j + 1, fun k => ?_⟩)
      rcases k with _ | k
      · have := hj 0
        have := ha.1
        have := hb.1
        rw [if_neg (by omega)] at *
        omega
      · rw [← ha.2, ← hb.2, hj]
  rcases adjacent_iff_colLen.1 ha with ha | ha
  · exact key h h' ha
  · exact (key h' h ha).symm

/-- The alcove of `O(m)` is kept by products with the determinant. -/
theorem IsDetProduct.isAlcoveDiagram (h : IsDetProduct m lam mu)
    (hl : IsAlcoveDiagram (.orthogonal m) ℓ lam) : IsAlcoveDiagram (.orthogonal m) ℓ mu := by
  refine ⟨?_, by rw [← h.restrictedRow_eq, ← h.restrictedRow_eq]; exact hl.2⟩
  have h1 := h.1
  have h2 : lam.colLen 1 = mu.colLen 1 := h.2 0
  have := lam.colLen_anti 0 1 (Nat.zero_le _)
  omega

/-! ### The edges -/

/-- Of a diagram with a short first column the restriction keeps all rows. -/
theorem restrictedRow_eq_rowLen (h : 2 * lam.colLen 0 ≤ m) (i : ℕ) :
    restrictedRow m lam i = lam.rowLen i := by
  rw [restrictedRow]
  split_ifs with hi
  · rfl
  · refine (Nat.eq_zero_of_not_pos fun h0 => hi ?_).symm
    have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h0)
    omega

/-- Diagrams within the two bounds that differ by a box are joined. -/
theorem alcove_of_isOneBoxStep (h : IsOneBoxStep (orthogonalLabels m (ℓ + 2 - m)) lam mu) :
    IsAlcoveDiagram (.orthogonal m) ℓ lam ∧ IsAlcoveDiagram (.orthogonal m) ℓ mu ∧
      Adjacent lam mu ∧ ¬(ClassicalGroup.orthogonal m = .orthogonal 3 ∧
        restrictedRow 3 lam 0 = ℓ - 1 ∧ restrictedRow 3 mu 0 = ℓ - 1) := by
  obtain ⟨⟨hc, hr⟩, ⟨hc', hr'⟩, ha⟩ := h
  have hle : ∀ (x : YoungDiagram) i, restrictedRow m x i ≤ x.rowLen i := fun x i => by
    rw [restrictedRow]
    split_ifs <;> omega
  have h0 : ∀ (x : YoungDiagram) i, i < x.colLen 0 ↔ 0 < x.rowLen i := fun x i => by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  have hm : m ≤ ℓ + 2 := by
    by_contra hm
    refine rowLen_ne_of_adjacent ?_ ?_ ha ?_ <;> have := h0 lam 0 <;> have := h0 mu 0 <;> omega
  refine ⟨⟨hc, ?_⟩, ⟨hc', ?_⟩, ha, ?_⟩
  · have := hle lam 0
    have := hle lam 1
    omega
  · have := hle mu 0
    have := hle mu 1
    omega
  · rw [ClassicalGroup.orthogonal_inj]
    rintro ⟨rfl, h1, h2⟩
    have := hle lam 0
    have := hle mu 0
    refine rowLen_ne_of_adjacent ?_ ?_ ha ?_ <;> have := h0 lam 1 <;> have := h0 mu 1 <;> omega

/-- Diagrams of `O(m)` in the alcove that differ by a box are one box apart within the two bounds,
or their products with the determinant are, except for the two of `O(3)` of the largest spin. -/
theorem isOneBoxStep_or (hl : IsAlcoveDiagram (.orthogonal m) ℓ lam)
    (hm : IsAlcoveDiagram (.orthogonal m) ℓ mu) (ha : Adjacent lam mu)
    (h3 : ¬(ClassicalGroup.orthogonal m = .orthogonal 3 ∧
      restrictedRow 3 lam 0 = ℓ - 1 ∧ restrictedRow 3 mu 0 = ℓ - 1)) :
    IsOneBoxStep (orthogonalLabels m (ℓ + 2 - m)) lam mu ∨
      ∃ lam' mu', IsDetProduct m lam lam' ∧ IsDetProduct m mu mu' ∧
        IsOneBoxStep (orthogonalLabels m (ℓ + 2 - m)) lam' mu' := by
  have key : ∀ x, IsAlcoveDiagram (.orthogonal m) ℓ x → 2 * x.colLen 0 ≤ m →
      x ∈ orthogonalLabels m (ℓ + 2 - m) := fun x hx h => by
    have h1 : restrictedRow m x 0 + restrictedRow m x 1 + m < ℓ + 3 := hx.2
    rw [restrictedRow_eq_rowLen h, restrictedRow_eq_rowLen h] at h1
    exact ⟨hx.1, by omega⟩
  by_cases h1 : 2 * lam.colLen 0 ≤ m ∧ 2 * mu.colLen 0 ≤ m
  · exact .inl ⟨key _ hl h1.1, key _ hm h1.2, ha⟩
  by_cases h2 : m ≤ 2 * lam.colLen 0 ∧ m ≤ 2 * mu.colLen 0
  · obtain ⟨lam', h⟩ := exists_isDetProduct hl.1
    obtain ⟨mu', h'⟩ := exists_isDetProduct hm.1
    have := h.1
    have := h'.1
    exact .inr ⟨lam', mu', h, h', key _ (h.isAlcoveDiagram hl) (by omega),
      key _ (h'.isAlcoveDiagram hm) (by omega), h.adjacent h' ha⟩
  -- the first columns have `(m - 1) / 2` and `(m + 1) / 2` boxes
  have mid : ∀ x y, IsAlcoveDiagram (.orthogonal m) ℓ x → IsAlcoveDiagram (.orthogonal m) ℓ y →
      Adjacent x y → ¬(m = 3 ∧ restrictedRow 3 x 0 = ℓ - 1 ∧ restrictedRow 3 y 0 = ℓ - 1) →
      2 * x.colLen 0 < m → m < 2 * y.colLen 0 → y ∈ orthogonalLabels m (ℓ + 2 - m) := by
    intro x y hx hy ha h3 h1 h2
    have hcol : y.colLen 0 = x.colLen 0 + 1 ∧ ∀ k, 1 ≤ k → y.colLen k = x.colLen k := by
      rcases adjacent_iff_colLen.1 ha with ⟨j, hj⟩ | ⟨j, hj⟩
      · have := hj 0
        split_ifs at this with h0
        · subst h0
          exact ⟨this, fun k hk => by rw [hj, if_neg (by omega), add_zero]⟩
        · omega
      · have := hj 0
        omega
    have hrow : ∀ i k, 1 ≤ k → (k < y.rowLen i ↔ k < x.rowLen i) := fun i k hk => by
      rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mem_iff_lt_colLen,
        hcol.2 k hk]
    have h0 : ∀ (x : YoungDiagram) i, i < x.colLen 0 ↔ 0 < x.rowLen i := fun x i => by
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    have hx2 : restrictedRow m x 0 + restrictedRow m x 1 + m < ℓ + 3 := hx.2
    rw [restrictedRow_eq_rowLen h1.le, restrictedRow_eq_rowLen h1.le] at hx2
    have := hcol.1
    have := h0 x 0
    have := h0 x 1
    have := h0 y 0
    have := h0 y 1
    have := hrow 0 (y.rowLen 0 - 1)
    have := hrow 1 (y.rowLen 1 - 1)
    refine ⟨hy.1, ?_⟩
    by_cases hm3 : m = 3
    · subst hm3
      have h4 : restrictedRow 3 y 0 = y.rowLen 0 := if_pos (by omega)
      have := hrow 0 (x.rowLen 0 - 1)
      rw [restrictedRow_eq_rowLen h1.le, h4] at h3
      omega
    · omega
  rw [ClassicalGroup.orthogonal_inj] at h3
  rcases le_total (2 * lam.colLen 0) m with h | h
  · exact .inl ⟨key _ hl h, mid _ _ hl hm ha h3 (by omega) (by omega), ha⟩
  · exact .inl ⟨mid _ _ hm hl ha.symm (fun h' => h3 ⟨h'.1, h'.2.2, h'.2.1⟩) (by omega) (by omega),
      key _ hm (by omega), ha⟩

/-- **The edges of the fusion graph** join the diagrams with weights in the alcove that differ by a
box, except for the two diagrams of `O(3)` of the largest spin. -/
theorem fusionAdj_iff_alcove {t : ClassicalGroup} : FusionAdj t ℓ lam mu ↔
    IsAlcoveDiagram t ℓ lam ∧ IsAlcoveDiagram t ℓ mu ∧ Adjacent lam mu ∧
      ¬(t = .orthogonal 3 ∧ restrictedRow 3 lam 0 = ℓ - 1 ∧ restrictedRow 3 mu 0 = ℓ - 1) := by
  obtain ⟨_ | _, m, hm⟩ := t
  · constructor
    · rintro (h | ⟨lam', mu', hl, hm, h⟩)
      · exact alcove_of_isOneBoxStep h
      · obtain ⟨h1, h2, h3, h4⟩ := alcove_of_isOneBoxStep h
        refine ⟨hl.symm.isAlcoveDiagram h1, hm.symm.isAlcoveDiagram h2,
          hl.symm.adjacent hm.symm h3, ?_⟩
        rintro ⟨ht, h5, h6⟩
        obtain rfl := ClassicalGroup.orthogonal_inj.1 ht
        exact h4 ⟨rfl, (hl.restrictedRow_eq 0).symm.trans h5, (hm.restrictedRow_eq 0).symm.trans h6⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact isOneBoxStep_or h1 h2 h3 h4
  · have h0 : ∀ x : YoungDiagram, 0 < x.colLen 0 ↔ 0 < x.rowLen 0 := fun x => by
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    have hl := h0 lam
    have hu := h0 mu
    obtain ⟨k, rfl⟩ := hm rfl
    have hS : ∀ x, IsAlcoveDiagram ⟨true, k + k, hm⟩ ℓ x ↔ 2 * x.colLen 0 ≤ k + k ∧
        if Even ℓ then 2 * x.rowLen 0 + (k + k) < ℓ else x.rowLen 0 + x.rowLen 1 + (k + k) ≤ ℓ :=
      fun _ => Iff.rfl
    have ht : ¬((⟨true, k + k, hm⟩ : ClassicalGroup) = .orthogonal 3 ∧
        restrictedRow 3 lam 0 = ℓ - 1 ∧ restrictedRow 3 mu 0 = ℓ - 1) := fun h =>
      Bool.noConfusion (congrArg ClassicalGroup.isSymplectic h.1)
    rw [iff_true_intro ht, and_true, hS, hS]
    show (if Even ℓ then
        IsOneBoxStep (symplecticLabels ((k + k) / 2) ((ℓ - (k + k)) / 2 - 1)) lam mu
      else IsOneBoxStep (orthoSymplecticLabels (ℓ - (k + k)) ((k + k) / 2)) lam.transpose
        mu.transpose) ↔ _
    split_ifs with he
    · obtain ⟨j, rfl⟩ := he
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ha⟩
        have hj : k < j := by
          by_contra hj
          exact rowLen_ne_of_adjacent (by omega) (by omega) ha (by omega)
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ha⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ha⟩
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ha⟩
    · simp only [IsOneBoxStep, orthoSymplecticLabels, Set.mem_ofPred_eq, colLen_transpose,
        rowLen_transpose, Adjacent, card_transpose, transpose_le_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ha⟩
        have hj : k + k ≤ ℓ := by
          by_contra hj
          exact rowLen_ne_of_adjacent (by omega) (by omega) ha (by omega)
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ha⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ha⟩
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ha⟩

end Supplements
