/-
Standard Young tableaux as enumerations of the cells of their shape.
-/
import Canon.Combinatorics.Young.Diagram
import Canon.Lemmas.Hecke.Seminormal.JucysMurphy

/-!
# Standard tableaux and standard fillings

A standard Young tableau of a Young diagram `μ` with `m` cells gives the enumeration of the cells
of `μ` in the order of their numbers. This is a bijection from the standard tableaux onto the
standard fillings `HeckeAlgebraB.Seminormal.Std μ.cells m`, on which the seminormal
representations of the Hecke algebra are built.

* `Published5.Tableau.cell T hμ j`: the cell of `T` that carries the number `j + 1`.
* `Published5.Tableau.fillingEquiv hμ`: the bijection.

The file also writes the coefficients of the seminormal form by the quantum integers of the
difference of two contents.
-/

namespace Published5

namespace Tableau

open HeckeAlgebraB.Seminormal HeckeAlgebraB.TensorRep

variable {μ : YoungDiagram} {m : ℕ}

/-- Every number from `1` to the number of cells sits in a cell of a standard tableau. -/
theorem exists_cell (T : StandardYoungTableau μ) (hμ : μ.card = m) (j : Fin m) :
    ∃ c : ℕ × ℕ, c ∈ μ ∧ T.entry c.1 c.2 = j + 1 := by
  obtain ⟨c, hc, h⟩ := T.bijOn'.surjOn (a := (j : ℕ) + 1)
    ⟨Nat.le_add_left _ _, by have := j.isLt; change (j : ℕ) + 1 ≤ μ.card; omega⟩
  exact ⟨c, hc, h⟩

/-- The cell of a standard tableau that carries the number `j + 1`. -/
noncomputable def cell (T : StandardYoungTableau μ) (hμ : μ.card = m) (j : Fin m) : ℕ × ℕ :=
  (exists_cell T hμ j).choose

/-- The cell of a number belongs to the shape. -/
theorem cell_mem (T : StandardYoungTableau μ) (hμ : μ.card = m) (j : Fin m) : cell T hμ j ∈ μ :=
  (exists_cell T hμ j).choose_spec.1

/-- The cell of the number `j + 1` carries this number. -/
theorem entry_cell (T : StandardYoungTableau μ) (hμ : μ.card = m) (j : Fin m) :
    T.entry (cell T hμ j).1 (cell T hμ j).2 = j + 1 :=
  (exists_cell T hμ j).choose_spec.2

/-- Two cells of the shape with the same number are equal. -/
theorem eq_of_entry_eq (T : StandardYoungTableau μ) {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ)
    (h : T.entry c.1 c.2 = T.entry d.1 d.2) : c = d :=
  T.bijOn'.injOn hc hd h

/-- A cell of the shape that carries the number `j + 1` is the cell of this number. -/
theorem cell_eq (T : StandardYoungTableau μ) (hμ : μ.card = m) (j : Fin m) {c : ℕ × ℕ}
    (hc : c ∈ μ) (h : T.entry c.1 c.2 = j + 1) : cell T hμ j = c :=
  eq_of_entry_eq T (cell_mem T hμ j) hc ((entry_cell T hμ j).trans h.symm)

/-- The number of a cell of the shape is positive and at most the number of cells. -/
theorem entry_pos_le (T : StandardYoungTableau μ) {c : ℕ × ℕ} (hc : c ∈ μ) :
    1 ≤ T.entry c.1 c.2 ∧ T.entry c.1 c.2 ≤ μ.card :=
  T.bijOn'.mapsTo hc

/-- Off the shape a standard tableau is zero, and only there. -/
theorem entry_eq_zero_iff (T : StandardYoungTableau μ) (i j : ℕ) :
    T.entry i j = 0 ↔ (i, j) ∉ μ :=
  ⟨fun h hc => by have := (entry_pos_le T (c := (i, j)) hc).1; simp only at this; omega,
    fun h => T.zeros' h⟩

/-- The numbers of a standard tableau increase from a cell to every other cell that is weakly
below and weakly to the right. -/
theorem entry_le_entry (T : StandardYoungTableau μ) {c d : ℕ × ℕ} (hd : d ∈ μ) (h : c ≤ d) :
    T.entry c.1 c.2 ≤ T.entry d.1 d.2 := by
  obtain ⟨h1, h2⟩ := Prod.le_def.1 h
  have hm : (d.1, c.2) ∈ μ := μ.up_left_mem le_rfl h2 hd
  refine le_trans (b := T.entry d.1 c.2) ?_ ?_
  · rcases h1.eq_or_lt with h1 | h1
    · rw [h1]
    · exact (T.col_strict' h1 hm).le
  · rcases h2.eq_or_lt with h2 | h2
    · rw [h2]
    · exact T.row_weak' h2 hd

/-- The enumeration of the cells of a standard tableau in the order of their numbers is a standard
filling of the shape. -/
theorem isStd_cell (T : StandardYoungTableau μ) (hμ : μ.card = m) :
    IsStd μ.cells (cell T hμ) where
  injective i j h := by
    have := entry_cell T hμ i
    rw [h, entry_cell T hμ j] at this
    exact Fin.ext (by omega)
  mem_iff c := by
    constructor
    · intro hc
      have hc' : c ∈ μ := hc
      obtain ⟨h1, h2⟩ := entry_pos_le T hc'
      exact ⟨⟨T.entry c.1 c.2 - 1, by omega⟩, cell_eq T hμ _ hc' (by simp only; omega)⟩
    · rintro ⟨i, rfl⟩
      exact cell_mem T hμ i
  mono i j h := by
    have := entry_le_entry T (cell_mem T hμ j) h
    rw [entry_cell, entry_cell] at this
    rw [Fin.le_def]
    omega

/-- The position of a cell in a filling of a Young diagram. -/
noncomputable def position (t : Std μ.cells m) (c : ℕ × ℕ) (hc : c ∈ μ) : Fin m :=
  ((t.2.mem_iff c).1 hc).choose

/-- The cell at the position of a cell is this cell. -/
theorem apply_position (t : Std μ.cells m) {c : ℕ × ℕ} (hc : c ∈ μ) :
    t.1 (position t c hc) = c :=
  ((t.2.mem_iff c).1 hc).choose_spec

/-- The position of the cell at a position. -/
theorem position_apply (t : Std μ.cells m) (i : Fin m) : position t (t.1 i) (t.2.mem i) = i :=
  t.2.injective (apply_position t (t.2.mem i))

open scoped Classical in
/-- The standard tableau of a standard filling: the cell at the position `j` carries the number
`j + 1`. -/
noncomputable def ofFilling (hμ : μ.card = m) (t : Std μ.cells m) : StandardYoungTableau μ where
  entry i j := if h : (i, j) ∈ μ then (position t (i, j) h : ℕ) + 1 else 0
  row_weak' {i j1 j2} hj h2 := by
    have h1 : (i, j1) ∈ μ := μ.up_left_mem le_rfl hj.le h2
    rw [dif_pos h1, dif_pos h2]
    have := t.2.mono (position t _ h1) (position t _ h2) (by
      rw [apply_position, apply_position]
      exact Prod.mk_le_mk.2 ⟨le_rfl, hj.le⟩)
    rw [Fin.le_def] at this
    omega
  col_strict' {i1 i2 j} hi h2 := by
    have h1 : (i1, j) ∈ μ := μ.up_left_mem hi.le le_rfl h2
    rw [dif_pos h1, dif_pos h2]
    have h3 := t.2.mono (position t _ h1) (position t _ h2) (by
      rw [apply_position, apply_position]
      exact Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩)
    have h4 : position t _ h1 ≠ position t _ h2 := by
      intro h
      have h5 := apply_position t h1
      rw [h, apply_position t h2] at h5
      have := congrArg Prod.fst h5
      simp only at this
      omega
    rw [Fin.le_def] at h3
    rw [Ne, Fin.ext_iff] at h4
    omega
  zeros' h := dif_neg h
  bijOn' := by
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_, fun a ha => ?_⟩
    · have hc' : (c.1, c.2) ∈ μ := hc
      simp only [Set.mem_Icc, dif_pos hc']
      have := (position t _ hc').isLt
      change _ ∧ _ ≤ μ.card
      omega
    · have hc' : (c.1, c.2) ∈ μ := hc
      have hd' : (d.1, d.2) ∈ μ := hd
      simp only [dif_pos hc', dif_pos hd', add_left_inj, Fin.val_inj] at hcd
      have h1 := apply_position t hc'
      rw [hcd, apply_position t hd'] at h1
      exact h1.symm
    · obtain ⟨h1, h2⟩ := ha
      have h2' : a ≤ μ.card := h2
      have hm := t.2.mem ⟨a - 1, by omega⟩
      refine ⟨t.1 ⟨a - 1, by omega⟩, hm, ?_⟩
      have hm' : ((t.1 ⟨a - 1, by omega⟩).1, (t.1 ⟨a - 1, by omega⟩).2) ∈ μ := hm
      simp only [dif_pos hm']
      have := position_apply t ⟨a - 1, by omega⟩
      change (position t (t.1 ⟨a - 1, _⟩) _ : ℕ) + 1 = a
      rw [this]
      simp only
      omega

/-- The numbers of the standard tableau of a standard filling. -/
theorem ofFilling_entry (hμ : μ.card = m) (t : Std μ.cells m) {c : ℕ × ℕ} (hc : c ∈ μ) :
    (ofFilling hμ t).entry c.1 c.2 = position t c hc + 1 :=
  dif_pos hc

/-- Two standard tableaux with the same numbers are equal. -/
theorem ext_entry {S T : StandardYoungTableau μ} (h : ∀ i j, S.entry i j = T.entry i j) :
    S = T := by
  cases S
  cases T
  congr
  exact SemistandardYoungTableau.ext h

/-- Standard tableaux are determined by their numbers. -/
theorem entry_injective :
    Function.Injective fun T : StandardYoungTableau μ => T.entry :=
  fun _ _ h => ext_entry fun i j => congrFun (congrFun h i) j

/-- **Standard tableaux are the standard fillings.** For a Young diagram with `m` cells, the
bijection that sends a standard tableau to the enumeration of its cells in the order of their
numbers. -/
noncomputable def fillingEquiv (hμ : μ.card = m) : StandardYoungTableau μ ≃ Std μ.cells m where
  toFun T := ⟨cell T hμ, isStd_cell T hμ⟩
  invFun := ofFilling hμ
  left_inv T := by
    refine ext_entry fun i j => ?_
    by_cases h : (i, j) ∈ μ
    · have h1 := ofFilling_entry hμ ⟨cell T hμ, isStd_cell T hμ⟩ h
      have h2 := entry_cell T hμ (position ⟨cell T hμ, isStd_cell T hμ⟩ (i, j) h)
      have h3 := apply_position ⟨cell T hμ, isStd_cell T hμ⟩ h
      simp only at h1 h3
      rw [h3] at h2
      rw [h1, h2]
    · rw [(ofFilling hμ _).zeros' h, T.zeros' h]
  right_inv t := by
    refine Subtype.ext (funext fun i => ?_)
    refine cell_eq _ hμ i (t.2.mem i) ?_
    rw [ofFilling_entry hμ t (t.2.mem i), position_apply]

@[simp]
theorem fillingEquiv_apply (hμ : μ.card = m) (T : StandardYoungTableau μ) (j : Fin m) :
    (fillingEquiv hμ T).1 j = cell T hμ j :=
  rfl

/-- There are finitely many standard tableaux of a given shape. -/
theorem finite (μ : YoungDiagram) : Finite (StandardYoungTableau μ) :=
  have : Finite (Std μ.cells μ.card) :=
    Finite.of_injective (fun t : Std μ.cells μ.card => fun i => (⟨t.1 i, t.2.mem i⟩ : μ.cells))
      fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  Finite.of_equiv _ (fillingEquiv rfl).symm

/-- Exchanging the numbers `i + 1` and `i + 2` of a standard tableau is exchanging the cells at the
positions `i` and `i + 1` of its enumeration. -/
theorem entry_eq_swap_iff (hμ : μ.card = m) (i : Fin (m - 1)) (S T : StandardYoungTableau μ) :
    (S.entry = fun r c => Equiv.swap ((i : ℕ) + 1) (i + 2) (T.entry r c)) ↔
      cell S hμ = cell T hμ ∘ Equiv.swap (posL i) (posR i) := by
  have key : ∀ j : Fin m, Equiv.swap ((i : ℕ) + 1) (i + 2) ((j : ℕ) + 1) =
      (Equiv.swap (posL i) (posR i) j : ℕ) + 1 := by
    intro j
    by_cases h1 : j = posL i
    · subst h1
      rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_left _ _
    by_cases h2 : j = posR i
    · subst h2
      rw [Equiv.swap_apply_right]
      exact Equiv.swap_apply_right _ _
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
      · intro h
        exact h1 (Fin.ext (by simp only [posL]; omega))
      · intro h
        exact h2 (Fin.ext (by simp only [posR]; omega))
  constructor
  · intro h
    funext j
    refine cell_eq S hμ j (cell_mem T hμ _) ?_
    rw [h]
    simp only [Function.comp_apply]
    rw [entry_cell, key, Equiv.swap_apply_self]
  · intro h
    funext r c
    by_cases hc : (r, c) ∈ μ
    · obtain ⟨j, hj⟩ := ((isStd_cell T hμ).mem_iff (r, c)).1 hc
      have h1 := entry_cell T hμ j
      have h2 := entry_cell S hμ (Equiv.swap (posL i) (posR i) j)
      rw [h, Function.comp_apply, Equiv.swap_apply_self] at h2
      rw [hj] at h1 h2
      simp only at h1 h2
      rw [h1, h2, key]
    · rw [S.zeros' hc, T.zeros' hc, Equiv.swap_apply_of_ne_of_ne] <;> omega

end Tableau

section Coefficients

open HeckeAlgebraB.Seminormal

variable {k : Type*} [Field k] {q : k}

/-- `(q - 1) [d] = q ^ d - 1`. -/
theorem sub_one_mul_qInt (q : k) (d : ℤ) : (q - 1) * qInt q d = q ^ d - 1 := by
  unfold qInt
  split_ifs with h
  · subst h
    simp
  · rw [mul_div_cancel₀ _ (sub_ne_zero.2 h)]

/-- The diagonal coefficient of the seminormal form at two cells of different contents is
`q ^ d / [d]`, with `d` the difference of the contents. -/
theorem wA_wt_eq (hq : IsGeneric q) {a b : ℕ × ℕ} (h : content a ≠ content b) :
    wA q (wt q) a b = q ^ (content b - content a) / qInt q (content b - content a) := by
  have h1 : qInt q (content b - content a) ≠ 0 := hq.2 _ (sub_ne_zero.2 h.symm)
  have h2 : q ^ content a ≠ 0 := zpow_ne_zero _ hq.1
  rw [wA, wt, wt, qInt_sub_qInt hq.1, sub_one_mul_qInt, zpow_sub₀ hq.1, div_div,
    add_sub_cancel]

/-- The off-diagonal coefficient of the seminormal form at two cells of different contents is
`[d + 1] / [d]`, with `d` the difference of the contents. -/
theorem wB_wt_eq (hq : IsGeneric q) {a b : ℕ × ℕ} (h : content a ≠ content b) :
    wB q (wt q) a b = qInt q (content b - content a + 1) / qInt q (content b - content a) := by
  have h1 : qInt q (content b - content a) ≠ 0 := hq.2 _ (sub_ne_zero.2 h.symm)
  have h3 := sub_one_mul_qInt q (content b - content a)
  rw [wB, wA_wt_eq hq h, qInt_add_one hq.1, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
  linear_combination -h3

end Coefficients

end Published5
