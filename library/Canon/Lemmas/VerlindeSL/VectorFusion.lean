/-
The tensor products of the simple objects of the Verlinde category with the vector object.
-/
import Canon.Lemmas.VerlindeSL.AlcoveLabelShift

/-!
# The fusion rules of the vector object

Let `q ^ 2` have order `l > n ≥ 2`. The simple objects `S a` of the Verlinde category of `SL_n`
are labelled by the dominant weights `a` with `a_1 + ⋯ + a_{n-1} ≤ l - n`. For the vector object
`V` and two such weights `a` and `b`, the object `S b` occurs in `S a ⊗ V` exactly when `b - a` is
one of the `n` weights of the vector representation, and then once
(`VerlindeSL.Ver.exists_simples_finrank_tensor`).

* `KazhdanWenzl.Alc.rowDiff_of_cells_eq_insert`: a new cell in row `i` adds to the differences of
  successive rows the `i`-th weight of the vector representation.
* `KazhdanWenzl.Alc.exists_edge_rowDiff_eq`: every such sum that is a weight of the alcove comes
  from a new cell.
-/

open CategoryTheory MonoidalCategory YoungDiagram

namespace KazhdanWenzl.Alc

variable {n l m : ℕ}

/-- A new cell in row `i` adds `1` to the `i`-th difference of successive rows and subtracts `1`
from the one before. -/
theorem rowDiff_of_cells_eq_insert {μ : Alc n l m} {ν : Alc n l (m + 1)} {x : ℕ × ℕ}
    (hx : μ.1.1.IsAddable x) (hν : ν.1.1.cells = insert x μ.1.1.cells) (j : Fin (n - 1)) :
    (ν.rowDiff j : ℤ) = μ.rowDiff j + (if (j : ℕ) = x.1 then 1 else 0) -
      if (j : ℕ) + 1 = x.1 then 1 else 0 := by
  have h1 := rowLen_of_cells_eq_insert hx hν j
  have h2 := rowLen_of_cells_eq_insert hx hν (j + 1)
  have h3 := μ.1.1.rowLen_anti j (j + 1) (Nat.le_succ j)
  have h4 := ν.1.1.rowLen_anti j (j + 1) (Nat.le_succ j)
  simp only [rowDiff]
  split_ifs at h1 h2 ⊢ <;> omega

/-- Along an edge the differences of successive rows change by a weight of the vector
representation. -/
theorem exists_rowDiff_eq_of_edge {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : edge n l m μ ν) :
    ∃ i : Fin n, ∀ j : Fin (n - 1), (ν.rowDiff j : ℤ) =
      μ.rowDiff j + (if (j : ℕ) = i then 1 else 0) - if (j : ℕ) + 1 = i then 1 else 0 :=
  ⟨⟨_, ν.fst_lt (newCell_mem (covBy_of_edge h))⟩, rowDiff_of_cells_eq_insert
    (isAddable_of_cells_eq_insert (newCell_notMem _) (cells_eq_insert_newCell (covBy_of_edge h)))
    (cells_eq_insert_newCell _)⟩

/-- The differences of successive rows add up to the difference of the first and the last row. -/
theorem sum_rowDiff (μ : Alc n l m) :
    ∑ i, (μ.rowDiff i : ℤ) = μ.1.1.rowLen 0 - μ.1.1.rowLen (n - 1) := by
  rw [← Finset.sum_range_sub' (fun i => (μ.1.1.rowLen i : ℤ)), ← Fin.sum_univ_eq_sum_range
    (fun i => (μ.1.1.rowLen i : ℤ) - μ.1.1.rowLen (i + 1))]
  exact Finset.sum_congr rfl fun i _ => Nat.cast_sub (μ.1.1.rowLen_anti _ _ (Nat.le_succ i))

/-- A weight of level at most `l - n` that differs from the weight of a diagram by a weight of the
vector representation is the weight of a diagram with one cell more. -/
theorem exists_edge_rowDiff_eq (hn : 2 ≤ n) (μ : Alc n l m) {b : Fin (n - 1) → ℕ}
    (hb : ∑ j, b j ≤ l - n) {i : Fin n} (h : ∀ j : Fin (n - 1), (b j : ℤ) =
      μ.rowDiff j + (if (j : ℕ) = i then 1 else 0) - if (j : ℕ) + 1 = i then 1 else 0) :
    ∃ ν : Alc n l (m + 1), edge n l m μ ν ∧ ν.rowDiff = b := by
  have hi := i.isLt
  have hlt : (i : ℕ) = 0 ∨ ((i : ℕ) - 1, μ.1.1.rowLen i) ∈ μ.1.1 := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · exact Or.inl h0
    · have h1 := h ⟨i - 1, by omega⟩
      simp only [rowDiff] at h1
      rw [if_neg (by omega), if_pos (by omega), show (i : ℕ) - 1 + 1 = i by omega] at h1
      exact Or.inr (mem_iff_lt_rowLen.2 (by omega))
  have hleft : μ.1.1.rowLen i = 0 ∨ ((i : ℕ), μ.1.1.rowLen i - 1) ∈ μ.1.1 := by
    rw [mem_iff_lt_rowLen]
    omega
  have hx : μ.1.1.IsAddable ((i : ℕ), μ.1.1.rowLen i) :=
    ⟨fun hmem => lt_irrefl _ (mem_iff_lt_rowLen.1 hmem), hlt, hleft⟩
  set κ := μ.1.1.insertCell ((i : ℕ), μ.1.1.rowLen i) hlt hleft
  have hκ : κ.cells = insert ((i : ℕ), μ.1.1.rowLen i) μ.1.1.cells := rfl
  have hal : IsAlcove n (l - n) κ := by
    refine (isAlcove_iff_of_cells_eq_insert hn μ.isAlcove hx hκ).2 ⟨hi, fun h0 => ?_⟩
    have hlt : ∑ j, μ.rowDiff j < ∑ j, b j := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      · have := h j
        rw [if_neg (by omega : ¬ (j : ℕ) + 1 = i)] at this
        split_ifs at this <;> omega
      · have := h ⟨0, by omega⟩
        rw [if_pos h0.symm, if_neg (by omega)] at this
        omega
    have := μ.sum_rowDiff
    rw [← Nat.cast_sum] at this
    omega
  have hc : κ.card = m + 1 := by
    rw [← μ.1.2.1]
    exact Finset.card_insert_of_notMem fun hmem => hx.1 ((mem_cells _).1 hmem)
  refine ⟨ofIsAlcove hal hc, fun y hy => ?_, funext fun j => ?_⟩
  · exact Finset.mem_insert_of_mem hy
  · have := rowDiff_of_cells_eq_insert (ν := ofIsAlcove hal hc) hx hκ j
    rw [← h j] at this
    exact_mod_cast this

end KazhdanWenzl.Alc

namespace VerlindeSL

open KazhdanWenzl

/-- **The fusion rules of the vector object.** For `q ^ 2` of order `l > n ≥ 2` the simple objects
of the Verlinde category are labelled by the dominant weights of level at most `l - n`, the unit
object by the weight `0`, and the multiplicity of `S b` in `S a ⊗ V`, for the vector object `V`, is
`1` if `b - a` is a weight of the vector representation and `0` if not. -/
theorem Ver.exists_simples_finrank_tensor {q : ℂˣ} {n l : ℕ} (hn : 2 ≤ n)
    (hl : orderOf (q ^ 2) = l) (hnl : n < l) :
    ∃ S : {a : Fin (n - 1) → ℕ // ∑ i, a i ≤ l - n} → (Ver q n).1,
      (∀ a, Simple (S a)) ∧ (∀ a b, Nonempty (S a ≅ S b) → a = b) ∧
      (∀ X : (Ver q n).1, Simple X → ∃ a, Nonempty (X ≅ S a)) ∧
      (∀ a, a.1 = 0 → Nonempty (S a ≅ 𝟙_ (Ver q n).1)) ∧
      ∀ a b, Module.finrank ℂ (S b ⟶ S a ⊗ Ver.vectorObj q n) =
        if ∃ i : Fin n, ∀ j : Fin (n - 1), (b.1 j : ℤ) =
          a.1 j + (if (j : ℕ) = i then 1 else 0) - if (j : ℕ) + 1 = i then 1 else 0
        then 1 else 0 := by
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  have := TensorCat.IsLocallyFinite.hasKernels ℂ (Ver q n).1
  obtain ⟨P, hP, hidem, -⟩ := Ver.exists_alcovePieri_idem q n hn hl hnl
  have hiso : ∀ {m m' : ℕ} (x : Alc n l m) (y : Alc n l m'),
      Nonempty (P.T m x ≅ P.T m' y) ↔ x.rowDiff = y.rowDiff :=
    fun _ _ => Ver.nonempty_iso_iff_rowDiff_eq hn hl hnl hP hidem
  choose r μ hμ using fun a : {a : Fin (n - 1) → ℕ // ∑ i, a i ≤ l - n} =>
    Alc.exists_rowDiff_eq (n := n) (l := l) (by omega) a.1 a.2
  refine ⟨fun a => P.T _ (μ a), fun a => P.simple_T _ _, fun a b h => Subtype.ext
    ((hμ a).symm.trans (((hiso _ _).1 h).trans (hμ b))), fun X hX => ?_, fun a ha => ?_,
    fun a b => ?_⟩
  · obtain ⟨m, ν, ⟨e⟩⟩ := hP.exhaust X hX
    obtain ⟨f⟩ := (hiso ν (μ ⟨ν.rowDiff, ν.sum_rowDiff_le⟩)).2
      (hμ ⟨ν.rowDiff, ν.sum_rowDiff_le⟩).symm
    exact ⟨_, ⟨e ≪≫ f⟩⟩
  · have h0 : P.root.1.1 = ⊥ := eq_bot_of_card_eq_zero P.root.1.2.1
    obtain ⟨f⟩ := (hiso (μ a) P.root).2 ((hμ a).trans (ha.trans (funext fun j => by
      simp [Alc.rowDiff, h0, (isAlcove_bot 0 0).rowLen_eq_zero (Nat.zero_le _)])))
    exact ⟨f ≪≫ P.unitIso⟩
  · have hzero : ∀ (f : P.T _ (μ b) ⟶ P.T _ (μ a) ⊗ Ver.vectorObj q n)
        (κ : Alc n l (n * (l - n) + r a + 1)), κ.rowDiff ≠ b.1 → f ≫ P.projR (μ a) κ = 0 := by
      intro f κ hκ
      by_contra hne
      have := P.simple_T _ (μ b)
      have := P.simple_T _ κ
      have := isIso_of_hom_simple hne
      exact hκ (((hiso κ (μ b)).1 ⟨(asIso (f ≫ P.projR (μ a) κ)).symm⟩).trans (hμ b))
    have hsum : ∀ f : P.T _ (μ b) ⟶ P.T _ (μ a) ⊗ Ver.vectorObj q n,
        f = ∑ κ, (f ≫ P.projR (μ a) κ) ≫ P.inclR (μ a) κ := by
      intro f
      conv_lhs => rw [← Category.comp_id f, ← P.sum_projR_inclR (μ a), Preadditive.comp_sum]
      simp only [Category.assoc]
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      obtain ⟨ν, hν, hb⟩ := Alc.exists_edge_rowDiff_eq hn (μ a) b.2 (by rwa [hμ a])
      obtain ⟨e⟩ := (hiso (μ b) ν).2 ((hμ b).trans hb.symm)
      refine (finrank_eq_one_iff_of_nonzero' (e.hom ≫ P.inclR (μ a) ν) fun h0 => ?_).2 fun f => ?_
      · refine P.ne_zero _ ν ?_
        rw [← P.inclR_projR (μ a) ν hν, ← cancel_epi e.hom, ← Category.assoc, h0,
          Limits.zero_comp, Limits.comp_zero]
      · obtain ⟨c, hc⟩ := P.scalar _ ν (e.inv ≫ f ≫ P.projR (μ a) ν)
        refine ⟨c, ?_⟩
        rw [hsum f, Finset.sum_eq_single ν (fun κ _ hκ => ?_) (by simp),
          ← e.hom_inv_id_assoc (f ≫ P.projR (μ a) ν), hc, Linear.comp_smul, Category.comp_id,
          Linear.smul_comp]
        rw [hzero f κ fun hκb => hκ ?_, Limits.zero_comp]
        exact Alc.ext (Alc.rowLen_eq_of_rowDiff_eq (by omega) κ ν (hκb.trans hb.symm)
          (by omega) (by omega)).2
    · have hf : ∀ f : P.T _ (μ b) ⟶ P.T _ (μ a) ⊗ Ver.vectorObj q n, f = 0 := by
        refine fun f => (hsum f).trans (Finset.sum_eq_zero fun κ _ => ?_)
        by_cases hκ : Alc.edge n l _ (μ a) κ
        · rw [hzero f κ fun hκb => h ?_, Limits.zero_comp]
          rw [← hκb, ← hμ a]
          exact Alc.exists_rowDiff_eq_of_edge hκ
        · rw [P.inclR_eq_zero (μ a) κ hκ, Limits.comp_zero]
      have : Subsingleton (P.T _ (μ b) ⟶ P.T _ (μ a) ⊗ Ver.vectorObj q n) :=
        ⟨fun f g => (hf f).trans (hf g).symm⟩
      exact Module.finrank_zero_of_subsingleton

end VerlindeSL
