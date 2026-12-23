import Canon.Lemmas.Soergel.Symmetrizer.BraidWords
import Canon.Lemmas.Soergel.Symmetrizer.Lifting

/-!
# The braid words of the construction of the symmetrizers

The symmetrizer on `m + 2` strands is the mapping cone of a chain map between the complexes of
the words `σ_0⁻¹ σ_1⁻¹ ⋯ σ_m⁻¹` and `σ_0 σ_1 ⋯ σ_m` acting on the extended symmetrizer on
`m + 1` strands. This file collects what the construction uses about these words: lists of
crossings and their splittings, the exponent sums of runs, and the identities in the braid
group, each as an equality of the braids of two words.

* `Soergel.Symmetrizer.crossings n L`: the crossings on `n` strands with the indices of `L`.
* `Soergel.Symmetrizer.evalWord_obstruction`: for `m = p + 1 + r`, the braid
  `(σ_0⁻¹ σ_1 ⋯ σ_p σ_{p+2}⁻¹ ⋯ σ_m⁻¹)⁻¹ σ_0 σ_1 ⋯ σ_m` has a word in which the last crossing
  `σ_m` occurs once, and positively.
* `Soergel.Symmetrizer.mk_cons_rising_true`, `Soergel.Symmetrizer.mk_cons_rising_false`: the
  crossing `σ_{j+1}` moves through the words `σ_0 ⋯ σ_m` and `σ_0⁻¹ ⋯ σ_m⁻¹` and becomes `σ_j`.
-/

namespace Soergel

namespace Symmetrizer

open Garside Braid

variable {n : ℕ}

/-! ### Words -/

/-- The letters of `word n u` are letters of `u`. -/
theorem mem_word {u : List (ℕ × Bool)} {x : Fin (n - 1) × Bool} (hx : x ∈ word n u) :
    (x.1.val, x.2) ∈ u := by
  simp only [word, List.mem_filterMap] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  split_ifs at hxy with h
  rw [Option.some.injEq] at hxy
  subst hxy
  exact hy

/-- The word of the inverse of a word with letters indexed by natural numbers. -/
theorem word_invWord (n : ℕ) (u : List (ℕ × Bool)) :
    word n (invWord u) = FreeGroup.invRev (word n u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨i, e⟩ := x
    rw [invWord_cons, word_append, ih]
    by_cases h : i < n - 1
    · rw [word_cons_of_lt n i e u h, word_cons_of_lt n i (!e) [] h, word_nil]
      simp [FreeGroup.invRev]
    · rw [word_cons_of_le n i e u (Nat.not_lt.1 h), word_cons_of_le n i (!e) [] (Nat.not_lt.1 h),
        word_nil, List.append_nil]

/-- The exponent sum of an ascending run. -/
theorem wordExp_word_ascWord {a j : ℕ} (h : a + j ≤ n - 1) :
    wordExp (word n (ascWord a j)) = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ascWord_succ, word_append, wordExp_append, ih (by omega),
      word_cons_of_lt n (a + j) true [] (by omega), word_nil, wordExp_cons, wordExp_nil]
    simp

/-- The exponent sum of a descending run. -/
theorem wordExp_word_descWord {a j : ℕ} (h : a + j ≤ n - 1) :
    wordExp (word n (descWord a j)) = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [descWord_succ, word_cons_of_lt n (a + j) true _ (by omega), wordExp_cons, ih (by omega)]
    simp [add_comm]

/-! ### Lists of crossings -/

/-- The crossings on `n` strands with the indices of the list `L`; indices which are not those
of a crossing are left out. -/
def crossings (n : ℕ) (L : List ℕ) : List (Fin (n - 1)) :=
  L.filterMap fun i => if h : i < n - 1 then some ⟨i, h⟩ else none

theorem crossings_cons_of_lt (n : ℕ) {i : ℕ} (L : List ℕ) (h : i < n - 1) :
    crossings n (i :: L) = ⟨i, h⟩ :: crossings n L := by
  simp [crossings, h]

/-- The positive word of a list of crossings. -/
theorem posWord_crossings (n : ℕ) (L : List ℕ) :
    posWord (crossings n L) = word n (L.map fun i => (i, true)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases h : i < n - 1
    · rw [crossings_cons_of_lt n L h, List.map_cons, word_cons_of_lt n i true _ h, ← ih]
      rfl
    · rw [List.map_cons, word_cons_of_le n i true _ (Nat.not_lt.1 h), ← ih]
      simp [crossings, h]

/-- The word of the inverse letters of a list of crossings. -/
theorem negWord_crossings (n : ℕ) (L : List ℕ) :
    negWord (crossings n L) = word n (L.map fun i => (i, false)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases h : i < n - 1
    · rw [crossings_cons_of_lt n L h, List.map_cons, word_cons_of_lt n i false _ h, ← ih]
      rfl
    · rw [List.map_cons, word_cons_of_le n i false _ (Nat.not_lt.1 h), ← ih]
      simp [crossings, h]

/-- The positive word of a run of crossings is the ascending run. -/
theorem posWord_crossings_range' (n a j : ℕ) :
    posWord (crossings n (List.range' a j)) = word n (ascWord a j) :=
  posWord_crossings n _

/-- The word of the inverse letters of a run of crossings is the inverse of the descending
run. -/
theorem negWord_crossings_range' (n a j : ℕ) :
    negWord (crossings n (List.range' a j)) = word n (invWord (descWord a j)) := by
  rw [negWord_crossings, ← risingNat_false]
  congr 1
  simp [risingNat, List.range'_eq_map_range, Function.comp_def]

/-- The splittings of a run of crossings: the crossing at which it is split has the runs before
and after it on its two sides. -/
theorem crossings_range'_eq_append_cons {a j : ℕ} (h : a + j ≤ n - 1)
    {u₁ u₂ : List (Fin (n - 1))} {x : Fin (n - 1)}
    (hu : crossings n (List.range' a j) = u₁ ++ x :: u₂) :
    ∃ p r, j = p + 1 + r ∧ x.val = a + p ∧ u₁ = crossings n (List.range' a p) ∧
      u₂ = crossings n (List.range' (a + p + 1) r) := by
  induction j generalizing a u₁ with
  | zero => simp [crossings] at hu
  | succ j ih =>
    rw [List.range'_succ, crossings_cons_of_lt n _ (by omega)] at hu
    cases u₁ with
    | nil =>
      rw [List.nil_append, List.cons.injEq] at hu
      obtain ⟨h1, h2⟩ := hu
      exact ⟨0, j, by omega, by rw [← h1]; rfl, rfl, h2.symm⟩
    | cons y u₁ =>
      rw [List.cons_append, List.cons.injEq] at hu
      obtain ⟨h1, h2⟩ := hu
      obtain ⟨p, r, hj, hx, hu₁, hu₂⟩ := ih (a := a + 1) (by omega) h2
      refine ⟨p + 1, r, by omega, by omega, ?_, ?_⟩
      · rw [List.range'_succ, crossings_cons_of_lt n _ (by omega), ← hu₁, h1]
      · rw [hu₂]
        congr 2
        omega

/-! ### Identities in the braid group -/

section Artin

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- The computation in a group behind `evalWord_obstruction`. -/
private theorem obstruction_aux {a₀ A D X E Z z : G} (hDA : Commute D A) (hD0 : Commute D a₀)
    (hBR : D * X = X * E) (h2 : Z * z = a₀ * (A * X)) :
    (a₀⁻¹ * (A * D⁻¹))⁻¹ * (a₀ * (A * X)) = A⁻¹ * (a₀ * Z) * (z * E) := by
  have hc : Commute D (A⁻¹ * a₀ * a₀ * A) :=
    ((hDA.inv_right.mul_right hD0).mul_right hD0).mul_right hDA
  calc (a₀⁻¹ * (A * D⁻¹))⁻¹ * (a₀ * (A * X))
      = D * (A⁻¹ * a₀ * a₀ * A) * X := by group
    _ = A⁻¹ * a₀ * a₀ * A * (D * X) := by rw [hc.eq, mul_assoc]
    _ = A⁻¹ * a₀ * a₀ * A * (X * E) := by rw [hBR]
    _ = A⁻¹ * (a₀ * (a₀ * (A * X))) * E := by group
    _ = A⁻¹ * (a₀ * Z) * (z * E) := by rw [← h2]; group

/-- The braid identity behind the obstruction theory of the construction: for `m = p + 1 + r`,
`(σ_0⁻¹ (σ_1 ⋯ σ_p) (σ_{p+2}⁻¹ ⋯ σ_m⁻¹))⁻¹ σ_0 (σ_1 ⋯ σ_m)` is the product of
`(σ_1 ⋯ σ_p)⁻¹ σ_0 (σ_0 ⋯ σ_{m-1})`, of `σ_m` and of `σ_{m-1} ⋯ σ_{p+1}`. -/
theorem evalWord_obstruction (h : ArtinFamily s M) {p r : ℕ} (hM : p + r + 2 ≤ M) :
    evalWord s (invWord ((0, false) :: (ascWord 1 p ++ invWord (descWord (p + 2) r))) ++
        (0, true) :: ascWord 1 (p + 1 + r)) =
      evalWord s ((invWord (ascWord 1 p) ++ (0, true) :: ascWord 0 (p + 1 + r)) ++
        (p + 1 + r, true) :: descWord (p + 1) r) := by
  simp only [evalWord_append, evalWord_cons, evalWord_invWord, evalWord_ascWord,
    evalWord_descWord, evalLetter_true, evalLetter_false]
  have hDA : Commute (descRun s (p + 2) r) (ascRun s 1 p) :=
    commute_ascRun fun j hj hjp => (commute_descRun fun i hi hir =>
      (h.comm j i (by omega) (by omega) : Commute (s j) (s i))).symm
  have hD0 : Commute (descRun s (p + 2) r) (s 0) :=
    (commute_descRun fun i hi hir =>
      (h.comm 0 i (by omega) (by omega) : Commute (s 0) (s i))).symm
  have hBR : descRun s (p + 2) r * ascRun s (p + 1) (r + 1) =
      ascRun s (p + 1) (r + 1) * descRun s (p + 1) r :=
    (h.ascRun_mul_descRun (a := p + 1) (k := r) (by omega)).symm
  have h1 : ascRun s 1 (p + 1 + r) = ascRun s 1 p * ascRun s (p + 1) (r + 1) := by
    rw [show p + 1 + r = p + (r + 1) by omega, ascRun_add, Nat.add_comm 1 p]
  have h2 : ascRun s 0 (p + 1 + r) * s (p + 1 + r) =
      s 0 * (ascRun s 1 p * ascRun s (p + 1) (r + 1)) := by
    rw [← h1, ← ascRun_succ', ascRun_succ, Nat.zero_add]
  rw [h1]
  exact obstruction_aux hDA hD0 hBR h2

/-- The first generator commutes with a descending run of generators from the third on. -/
theorem commute_zero_descRun (h : ArtinFamily s M) {a r : ℕ} (ha : 2 ≤ a)
    (hM : a + r ≤ M) : Commute (s 0) (descRun s a r) :=
  commute_descRun fun i hi hir => h.comm 0 i (by omega) (by omega)

/-- In the word `σ_0⁻¹ (σ_1 ⋯ σ_p) (σ_{p+2}⁻¹ ⋯ σ_m⁻¹)` the last block can be moved to the
front. -/
theorem evalWord_obstruction_comm (h : ArtinFamily s M) {p r : ℕ} (hM : p + r + 2 ≤ M) :
    evalWord s ((0, false) :: (ascWord 1 p ++ invWord (descWord (p + 2) r))) =
      evalWord s (invWord (descWord (p + 2) r) ++ (0, false) :: ascWord 1 p) := by
  simp only [evalWord_append, evalWord_cons, evalWord_invWord, evalWord_ascWord,
    evalWord_descWord, evalLetter_false]
  have hDA : Commute (descRun s (p + 2) r) (ascRun s 1 p) :=
    commute_ascRun fun j hj hjp => (commute_descRun fun i hi hir =>
      (h.comm j i (by omega) (by omega) : Commute (s j) (s i))).symm
  have hD0 : Commute (s 0) (descRun s (p + 2) r) := commute_zero_descRun h (by omega) (by omega)
  have hc : Commute ((s 0)⁻¹ * ascRun s 1 p) (descRun s (p + 2) r)⁻¹ :=
    (hD0.inv_left.mul_left hDA.symm).inv_right
  rw [← mul_assoc]
  exact hc.eq

end Artin

/-- A crossing in front of a word with letters indexed by natural numbers, as a word. -/
theorem cons_word (n : ℕ) (i : Fin (n - 1)) (e : Bool) (u : List (ℕ × Bool)) :
    (i, e) :: word n u = word n ((i.val, e) :: u) :=
  (word_cons_of_lt n i.val e u i.isLt).symm

/-- A crossing behind a word with letters indexed by natural numbers, as a word. -/
theorem word_append_singleton (n : ℕ) (i : Fin (n - 1)) (e : Bool) (u : List (ℕ × Bool)) :
    word n u ++ [(i, e)] = word n (u ++ [(i.val, e)]) := by
  rw [word_append, word_cons_of_lt n i.val e [] i.isLt, word_nil]

/-- A crossing moves through a word and becomes another crossing, as soon as this holds for the
values in the family of Artin generators. -/
theorem mk_cons_word_eq_mk_word_append {i j : Fin (n - 1)} {u : List (ℕ × Bool)}
    (h : BraidGroup.σNat n i.val * evalWord (BraidGroup.σNat n) u =
      evalWord (BraidGroup.σNat n) u * BraidGroup.σNat n j.val) :
    BraidGroup.mk n (FreeGroup.mk ((i, true) :: word n u)) =
      BraidGroup.mk n (FreeGroup.mk (word n u ++ [(j, true)])) := by
  rw [cons_word, word_append_singleton]
  refine mk_word_eq_of_evalWord_eq ?_
  rw [evalWord_cons, evalWord_append, evalWord_singleton, evalLetter_true, evalLetter_true]
  exact h

/-- The crossing `σ_{j+1}` moves through the word `σ_0 σ_1 ⋯ σ_{l-1}` and becomes `σ_j`. -/
theorem mk_cons_rising_true {l : ℕ} (hl : l ≤ n - 1) {i j : Fin (n - 1)} (hij : i.val = j.val + 1)
    (hi : i.val < l) :
    BraidGroup.mk n (FreeGroup.mk ((i, true) :: rising n 0 l true)) =
      BraidGroup.mk n (FreeGroup.mk (rising n 0 l true ++ [(j, true)])) := by
  rw [← word_risingNat]
  refine mk_cons_word_eq_mk_word_append ?_
  rw [evalWord_risingNat_true, hij]
  exact ((artinFamily_σNat n).ascRun_mul (a := 0) (k := l) (i := j.val) (by omega) (by omega)
    (by omega)).symm

/-- The crossing `σ_{j+1}` moves through the word `σ_0⁻¹ σ_1⁻¹ ⋯ σ_{l-1}⁻¹` and becomes
`σ_j`. -/
theorem mk_cons_rising_false {l : ℕ} (hl : l ≤ n - 1) {i j : Fin (n - 1)}
    (hij : i.val = j.val + 1) (hi : i.val < l) :
    BraidGroup.mk n (FreeGroup.mk ((i, true) :: rising n 0 l false)) =
      BraidGroup.mk n (FreeGroup.mk (rising n 0 l false ++ [(j, true)])) := by
  rw [← word_risingNat]
  refine mk_cons_word_eq_mk_word_append ?_
  rw [evalWord_risingNat_false, hij, mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
  exact ((artinFamily_σNat n).mul_descRun (a := 0) (k := l) (i := j.val) (by omega) (by omega)
    (by omega)).symm

end Symmetrizer

end Soergel
