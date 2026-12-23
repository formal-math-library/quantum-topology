/-
First properties of the elementary ideals of a matrix.
-/
import Canon.RingTheory.MatrixElementaryIdeal
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Properties of the elementary ideals of a matrix

Boundary cases, monotonicity in the index, the case of a square matrix, the cofactor identity
that compares the first elementary ideal of a matrix with the zeroth elementary ideal of the matrix
with one more row, invariance under listing the rows again or adding zero rows, and generation by
the minors taken with increasing rows and columns.
-/

namespace Matrix

variable {m n R : Type*} [CommRing R]

/-- A determinant with a repeated column choice vanishes. -/
theorem det_submatrix_eq_zero_of_not_injective_right {r : ℕ} (A : Matrix m n R) (f : Fin r → m)
    (g : Fin r → n) (hg : ¬ Function.Injective g) : (A.submatrix f g).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hg
  refine det_zero_of_column_eq hne fun k => ?_
  simp [submatrix_apply, hij]

/-- A determinant with a repeated row choice vanishes. -/
theorem det_submatrix_eq_zero_of_not_injective_left {r : ℕ} (A : Matrix m n R) (f : Fin r → m)
    (g : Fin r → n) (hf : ¬ Function.Injective f) : (A.submatrix f g).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf
  refine det_zero_of_row_eq hne ?_
  funext c
  simp [submatrix_apply, hij]

variable [Fintype n]

/-- A minor of size `|n| - k` lies in the `k`-th elementary ideal. -/
theorem det_submatrix_mem_elementaryIdeal (k : ℕ) (A : Matrix m n R)
    (f : Fin (Fintype.card n - k) → m) (g : Fin (Fintype.card n - k) → n) :
    (A.submatrix f g).det ∈ A.elementaryIdeal k :=
  Ideal.subset_span ⟨f, g, rfl⟩

/-- An ideal contains the `k`-th elementary ideal as soon as it contains the minors of size
`|n| - k`. -/
theorem elementaryIdeal_le_iff (k : ℕ) (A : Matrix m n R) (I : Ideal R) :
    A.elementaryIdeal k ≤ I ↔
      ∀ (f : Fin (Fintype.card n - k) → m) (g : Fin (Fintype.card n - k) → n),
        (A.submatrix f g).det ∈ I := by
  constructor
  · intro h f g
    exact h (det_submatrix_mem_elementaryIdeal k A f g)
  · intro h
    refine Ideal.span_le.2 ?_
    rintro x ⟨f, g, rfl⟩
    exact h f g

/-- Minors of any size `r` with `r = |n| - k` lie in the `k`-th elementary ideal. -/
theorem det_submatrix_mem_elementaryIdeal_of_eq {k r : ℕ} (hr : r = Fintype.card n - k)
    (A : Matrix m n R) (f : Fin r → m) (g : Fin r → n) :
    (A.submatrix f g).det ∈ A.elementaryIdeal k := by
  subst hr
  exact det_submatrix_mem_elementaryIdeal k A f g

/-- An ideal contains the `k`-th elementary ideal as soon as it contains the minors of every size
`r` with `r = |n| - k`. -/
theorem elementaryIdeal_le_of_forall (k : ℕ) (A : Matrix m n R) (I : Ideal R)
    (h : ∀ r : ℕ, r = Fintype.card n - k → ∀ (f : Fin r → m) (g : Fin r → n),
      (A.submatrix f g).det ∈ I) :
    A.elementaryIdeal k ≤ I :=
  (elementaryIdeal_le_iff k A I).2 (h _ rfl)

/-- The `k`-th elementary ideal is the whole ring when `k` is at least the number of columns. -/
theorem elementaryIdeal_eq_top (k : ℕ) (A : Matrix m n R) (h : Fintype.card n ≤ k) :
    A.elementaryIdeal k = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  have hr : 0 = Fintype.card n - k := (Nat.sub_eq_zero_of_le h).symm
  have hmem := det_submatrix_mem_elementaryIdeal_of_eq hr A Fin.elim0 Fin.elim0
  rwa [det_isEmpty] at hmem

/-- The `k`-th elementary ideal vanishes when the matrix has fewer than `|n| - k` rows. -/
theorem elementaryIdeal_eq_bot [Fintype m] (k : ℕ) (A : Matrix m n R)
    (h : Fintype.card m < Fintype.card n - k) : A.elementaryIdeal k = ⊥ := by
  refine le_bot_iff.1 ((elementaryIdeal_le_iff k A ⊥).2 fun f g => ?_)
  have hf : ¬ Function.Injective f := by
    intro hf
    have := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf
  rw [Ideal.mem_bot]
  refine det_zero_of_row_eq hne ?_
  funext c
  simp [submatrix_apply, hij]

/-- The elementary ideals increase with the index: `E_k(A) ≤ E_{k+1}(A)`. -/
theorem elementaryIdeal_mono_succ (k : ℕ) (A : Matrix m n R) :
    A.elementaryIdeal k ≤ A.elementaryIdeal (k + 1) := by
  refine elementaryIdeal_le_of_forall k A _ fun r hr f g => ?_
  cases r with
  | zero =>
    rw [elementaryIdeal_eq_top (k + 1) A (by omega)]
    exact Submodule.mem_top
  | succ r =>
    rw [det_succ_row_zero]
    refine Submodule.sum_mem _ fun j _ => ?_
    refine Ideal.mul_mem_left _ _ ?_
    have hr' : r = Fintype.card n - (k + 1) := by omega
    exact det_submatrix_mem_elementaryIdeal_of_eq hr' A (f ∘ Fin.succ) (g ∘ j.succAbove)

/-- The elementary ideals increase with the index. -/
theorem elementaryIdeal_mono {k l : ℕ} (h : k ≤ l) (A : Matrix m n R) :
    A.elementaryIdeal k ≤ A.elementaryIdeal l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (elementaryIdeal_mono_succ _ A)

/-- For a matrix with as many rows as columns, the zeroth elementary ideal is generated by the
determinant (computed after identifying the rows with the columns by a bijection `e`). -/
theorem elementaryIdeal_zero_of_equiv [DecidableEq n] (A : Matrix m n R) (e : m ≃ n) :
    A.elementaryIdeal 0 = Ideal.span {(A.submatrix e.symm id).det} := by
  classical
  set B : Matrix n n R := A.submatrix e.symm id with hB
  apply le_antisymm
  · refine elementaryIdeal_le_of_forall 0 A _ fun r hr f g => ?_
    have hr' : r = Fintype.card n := by omega
    by_cases hg : Function.Injective g
    · by_cases hf : Function.Injective f
      · have hcard : Fintype.card (Fin r) = Fintype.card n := by rw [Fintype.card_fin, hr']
        have hgb : Function.Bijective g :=
          (Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hcard⟩
        have hfb : Function.Bijective (e ∘ f) :=
          (Fintype.bijective_iff_injective_and_card _).2 ⟨e.injective.comp hf, hcard⟩
        let F : Fin r ≃ n := Equiv.ofBijective _ hfb
        let Gq : Fin r ≃ n := Equiv.ofBijective _ hgb
        have hF : ∀ x, e (f (F.symm x)) = x := fun x => F.apply_symm_apply x
        have h1 : A.submatrix f g = (B.submatrix F F).submatrix id (Gq.trans F.symm) := by
          ext i j
          simp only [hB, submatrix_apply, id, Equiv.trans_apply]
          change A (f i) (g j) = A (e.symm (e (f i))) (e (f (F.symm (g j))))
          rw [hF, Equiv.symm_apply_apply]
        rw [h1, det_permute', det_submatrix_equiv_self]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [det_submatrix_eq_zero_of_not_injective_left A f g hf]
        exact Submodule.zero_mem _
    · rw [det_submatrix_eq_zero_of_not_injective_right A f g hg]
      exact Submodule.zero_mem _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    let u : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
    have h1 : B = (A.submatrix (e.symm ∘ u) u).submatrix u.symm u.symm := by
      ext i j
      simp [hB, submatrix_apply]
    have h2 : B.det = (A.submatrix (e.symm ∘ u) u).det := by
      rw [h1, det_submatrix_equiv_self]
    rw [SetLike.mem_coe, h2]
    exact det_submatrix_mem_elementaryIdeal_of_eq (by omega) A _ _

/-- For a square matrix the zeroth elementary ideal is generated by the determinant. -/
theorem elementaryIdeal_zero_square [DecidableEq n] (A : Matrix n n R) :
    A.elementaryIdeal 0 = Ideal.span {A.det} := by
  have h := elementaryIdeal_zero_of_equiv A (Equiv.refl n)
  simpa using h

section Cofactor

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- If a square matrix kills a vector, its determinant kills every entry of the vector. -/
theorem det_mul_eq_zero_of_mulVec_eq_zero (C : Matrix l l R) (w : l → R) (h : C *ᵥ w = 0) (i : l) :
    C.det * w i = 0 := by
  have h1 : C.adjugate *ᵥ (C *ᵥ w) = C.det • w := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [h, mulVec_zero] at h1
  have h2 := congrFun h1 i
  simpa using h2.symm

/-- If a square matrix with rows and columns indexed by `0, …, r` sends a vector `w` to the first
basis vector, then `det C * w 0` is the minor of `C` obtained by deleting the first row and the
first column. -/
theorem det_mul_eq_det_submatrix_succ {r : ℕ} (C : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (w : Fin (r + 1) → R) (h : C *ᵥ w = Pi.single 0 1) :
    C.det * w 0 = (C.submatrix Fin.succ Fin.succ).det := by
  have h1 : C.adjugate *ᵥ (C *ᵥ w) = C.det • w := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [h, mulVec_single_one] at h1
  have h2 := congrFun h1 0
  rw [Pi.smul_apply, smul_eq_mul] at h2
  rw [← h2]
  change C.adjugate 0 0 = _
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_zero]

/-- A matrix with `n` rows and `n + 1` columns that kills a vector `w`: the signed determinants
`(-1) ^ j * det A_j` left after deleting the column `j` are proportional to the entries of `w`. -/
theorem det_submatrix_succAbove_mul_eq_of_mulVec_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) R) (w : Fin (n + 1) → R) (h : A *ᵥ w = 0)
    (j₀ j₁ : Fin (n + 1)) :
    (-1) ^ (j₀ : ℕ) * (A.submatrix id j₀.succAbove).det * w j₁ =
      (-1) ^ (j₁ : ℕ) * (A.submatrix id j₁.succAbove).det * w j₀ := by
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i => Fin.cases (motive := fun _ => Fin (n + 1) → R) (Pi.single j₀ 1)
      (fun i' => A i') i with hB
  have hB0 : ∀ j, B 0 j = (Pi.single j₀ 1 : Fin (n + 1) → R) j := fun j => rfl
  have hBs : ∀ i j, B (Fin.succ i) j = A i j := fun i j => rfl
  have hsub : ∀ j : Fin (n + 1), B.submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
    intro j
    ext a b
    exact hBs a _
  have hdet : B.det = (-1) ^ (j₀ : ℕ) * (A.submatrix id j₀.succAbove).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single j₀]
    · rw [hsub, hB0, Pi.single_eq_same, mul_one]
    · intro b _ hb
      rw [hB0, Pi.single_eq_of_ne hb, mul_zero, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j₀) hj
  have hBw : B *ᵥ w = w j₀ • Pi.single 0 1 := by
    ext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [Matrix.mulVec, dotProduct, hB0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one]
      rw [Finset.sum_eq_single j₀]
      · rw [Pi.single_eq_same, one_mul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_mul]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj
    · have hi := congrFun h i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, hBs, hi, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero]
  have h1 : B.adjugate *ᵥ (B *ᵥ w) = B.det • w := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [hBw, mulVec_smul, mulVec_single_one] at h1
  have h2 := congrFun h1 j₁
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hdet] at h2
  have h3 : B.adjugate j₁ 0 = (-1) ^ (j₁ : ℕ) * (A.submatrix id j₁.succAbove).det := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    have : B.submatrix (Fin.succAbove 0) j₁.succAbove = A.submatrix id j₁.succAbove := by
      rw [← hsub]
      ext a b
      simp [Fin.succAbove_zero]
    rw [this]
    simp
  change w j₀ * B.adjugate j₁ 0 = _ at h2
  rw [h3] at h2
  rw [← h2]
  ring

end Cofactor

/-- The matrix `A` with one more row `v`, indexed by `none`. -/
def withRow {m n R : Type*} (v : n → R) (A : Matrix m n R) : Matrix (Option m) n R :=
  Matrix.of fun o => Option.elim o v A

omit [CommRing R] [Fintype n] in
theorem withRow_none (v : n → R) (A : Matrix m n R) : withRow v A none = v := rfl

omit [CommRing R] [Fintype n] in
theorem withRow_some (v : n → R) (A : Matrix m n R) (i : m) : withRow v A (some i) = A i := rfl

/-- Cofactor identity, first half: if `A s = 0` and `v ⬝ s = 1`, every minor of size `|n| - 1` of
`A` is a multiple of a minor of size `|n|` of the matrix `A` with the row `v` added. -/
theorem elementaryIdeal_one_le_zero_withRow (A : Matrix m n R) (v s : n → R)
    (hAs : A *ᵥ s = 0) (hvs : v ⬝ᵥ s = 1) :
    A.elementaryIdeal 1 ≤ (withRow v A).elementaryIdeal 0 := by
  classical
  refine elementaryIdeal_le_of_forall 1 A _ fun r hr f g => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
  · rw [elementaryIdeal_eq_top 0 _ (by omega)]
    exact Submodule.mem_top
  · by_cases hg : Function.Injective g
    · have hr1 : r + 1 = Fintype.card n := by omega
      have hns : ¬ Function.Surjective g := by
        intro hs
        have := Fintype.card_le_of_surjective g hs
        rw [Fintype.card_fin] at this
        omega
      obtain ⟨a₀, ha₀⟩ := not_forall.1 hns
      have ha₀' : a₀ ∉ Set.range g := fun ⟨i, hi⟩ => ha₀ ⟨i, hi⟩
      have hg' : Function.Injective (Fin.cons a₀ g : Fin (r + 1) → n) :=
        Fin.cons_injective_of_injective ha₀' hg
      have hg'b : Function.Bijective (Fin.cons a₀ g : Fin (r + 1) → n) :=
        (Fintype.bijective_iff_injective_and_card _).2 ⟨hg', by rw [Fintype.card_fin, hr1]⟩
      set g' : Fin (r + 1) → n := Fin.cons a₀ g with hg'def
      set f' : Fin (r + 1) → Option m := Fin.cons none (fun i => some (f i)) with hf'def
      set C : Matrix (Fin (r + 1)) (Fin (r + 1)) R := (withRow v A).submatrix f' g' with hCdef
      have hC : C *ᵥ (s ∘ g') = Pi.single 0 1 := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · have h1 : (C *ᵥ (s ∘ g')) 0 = ∑ j, v (g' j) * s (g' j) := rfl
          rw [h1, Function.Bijective.sum_comp hg'b (fun a => v a * s a)]
          simpa [dotProduct] using hvs
        · have h1 : (C *ᵥ (s ∘ g')) i.succ = ∑ j, A (f i) (g' j) * s (g' j) := rfl
          rw [h1, Function.Bijective.sum_comp hg'b (fun a => A (f i) a * s a)]
          have h2 := congrFun hAs (f i)
          simpa [mulVec, dotProduct, Fin.succ_ne_zero] using h2
      have key := det_mul_eq_det_submatrix_succ C (s ∘ g') hC
      have hsub : C.submatrix Fin.succ Fin.succ = A.submatrix f g := by
        ext i j
        rfl
      rw [hsub] at key
      rw [← key]
      exact Ideal.mul_mem_right _ _
        (det_submatrix_mem_elementaryIdeal_of_eq (by omega) (withRow v A) f' g')
    · rw [det_submatrix_eq_zero_of_not_injective_right A f g hg]
      exact Submodule.zero_mem _

/-- Cofactor identity, second half: if `A s = 0` and `v ⬝ s = 1`, every minor of size `|n|` of
the matrix `A` with the row `v` added lies in the ideal of the minors of size `|n| - 1` of `A`. -/
theorem elementaryIdeal_zero_withRow_le_one (A : Matrix m n R) (v s : n → R)
    (hAs : A *ᵥ s = 0) (hvs : v ⬝ᵥ s = 1) :
    (withRow v A).elementaryIdeal 0 ≤ A.elementaryIdeal 1 := by
  classical
  refine elementaryIdeal_le_of_forall 0 _ _ fun r hr f g => ?_
  by_cases hg : Function.Injective g
  · have hgb : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨hg, by rw [Fintype.card_fin]; omega⟩
    by_cases hnone : ∃ i₀, f i₀ = none
    · obtain ⟨i₀, hi₀⟩ := hnone
      cases r with
      | zero => exact i₀.elim0
      | succ r =>
        by_cases h2 : ∃ i₁, i₁ ≠ i₀ ∧ f i₁ = none
        · obtain ⟨i₁, hne, hi₁⟩ := h2
          have h0 : ((withRow v A).submatrix f g).det = 0 := by
            refine det_zero_of_row_eq hne ?_
            funext c
            simp [submatrix_apply, hi₀, hi₁]
          rw [h0]
          exact Submodule.zero_mem _
        · have h2' : ∀ i, i ≠ i₀ → f i ≠ none := fun i hi hn => h2 ⟨i, hi, hn⟩
          have h3 : ∀ i : Fin r, ∃ a, f (i₀.succAbove i) = some a := fun i =>
            Option.ne_none_iff_exists'.1 (h2' _ (Fin.succAbove_ne i₀ i))
          choose f'' hf'' using h3
          rw [det_succ_row _ i₀]
          refine Submodule.sum_mem _ fun j _ => ?_
          refine Ideal.mul_mem_left _ _ ?_
          have h4 : ((withRow v A).submatrix f g).submatrix i₀.succAbove j.succAbove =
              A.submatrix f'' (g ∘ j.succAbove) := by
            ext a b
            simp [submatrix_apply, hf'', withRow_some]
          rw [h4]
          exact det_submatrix_mem_elementaryIdeal_of_eq (by omega) A _ _
    · have h3 : ∀ i : Fin r, ∃ a, f i = some a := fun i =>
        Option.ne_none_iff_exists'.1 fun hn => hnone ⟨i, hn⟩
      choose f' hf' using h3
      have h4 : (withRow v A).submatrix f g = A.submatrix f' g := by
        ext a b
        simp [submatrix_apply, hf', withRow_some]
      rw [h4]
      have h5 : (A.submatrix f' g) *ᵥ (s ∘ g) = 0 := by
        funext i
        have h1 : ((A.submatrix f' g) *ᵥ (s ∘ g)) i = ∑ j, A (f' i) (g j) * s (g j) := rfl
        rw [h1, Function.Bijective.sum_comp hgb (fun a => A (f' i) a * s a)]
        have h2 := congrFun hAs (f' i)
        simpa [mulVec, dotProduct] using h2
      have h6 : ∀ a, (A.submatrix f' g).det * s a = 0 := by
        intro a
        obtain ⟨j, rfl⟩ := hgb.2 a
        exact det_mul_eq_zero_of_mulVec_eq_zero _ _ h5 j
      have h7 : (A.submatrix f' g).det = 0 := by
        have h8 : (A.submatrix f' g).det = (A.submatrix f' g).det * (v ⬝ᵥ s) := by
          rw [hvs, mul_one]
        rw [h8, dotProduct, Finset.mul_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [mul_left_comm, h6, mul_zero]
      rw [h7]
      exact Submodule.zero_mem _
  · rw [det_submatrix_eq_zero_of_not_injective_right _ f g hg]
    exact Submodule.zero_mem _

/-- Cofactor identity: if `A s = 0` and `v ⬝ s = 1`, the first elementary ideal of `A` is the
zeroth elementary ideal of the matrix `A` with the row `v` added. -/
theorem elementaryIdeal_one_eq_zero_withRow (A : Matrix m n R) (v s : n → R)
    (hAs : A *ᵥ s = 0) (hvs : v ⬝ᵥ s = 1) :
    A.elementaryIdeal 1 = (withRow v A).elementaryIdeal 0 :=
  le_antisymm (elementaryIdeal_one_le_zero_withRow A v s hAs hvs)
    (elementaryIdeal_zero_withRow_le_one A v s hAs hvs)

/-- If `A s = 0`, `v ⬝ s = 1` and `A` has one row less than it has columns, the first elementary
ideal of `A` is principal, generated by the determinant of `A` with the row `v` added. -/
theorem elementaryIdeal_one_eq_span_det [DecidableEq n] (A : Matrix m n R) (v s : n → R)
    (hAs : A *ᵥ s = 0) (hvs : v ⬝ᵥ s = 1) (e : Option m ≃ n) :
    A.elementaryIdeal 1 = Ideal.span {((withRow v A).submatrix e.symm id).det} := by
  rw [elementaryIdeal_one_eq_zero_withRow A v s hAs hvs, elementaryIdeal_zero_of_equiv _ e]

/-- Choosing rows of a matrix, with repetitions allowed, does not enlarge its elementary ideals. -/
theorem elementaryIdeal_submatrix_le {m' : Type*} (k : ℕ) (A : Matrix m n R) (e : m' → m) :
    (A.submatrix e id).elementaryIdeal k ≤ A.elementaryIdeal k :=
  (elementaryIdeal_le_iff k _ _).2 fun f g => det_submatrix_mem_elementaryIdeal k A (e ∘ f) g

/-- Listing the rows of a matrix in another way, with repetitions allowed, does not change its
elementary ideals. -/
theorem elementaryIdeal_submatrix_of_surjective {m' : Type*} (k : ℕ) (A : Matrix m n R)
    (e : m' → m) (he : Function.Surjective e) :
    (A.submatrix e id).elementaryIdeal k = A.elementaryIdeal k := by
  refine le_antisymm (elementaryIdeal_submatrix_le k A e) ?_
  refine (elementaryIdeal_le_iff k _ _).2 fun f g => ?_
  obtain ⟨s, hs⟩ := he.hasRightInverse
  have h : A.submatrix f g = (A.submatrix e id).submatrix (s ∘ f) g := by
    ext i j
    simp [submatrix_apply, hs (f i)]
  rw [h]
  exact det_submatrix_mem_elementaryIdeal k _ _ _

/-- Adding a zero row (a trivial relation) does not change the elementary ideals. -/
theorem elementaryIdeal_withRow_zero (k : ℕ) (A : Matrix m n R) :
    (withRow 0 A).elementaryIdeal k = A.elementaryIdeal k := by
  apply le_antisymm
  · refine (elementaryIdeal_le_iff k _ _).2 fun f g => ?_
    by_cases hnone : ∃ i₀, f i₀ = none
    · obtain ⟨i₀, hi₀⟩ := hnone
      have h0 : ((withRow 0 A).submatrix f g).det = 0 := by
        refine det_eq_zero_of_row_eq_zero i₀ fun j => ?_
        simp [submatrix_apply, hi₀, withRow_none]
      rw [h0]
      exact Submodule.zero_mem _
    · have h3 : ∀ i, ∃ a, f i = some a := fun i =>
        Option.ne_none_iff_exists'.1 fun hn => hnone ⟨i, hn⟩
      choose f' hf' using h3
      have h4 : (withRow 0 A).submatrix f g = A.submatrix f' g := by
        ext a b
        simp [submatrix_apply, hf', withRow_some]
      rw [h4]
      exact det_submatrix_mem_elementaryIdeal k A f' g
  · exact elementaryIdeal_submatrix_le k (withRow 0 A) some

/-- When `|n| - k = 1`, the `k`-th elementary ideal is generated by the entries of the matrix. -/
theorem elementaryIdeal_eq_span_entries (k : ℕ) (A : Matrix m n R) (h : Fintype.card n = k + 1) :
    A.elementaryIdeal k = Ideal.span (Set.range fun p : m × n => A p.1 p.2) := by
  apply le_antisymm
  · refine elementaryIdeal_le_of_forall k A _ fun r hr f g => ?_
    have hr1 : r = 1 := by omega
    subst hr1
    rw [det_fin_one]
    exact Ideal.subset_span ⟨(f 0, g 0), rfl⟩
  · rw [Ideal.span_le]
    rintro x ⟨p, rfl⟩
    have hmem := det_submatrix_mem_elementaryIdeal_of_eq (k := k) (r := 1) (by omega) A
      (fun _ => p.1) (fun _ => p.2)
    rwa [det_fin_one] at hmem

/-- The `k`-th elementary ideal is generated by the minors of size `|n| - k` in the strict sense:
the determinants of the submatrices on `|n| - k` rows and `|n| - k` columns, each taken in
increasing order. -/
theorem elementaryIdeal_eq_span_minors [LinearOrder m] [LinearOrder n] (k : ℕ)
    (A : Matrix m n R) :
    A.elementaryIdeal k = Ideal.span {x | ∃ (f : Fin (Fintype.card n - k) ↪o m)
      (g : Fin (Fintype.card n - k) ↪o n), x = (A.submatrix f g).det} := by
  apply le_antisymm
  · refine (elementaryIdeal_le_iff k A _).2 fun f g => ?_
    by_cases hg : Function.Injective g
    · by_cases hf : Function.Injective f
      · set σ := Tuple.sort f with hσ
        set τ := Tuple.sort g with hτ
        have hfm : StrictMono (f ∘ σ) :=
          (Tuple.monotone_sort f).strictMono_of_injective (hf.comp σ.injective)
        have hgm : StrictMono (g ∘ τ) :=
          (Tuple.monotone_sort g).strictMono_of_injective (hg.comp τ.injective)
        have h1 : A.submatrix f g =
            ((A.submatrix (f ∘ σ) (g ∘ τ)).submatrix σ.symm id).submatrix id τ.symm := by
          ext i j
          simp [submatrix_apply]
        rw [h1, det_permute', det_permute]
        refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ?_))
        exact ⟨OrderEmbedding.ofStrictMono _ hfm, OrderEmbedding.ofStrictMono _ hgm, rfl⟩
      · rw [det_submatrix_eq_zero_of_not_injective_left A f g hf]
        exact Submodule.zero_mem _
    · rw [det_submatrix_eq_zero_of_not_injective_right A f g hg]
      exact Submodule.zero_mem _
  · rw [Ideal.span_le]
    rintro x ⟨f, g, rfl⟩
    exact det_submatrix_mem_elementaryIdeal k A f g

/-- If a matrix `A` with `n` rows and `n + 1` columns kills a vector `s` whose entry `s j₀` is a
unit, its first elementary ideal is principal, generated by the determinant of `A` with the column
`j₀` deleted. -/
theorem elementaryIdeal_one_eq_span_det_succAbove {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) R)
    (s : Fin (n + 1) → R) (hAs : A *ᵥ s = 0) (j₀ : Fin (n + 1)) (hj₀ : IsUnit (s j₀)) :
    A.elementaryIdeal 1 = Ideal.span {(A.submatrix id j₀.succAbove).det} := by
  obtain ⟨u, hu⟩ := hj₀
  set v : Fin (n + 1) → R := Pi.single j₀ (↑u⁻¹ : R) with hv
  have hvs : v ⬝ᵥ s = 1 := by
    rw [hv, single_dotProduct, ← hu, Units.inv_mul]
  rw [elementaryIdeal_one_eq_span_det A v s hAs hvs (finSuccEquiv n).symm]
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    (withRow v A).submatrix (finSuccEquiv n).symm.symm id with hBdef
  have hB0 : ∀ j, B 0 j = v j := fun j => by
    rw [hBdef, submatrix_apply, Equiv.symm_symm, finSuccEquiv_zero]
    rfl
  have hBs : ∀ (i : Fin n) (j), B i.succ j = A i j := fun i j => by
    rw [hBdef, submatrix_apply, Equiv.symm_symm, finSuccEquiv_succ]
    rfl
  rw [det_succ_row_zero, Finset.sum_eq_single j₀]
  · have hsub : B.submatrix Fin.succ j₀.succAbove = A.submatrix id j₀.succAbove := by
      ext i j
      rw [submatrix_apply, submatrix_apply, hBs, id]
    rw [hsub, hB0, hv, Pi.single_eq_same]
    have hunit : IsUnit ((-1 : R) ^ (j₀ : ℕ) * (↑u⁻¹ : R)) :=
      (IsUnit.pow _ isUnit_one.neg).mul u⁻¹.isUnit
    exact Ideal.span_singleton_mul_left_unit hunit _
  · intro j _ hj
    rw [hB0, hv, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

end Matrix
