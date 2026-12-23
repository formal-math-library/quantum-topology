/-
The classical limit `Q = 1` of the Verma-type state sum of a braid word.
-/
import Canon.Lemmas.MelvinMorton.Filtration
import Canon.Lemmas.Matrix.MacMahon

/-!
# The classical limit of the state sum

At `Q = 1` the amplitude of a word is a matrix coefficient of the algebra substitution
`x i ↦ ∑ j, B i j * x j` on polynomials, `B` the product of the Burau blocks of the crossings;
MacMahon's master theorem then evaluates the state sum as the inverse of a determinant, modulo
powers of `(t - 1)`.

## Main definitions

* `MelvinMorton.wordMatrix`: the matrix of a word at `Q = 1`.

## Main results

* `MelvinMorton.ampOf_eq_coeff`: amplitudes are coefficients of a linear substitution.
-/

namespace MelvinMorton

universe u v

open MvPolynomial

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {R : Type v} [CommRing R]

/-- The exponent vector with the entries of a labelling. -/
noncomputable abbrev expo (s : ι → ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm s

omit [DecidableEq ι] in
/-- The monomial of a labelling is the product of the powers of the variables. -/
theorem monomial_expo (s : ι → ℕ) :
    (monomial (expo s) (1 : R)) = ∏ i, (X i : MvPolynomial ι R) ^ s i := by
  classical
  have h : Finsupp.indicator Finset.univ (fun i _ => s i) = expo s := by
    ext i
    simp [expo]
  rw [prod_X_pow, h]

/-- The coefficients of the monomial of a labelling. -/
theorem coeff_expo_monomial_expo (s v : ι → ℕ) :
    coeff (expo s) (monomial (expo v) (1 : R)) = if v = s then 1 else 0 := by
  rw [coeff_monomial]
  simp only [expo, EmbeddingLike.apply_eq_iff_eq]

omit [Fintype ι] in
/-- A labelling changed at two different positions is determined by the two new labels and
the labels at the other positions. -/
theorem update_update_eq_iff {p q : ι} (hpq : p ≠ q) (s u : ι → ℕ) (x y : ℕ) :
    Function.update (Function.update s p x) q y = u ↔
      u p = x ∧ u q = y ∧ ∀ i, i ≠ p → i ≠ q → u i = s i := by
  constructor
  · rintro rfl
    refine ⟨by simp [hpq], by simp, fun i h1 h2 => by simp [h1, h2]⟩
  · rintro ⟨h1, h2, h3⟩
    funext i
    by_cases hq : i = q
    · subst hq
      simp [h2]
    · by_cases hp : i = p
      · subst hp
        simp [hq, h1]
      · simp [hq, hp, h3 i hp hq]

/-- The matrix of the substitution `x p ↦ α * x p + β * x q`, `x q ↦ x p` that fixes the other
variables. -/
def elemMatrix (p q : ι) (α β : R) : Matrix ι ι R :=
  Matrix.of fun i j =>
    if i = p then (if j = p then α else if j = q then β else 0)
    else if i = q then (if j = p then 1 else 0)
    else if i = j then 1 else 0

/-- The row form of `elemMatrix p q α β` at `p`. -/
theorem toMvPolynomial_elemMatrix_left {p q : ι} (hpq : p ≠ q) (α β : R) :
    (elemMatrix p q α β).toMvPolynomial p = C α * X p + C β * X q := by
  rw [Matrix.toMvPolynomial_eq_sum_C_mul_X,
    Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq]
  · simp [elemMatrix, hpq.symm]
  · intro j _ hj
    simp [elemMatrix, hj.1, hj.2]

/-- The row form of `elemMatrix p q α β` at `q`. -/
theorem toMvPolynomial_elemMatrix_right {p q : ι} (hpq : p ≠ q) (α β : R) :
    (elemMatrix p q α β).toMvPolynomial q = X p := by
  rw [Matrix.toMvPolynomial_eq_sum_C_mul_X, Finset.sum_eq_single p]
  · simp [elemMatrix, hpq.symm]
  · intro j _ hj
    simp [elemMatrix, hpq.symm, hj]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The row form of `elemMatrix p q α β` at a position other than `p` and `q`. -/
theorem toMvPolynomial_elemMatrix_of_ne {p q i : ι} (α β : R) (hp : i ≠ p) (hq : i ≠ q) :
    (elemMatrix p q α β).toMvPolynomial i = X i := by
  rw [Matrix.toMvPolynomial_eq_sum_C_mul_X, Finset.sum_eq_single i]
  · simp [elemMatrix, hp, hq]
  · intro j _ hj
    simp [elemMatrix, hp, hq, Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The image of a monomial under the substitution of `elemMatrix p q α β`, by the binomial
theorem. -/
theorem bind₁_elemMatrix_monomial {p q : ι} (hpq : p ≠ q) (α β : R) (u : ι → ℕ) :
    bind₁ (elemMatrix p q α β).toMvPolynomial (monomial (expo u) 1) =
      ∑ j ∈ Finset.range (u p + 1), C (α ^ j * β ^ (u p - j) * ((u p).choose j : R)) *
        monomial (expo (Function.update (Function.update u p (j + u q)) q (u p - j))) 1 := by
  have hq : q ∈ (Finset.univ : Finset ι).erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [monomial_expo, map_prod]
  simp only [map_pow, bind₁_X_right]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), ← Finset.mul_prod_erase _ _ hq,
    toMvPolynomial_elemMatrix_left hpq, toMvPolynomial_elemMatrix_right hpq, add_pow,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [monomial_expo, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase _ _ hq]
  have hrest : ∏ i ∈ ((Finset.univ : Finset ι).erase p).erase q,
        (elemMatrix p q α β).toMvPolynomial i ^ u i
      = ∏ i ∈ ((Finset.univ : Finset ι).erase p).erase q, (X i : MvPolynomial ι R) ^
          (Function.update (Function.update u p (j + u q)) q (u p - j)) i :=
    Finset.prod_congr rfl fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hi
      have h3 := (Finset.mem_erase.mp h2).1
      rw [toMvPolynomial_elemMatrix_of_ne α β h3 h1, Function.update_of_ne h1,
        Function.update_of_ne h3]
  rw [hrest, Function.update_self, Function.update_of_ne hpq, Function.update_self]
  simp only [mul_pow, ← C_pow, map_mul, map_natCast, pow_add]
  ring

/-- The coefficients of the substitution of `elemMatrix p q α β`: the coefficient at the
labelling `s` is a sum over the number `n` of units moved from `p` to `q`. -/
theorem coeff_bind₁_elemMatrix {p q : ι} (hpq : p ≠ q) (α β : R) (P : MvPolynomial ι R)
    (s : ι → ℕ) :
    coeff (expo s) (bind₁ (elemMatrix p q α β).toMvPolynomial P) =
      ∑ n ∈ Finset.range (s p + 1), β ^ s q * ((s q + n).choose n : R) * α ^ n *
        coeff (expo (Function.update (Function.update s p (s q + n)) q (s p - n))) P := by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, coeff_add, h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_add, mul_add]
  | monomial v a =>
    obtain ⟨u, rfl⟩ : ∃ u : ι → ℕ, expo u = v := ⟨v, Finsupp.equivFunOnFinite.symm_apply_apply v⟩
    have hmon : monomial (expo u) a = C a * monomial (expo u) (1 : R) := by
      rw [C_mul_monomial, mul_one]
    rw [hmon, map_mul, bind₁_C_right, coeff_C_mul, bind₁_elemMatrix_monomial hpq, coeff_sum,
      Finset.mul_sum]
    simp only [coeff_C_mul, coeff_expo_monomial_expo]
    set T1 : ℕ → R := fun j => a * (α ^ j * β ^ (u p - j) * ((u p).choose j : R) *
      if Function.update (Function.update u p (j + u q)) q (u p - j) = s then 1 else 0) with hT1
    set T2 : ℕ → R := fun n => β ^ s q * ((s q + n).choose n : R) * α ^ n *
      (a * if u = Function.update (Function.update s p (s q + n)) q (s p - n) then 1 else 0)
      with hT2
    have hA : ∀ j, j ≤ s p → T1 j = T2 j := by
      intro j hj
      simp only [hT1, hT2]
      by_cases hc : u = Function.update (Function.update s p (s q + j)) q (s p - j)
      · have hc' := (update_update_eq_iff hpq s u _ _).mp hc.symm
        have h1 : Function.update (Function.update u p (j + u q)) q (u p - j) = s := by
          rw [update_update_eq_iff hpq]
          refine ⟨by omega, by omega, fun i hp hq => (hc'.2.2 i hp hq).symm⟩
        rw [if_pos hc, if_pos h1, hc'.1, Nat.add_sub_cancel]
        ring
      · have h1 : ¬ (j ≤ u p ∧
            Function.update (Function.update u p (j + u q)) q (u p - j) = s) := by
          rintro ⟨hju, h1⟩
          have h1' := (update_update_eq_iff hpq u s _ _).mp h1
          refine hc (Eq.symm ?_)
          rw [update_update_eq_iff hpq]
          refine ⟨by omega, by omega, fun i hp hq => (h1'.2.2 i hp hq).symm⟩
        rw [if_neg hc]
        by_cases hju : j ≤ u p
        · rw [if_neg fun h => h1 ⟨hju, h⟩]
          ring
        · rw [Nat.choose_eq_zero_of_lt (not_le.mp hju)]
          simp
    have hB : ∀ j, s p < j → T1 j = 0 := by
      intro j hj
      simp only [hT1]
      rw [if_neg, mul_zero, mul_zero]
      intro h1
      have h1' := (update_update_eq_iff hpq u s _ _).mp h1
      omega
    have hC : ∀ j, u p < j → T1 j = 0 := by
      intro j hj
      simp only [hT1]
      rw [Nat.choose_eq_zero_of_lt hj]
      simp
    calc ∑ j ∈ Finset.range (u p + 1), T1 j
        = ∑ j ∈ Finset.range (u p + s p + 1), T1 j :=
          Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj =>
            hC j (by simpa using hj)
      _ = ∑ j ∈ Finset.range (s p + 1), T1 j :=
          (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj =>
            hB j (by simpa using hj)).symm
      _ = ∑ n ∈ Finset.range (s p + 1), T2 n :=
          Finset.sum_congr rfl fun j hj => hA j (by simpa [Nat.lt_succ_iff] using hj)

/-- The position that loses units at a crossing: `left` for a positive crossing, `right` for
a negative one. -/
def Crossing.src (c : Crossing ι) : ι := if c.pos then c.left else c.right

/-- The position that gains units at a crossing: `right` for a positive crossing, `left` for
a negative one. -/
def Crossing.tgt (c : Crossing ι) : ι := if c.pos then c.right else c.left

omit [DecidableEq ι] [Fintype ι] in
/-- The two positions of a crossing differ. -/
theorem Crossing.src_ne_tgt (c : Crossing ι) : c.src ≠ c.tgt := by
  unfold Crossing.src Crossing.tgt
  split_ifs
  · exact c.ne
  · exact c.ne.symm

omit [DecidableEq ι] [Fintype ι] in
/-- The number of units that a crossing can move is the label of the position that loses
them. -/
theorem Crossing.bound_eq (c : Crossing ι) (s : ι → ℕ) : c.bound s = s c.src := by
  unfold Crossing.bound Crossing.src
  split_ifs <;> rfl

omit [Fintype ι] in
/-- The labelling after a crossing, in terms of the positions that lose and gain units. -/
theorem Crossing.move_eq (c : Crossing ι) (s : ι → ℕ) (n : ℕ) :
    c.move s n =
      Function.update (Function.update s c.src (s c.tgt + n)) c.tgt (s c.src - n) := by
  unfold Crossing.move Crossing.src Crossing.tgt
  split_ifs
  · rfl
  · rw [Function.update_comm c.ne.symm]

/-- The matrix of the substitution `x src ↦ α * x src + β * x tgt`, `x tgt ↦ x src` at a
crossing. -/
def Crossing.linMatrix (α β : R) (c : Crossing ι) : Matrix ι ι R :=
  elemMatrix c.src c.tgt α β

/-- The weights of a crossing for the substitution of `Crossing.linMatrix α β`: with `l` the
label of the position that gains units, `β ^ l * (l + n choose n) * α ^ n`. -/
def Crossing.linWeight (α β : R) (c : Crossing ι) (s : ι → ℕ) (n : ℕ) : R :=
  β ^ s c.tgt * ((s c.tgt + n).choose n : R) * α ^ n

/-- The weights `Crossing.linWeight α β` are the coefficients of the substitution of
`Crossing.linMatrix α β`. -/
theorem Crossing.coeff_bind₁_linMatrix (α β : R) (c : Crossing ι) (P : MvPolynomial ι R)
    (s : ι → ℕ) :
    coeff (expo s) (bind₁ (c.linMatrix α β).toMvPolynomial P) =
      ∑ n ∈ Finset.range (c.bound s + 1),
        c.linWeight α β s n * coeff (expo (c.move s n)) P := by
  rw [Crossing.linMatrix, coeff_bind₁_elemMatrix c.src_ne_tgt, Crossing.bound_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Crossing.move_eq, Crossing.linWeight]

/-- The matrix of a word for a family of matrices of its crossings: the product of the
matrices, the first crossing of the list on the right. -/
def wordMatrixOf (Mc : Crossing ι → Matrix ι ι R) : List (Crossing ι) → Matrix ι ι R
  | [] => 1
  | c :: w => wordMatrixOf Mc w * Mc c

/-- If the weights of every crossing are the coefficients of the substitution of its matrix,
then the amplitude of a word is a coefficient of the substitution of the matrix of the word
applied to a monomial. -/
theorem ampOf_eq_coeff (W : Crossing ι → (ι → ℕ) → ℕ → R) (Mc : Crossing ι → Matrix ι ι R)
    (h : ∀ (c : Crossing ι) (P : MvPolynomial ι R) (s : ι → ℕ),
      coeff (expo s) (bind₁ (Mc c).toMvPolynomial P) =
        ∑ n ∈ Finset.range (c.bound s + 1), W c s n * coeff (expo (c.move s n)) P)
    (w : List (Crossing ι)) (s s' : ι → ℕ) :
    ampOf W w s s' =
      coeff (expo s) (bind₁ (wordMatrixOf Mc w).toMvPolynomial (monomial (expo s') 1)) := by
  induction w generalizing s with
  | nil =>
    rw [ampOf, wordMatrixOf, Matrix.toMvPolynomial_one, bind₁_X_left, AlgHom.id_apply,
      coeff_expo_monomial_expo]
    simp only [eq_comm]
  | cons c w ih =>
    rw [ampOf, wordMatrixOf]
    have h1 : bind₁ (wordMatrixOf Mc w * Mc c).toMvPolynomial (monomial (expo s') (1 : R))
        = bind₁ (Mc c).toMvPolynomial
            (bind₁ (wordMatrixOf Mc w).toMvPolynomial (monomial (expo s') 1)) := by
      rw [bind₁_bind₁]
      congr 2
      funext i
      rw [Matrix.toMvPolynomial_mul]
    rw [h1, h]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ih]

/-- The diagonal amplitudes of a word are the diagonal coefficients of the substitution of
its matrix, under the hypothesis of `ampOf_eq_coeff`. -/
theorem ampOf_diag_eq_symCoeff (W : Crossing ι → (ι → ℕ) → ℕ → R)
    (Mc : Crossing ι → Matrix ι ι R)
    (h : ∀ (c : Crossing ι) (P : MvPolynomial ι R) (s : ι → ℕ),
      coeff (expo s) (bind₁ (Mc c).toMvPolynomial P) =
        ∑ n ∈ Finset.range (c.bound s + 1), W c s n * coeff (expo (c.move s n)) P)
    (w : List (Crossing ι)) (s : ι → ℕ) :
    ampOf W w s s = Matrix.symCoeff (wordMatrixOf Mc w) (expo s) := by
  rw [ampOf_eq_coeff W Mc h, Matrix.symCoeff_eq_coeff_bind₁]

/-- The matrix of a crossing at `Q = 1`: a positive crossing substitutes
`x left ↦ (1 - t) * x left + t * x right`, `x right ↦ x left` (the Burau block), a negative
one the inverse `x left ↦ x right`, `x right ↦ t⁻¹ * x left + (1 - t⁻¹) * x right`. -/
def Crossing.matrix (t : Rˣ) (c : Crossing ι) : Matrix ι ι R :=
  if c.pos then elemMatrix c.left c.right (1 - (t : R)) t
  else elemMatrix c.right c.left (1 - ((t⁻¹ : Rˣ) : R)) ((t⁻¹ : Rˣ) : R)

/-- The matrix of a word at `Q = 1`: the product of the matrices of its crossings, the first
crossing of the list on the right. -/
def wordMatrix (t : Rˣ) : List (Crossing ι) → Matrix ι ι R
  | [] => 1
  | c :: w => wordMatrix t w * c.matrix t

/-- The matrix of a word at `Q = 1` is the matrix of the word for the matrices
`Crossing.matrix t` of its crossings. -/
theorem wordMatrix_eq_wordMatrixOf (t : Rˣ) (w : List (Crossing ι)) :
    wordMatrix t w = wordMatrixOf (fun c => c.matrix t) w := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [wordMatrix, wordMatrixOf, ih]

/-- At `Q = 1` the weights of a crossing are the coefficients of the substitution of its
matrix. -/
theorem Crossing.coeff_bind₁_matrix (t : Rˣ) (c : Crossing ι) (P : MvPolynomial ι R)
    (s : ι → ℕ) :
    coeff (expo s) (bind₁ (c.matrix t).toMvPolynomial P) =
      ∑ n ∈ Finset.range (c.bound s + 1), c.weight t 1 s n * coeff (expo (c.move s n)) P := by
  by_cases hc : c.pos
  · have hm : c.matrix t = c.linMatrix (1 - (t : R)) t := by
      rw [Crossing.matrix, if_pos hc, Crossing.linMatrix, Crossing.src, Crossing.tgt, if_pos hc,
        if_pos hc]
    rw [hm, Crossing.coeff_bind₁_linMatrix]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Crossing.weight, if_pos hc, Crossing.linWeight, Crossing.tgt, if_pos hc]
    simp only [inv_one, Units.val_one, one_pow, mul_one, gaussBinom_one, Finset.prod_const,
      Finset.card_range]
  · have hm : c.matrix t = c.linMatrix (1 - ((t⁻¹ : Rˣ) : R)) ((t⁻¹ : Rˣ) : R) := by
      rw [Crossing.matrix, if_neg hc, Crossing.linMatrix, Crossing.src, Crossing.tgt, if_neg hc,
        if_neg hc]
    rw [hm, Crossing.coeff_bind₁_linMatrix]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Crossing.weight, if_neg hc, Crossing.linWeight, Crossing.tgt, if_neg hc]
    simp only [Units.val_one, one_pow, mul_one, gaussBinom_one, Finset.prod_const,
      Finset.card_range]

/-- At `Q = 1` the amplitude of a word is a coefficient of the substitution of its matrix
applied to a monomial. -/
theorem amp_one_eq_coeff (t : Rˣ) (w : List (Crossing ι)) (s s' : ι → ℕ) :
    amp t 1 w s s' =
      coeff (expo s) (bind₁ (wordMatrix t w).toMvPolynomial (monomial (expo s') 1)) := by
  rw [wordMatrix_eq_wordMatrixOf]
  exact ampOf_eq_coeff _ _ (fun c P s => c.coeff_bind₁_matrix t P s) w s s'

/-- At `Q = 1` the diagonal amplitudes of a word are the diagonal coefficients of the
substitution of its matrix. -/
theorem amp_one_diag (t : Rˣ) (w : List (Crossing ι)) (s : ι → ℕ) :
    amp t 1 w s s = Matrix.symCoeff (wordMatrix t w) (expo s) := by
  rw [amp_one_eq_coeff, Matrix.symCoeff_eq_coeff_bind₁]

/-- The matrix of a word at `Q = 1` with the row of the base position `o` replaced by zero. -/
def cutMatrix (t : Rˣ) (w : List (Crossing ι)) (o : ι) : Matrix ι ι R :=
  Matrix.diagonal (fun i => if i = o then 0 else 1) * wordMatrix t w

/-- The diagonal coefficients of the substitution of `cutMatrix t w o` are the diagonal
amplitudes at `Q = 1` of the labellings with label `0` at `o`, and vanish for the others. -/
theorem symCoeff_cutMatrix (t : Rˣ) (w : List (Crossing ι)) (o : ι) (s : ι → ℕ) :
    Matrix.symCoeff (cutMatrix t w o) (expo s) = if s o = 0 then amp t 1 w s s else 0 := by
  rw [cutMatrix, Matrix.symCoeff_diagonal_mul, ← amp_one_diag]
  have h : ∏ i, (if i = o then (0 : R) else 1) ^ (expo s) i = if s o = 0 then 1 else 0 := by
    rw [Finset.prod_eq_single o]
    · by_cases h0 : s o = 0
      · simp [h0]
      · simp [h0]
    · intro i _ hi
      simp [hi]
    · intro ho
      exact absurd (Finset.mem_univ o) ho
  rw [h]
  split_ifs <;> simp

/-- Classical limit. For a word whose permutation is a full cycle, the partial state sum at
`Q = 1` inverts `det (1 - cutMatrix t w o)` modulo the `D`-th power of the ideal `(t - 1)`,
as soon as the box is large enough. -/
theorem stateSum_one_mul_det_sub_one_mem (t : Rˣ) (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) (D M : ℕ)
    (hM : D * Fintype.card ι + 1 ≤ M) :
    stateSum t 1 w o M * Matrix.det (1 - cutMatrix t w o) - 1 ∈ augIdeal t 1 ^ D := by
  have hcpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨o⟩
  set K := Fintype.card ι * M + 1 with hK
  set f : (ι →₀ ℕ) → R := Matrix.symCoeff (cutMatrix t w o) with hf
  set T := (Finsupp.finite_of_degree_lt (σ := ι) K).toFinset with hT
  set B' := (box o M).map (Finsupp.equivFunOnFinite (α := ι) (M := ℕ)).symm.toEmbedding with hB'
  have hfe : ∀ s : ι → ℕ, f (expo s) = if s o = 0 then amp t 1 w s s else 0 :=
    symCoeff_cutMatrix t w o
  -- the state sum is the sum of `f` over the box
  have h1 : stateSum t 1 w o M = ∑ a ∈ B', f a := by
    rw [hB', Finset.sum_map, stateSum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hso : s o = 0 := (Finset.mem_filter.mp hs).2
    change _ = f (expo s)
    rw [hfe, if_pos hso, Units.val_one, one_pow, one_mul]
  -- the box lies in the set of exponents of degree `< K`
  have hsub : B' ⊆ T := by
    intro a ha
    rw [hB', Finset.mem_map] at ha
    obtain ⟨s, hs, rfl⟩ := ha
    rw [hT, Set.Finite.mem_toFinset]
    change Finsupp.degree (expo s) < K
    rw [Finsupp.degree_eq_sum]
    have hle : ∑ i, (expo s) i ≤ ∑ _i : ι, M := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hs).1) i
      simpa [Nat.lt_succ_iff] using this
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  -- outside the box the terms are small
  have h2 : ∀ a ∈ T \ B', f a ∈ augIdeal t 1 ^ D := by
    intro a ha
    obtain ⟨haT, haB⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨s, rfl⟩ : ∃ s : ι → ℕ, expo s = a :=
      ⟨a, Finsupp.equivFunOnFinite.symm_apply_apply a⟩
    rw [hfe]
    split_ifs with hso
    · have hex : ∃ x, M < s x := by
        by_contra hne
        simp only [not_exists, not_lt] at hne
        refine haB ?_
        rw [hB', Finset.mem_map]
        refine ⟨s, ?_, rfl⟩
        rw [box, Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (hne i)), hso⟩
      obtain ⟨x, hx⟩ := hex
      refine amp_diag_mem_pow t 1 w hw s o x hso D ?_
      omega
    · exact Ideal.zero_mem _
  -- the tail hypothesis of the master theorem
  have h3 : ∀ a : ι →₀ ℕ, Finsupp.degree a < K → K ≤ Finsupp.degree a + Fintype.card ι →
      f a ∈ augIdeal t 1 ^ D := by
    intro a _ hak
    obtain ⟨s, rfl⟩ : ∃ s : ι → ℕ, expo s = a :=
      ⟨a, Finsupp.equivFunOnFinite.symm_apply_apply a⟩
    rw [hfe]
    split_ifs with hso
    · by_cases hex : ∃ x, D * Fintype.card ι ≤ s x
      · obtain ⟨x, hx⟩ := hex
        exact amp_diag_mem_pow t 1 w hw s o x hso D hx
      · exfalso
        simp only [not_exists, not_le] at hex
        have hle : ∑ i, (expo s) i ≤ ∑ _i : ι, D * Fintype.card ι :=
          Finset.sum_le_sum fun i _ => (hex i).le
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
        rw [Finsupp.degree_eq_sum] at hak
        have h4 : Fintype.card ι * (D * Fintype.card ι + 1) ≤ Fintype.card ι * M :=
          Nat.mul_le_mul_left _ hM
        have h5 : Fintype.card ι * (D * Fintype.card ι + 1)
            = Fintype.card ι * (D * Fintype.card ι) + Fintype.card ι := by ring
        omega
    · exact Ideal.zero_mem _
  have h4 := Matrix.sum_symCoeff_mul_det_sub_one_mem_of_tail (augIdeal t 1) (cutMatrix t w o)
    K D (by omega) h3
  have h5 : ∑ a ∈ T, f a = ∑ a ∈ B', f a + ∑ a ∈ T \ B', f a := by
    rw [add_comm, Finset.sum_sdiff hsub]
  have h6 : stateSum t 1 w o M * Matrix.det (1 - cutMatrix t w o) - 1
      = ((∑ a ∈ T, f a) * Matrix.det (1 - cutMatrix t w o) - 1)
        - (∑ a ∈ T \ B', f a) * Matrix.det (1 - cutMatrix t w o) := by
    rw [h1, h5]
    ring
  rw [h6]
  exact Ideal.sub_mem _ h4 (Ideal.mul_mem_right _ _ (Submodule.sum_mem _ h2))

end MelvinMorton
