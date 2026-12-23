import Canon.Lemmas.UnitaryApprox.ProductError
import Canon.Lemmas.JonesRep.UnitaryExp
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Words of determinant one from approximation up to a phase

Let `M a` be unitary matrices, one for every letter `a`, and suppose that every special unitary
matrix is approximated by the matrices of the words in the letters up to a complex factor of
modulus one. The determinants of the `M a` are arbitrary, so the matrix of a word need not have
determinant one. This file shows that words in the letters and their inverses, the signed words,
approximate every special unitary matrix by matrices of determinant exactly one
(`exists_signed_word_det_eq_one_sum_normSq_lt`).

Every special unitary matrix `U` is a commutator `A * B * star A * star B` of two unitary
matrices (`exists_commutator_eq`): in a basis of eigenvectors `U` is diagonal with entries
`l j` of modulus one and product one, and these are the ratios of consecutive terms of a cyclic
sequence `μ`, so the diagonal matrix is the commutator of the diagonal matrix of `μ` and the
matrix of the cyclic permutation. A unitary matrix is a special unitary matrix times a phase, so
`A` and `B` are approximated up to phases by the matrices of two words `u` and `v`. The phases
cancel in the commutator, which is the matrix of the signed word `u v u⁻¹ v⁻¹`; its determinant
is one, and it moves by at most twice the errors of `A` and of `B`
(`norm_commutator_sub_commutator_le`).

Distances are Frobenius distances, written as the explicit sums
`∑ i, ∑ j, Complex.normSq ((A - B) i j)` of their squares.

## Main definitions

* `UnitaryApprox.signed M`: the matrix of a signed letter, `M a` for `(a, true)` and its
  conjugate transpose for `(a, false)`.

## Main statements

* `UnitaryApprox.exists_commutator_eq`: a special unitary matrix is a commutator of unitary
  matrices.
* `UnitaryApprox.exists_norm_eq_one_smul_mem_specialUnitaryGroup`: a unitary matrix is a phase
  times a special unitary matrix.
* `UnitaryApprox.exists_signed_word_det_eq_one_sum_normSq_lt`: approximation of the special
  unitary matrices by signed words of determinant one.
-/

open Matrix

namespace UnitaryApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex numbers of modulus one with product one, placed around a cycle, are the ratios of
consecutive terms of a cyclic sequence of complex numbers of modulus one. -/
theorem exists_cyclic_ratio {m : ℕ} (l : Fin (m + 1) → ℂ) (hl : ∀ j, ‖l j‖ = 1)
    (hprod : ∏ j, l j = 1) :
    ∃ μ : Fin (m + 1) → ℂ, (∀ j, ‖μ j‖ = 1) ∧
      ∀ j, μ j * star (μ (finRotate (m + 1) j)) = l j := by
  let l' : ℕ → ℂ := fun i => if h : i < m + 1 then l ⟨i, h⟩ else 1
  let p : ℕ → ℂ := fun k => ∏ i ∈ Finset.range k, l' i
  have hl' : ∀ i, ‖l' i‖ = 1 := by
    intro i
    by_cases h : i < m + 1
    · simp only [l', dif_pos h, hl]
    · simp only [l', dif_neg h, norm_one]
  have hp : ∀ k, ‖p k‖ = 1 := by
    intro k
    simp [p, norm_prod, hl']
  have hp0 : p 0 = 1 := by simp [p]
  have hps : ∀ k, p (k + 1) = p k * l' k := fun k => Finset.prod_range_succ _ _
  have hpN : p (m + 1) = 1 := by
    rw [← hprod]
    show ∏ i ∈ Finset.range (m + 1), l' i = _
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => by simp only [l', dif_pos i.isLt, Fin.eta]
  have hunit : ∀ k, star (p k) * p k = 1 := by
    intro k
    have h := Complex.conj_mul' (p k)
    rw [hp k] at h
    simpa using h
  refine ⟨fun j => star (p j.val), fun j => by simp [hp], fun j => ?_⟩
  by_cases hj : j = Fin.last m
  · subst hj
    have h1 : p m * l (Fin.last m) = 1 := by
      rw [← hpN, hps]
      simp only [l', dif_pos (Nat.lt_succ_self m)]
      rfl
    have h2 : star (p m) * (p m * l (Fin.last m)) = l (Fin.last m) := by
      rw [← mul_assoc, hunit, one_mul]
    rw [h1, mul_one] at h2
    simp only [finRotate_last, Fin.val_last, Fin.val_zero, hp0, star_one, mul_one]
    exact h2
  · have hv : ((finRotate (m + 1) j : Fin (m + 1)) : ℕ) = j.val + 1 := coe_finRotate_of_ne_last hj
    have hlj : l' j.val = l j := by simp only [l', dif_pos j.isLt, Fin.eta]
    simp only [hv, star_star, hps, hlj]
    rw [← mul_assoc, hunit, one_mul]

omit [DecidableEq ι] in
/-- Complex numbers of modulus one with product one, indexed by a finite type, are the ratios
`μ j / μ (c j)` for a permutation `c` of the indices and complex numbers `μ j` of modulus one. -/
theorem exists_perm_ratio (l : ι → ℂ) (hl : ∀ j, ‖l j‖ = 1) (hprod : ∏ j, l j = 1) :
    ∃ (c : Equiv.Perm ι) (μ : ι → ℂ), (∀ j, ‖μ j‖ = 1) ∧ ∀ j, μ j * star (μ (c j)) = l j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨Equiv.refl ι, fun _ => 1, fun j => isEmptyElim j, fun j => isEmptyElim j⟩
  · obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
    let e : ι ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
    obtain ⟨μ, hμ, hμl⟩ := exists_cyclic_ratio (fun j => l (e.symm j)) (fun j => hl _)
      (by rw [← hprod]; exact Equiv.prod_comp e.symm l)
    refine ⟨e.trans ((finRotate (m + 1)).trans e.symm), fun j => μ (e j), fun j => hμ _,
      fun j => ?_⟩
    have h := hμl (e j)
    simpa using h

/-- A diagonal matrix with entries of modulus one and determinant one is a commutator
`A * B * star A * star B` of two unitary matrices. -/
theorem exists_commutator_eq_diagonal (l : ι → ℂ) (hl : ∀ j, ‖l j‖ = 1) (hprod : ∏ j, l j = 1) :
    ∃ A B : Matrix ι ι ℂ, A ∈ Matrix.unitaryGroup ι ℂ ∧ B ∈ Matrix.unitaryGroup ι ℂ ∧
      diagonal l = A * B * star A * star B := by
  obtain ⟨c, μ, hμ, hμl⟩ := exists_perm_ratio l hl hprod
  have hμ' : ∀ j, μ j * star (μ j) = 1 := by
    intro j
    have h := Complex.mul_conj' (μ j)
    rw [hμ j] at h
    simpa using h
  refine ⟨diagonal μ, (1 : Matrix ι ι ℂ).submatrix c id, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact hμ' j
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_one]
    have h := Matrix.submatrix_mul_equiv (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) c (Equiv.refl ι) c
    rw [Matrix.one_mul, Matrix.submatrix_one_equiv] at h
    exact h
  · rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_one, Matrix.diagonal_conjTranspose, Matrix.mul_assoc (diagonal μ),
      Matrix.mul_assoc (diagonal μ)]
    have h1 : (1 : Matrix ι ι ℂ).submatrix c id * diagonal (star μ) =
        (diagonal (star μ)).submatrix c id :=
      Matrix.one_submatrix_mul c (Equiv.refl ι) _
    have h2 : (diagonal (star μ)).submatrix c id * (1 : Matrix ι ι ℂ).submatrix id c =
        (diagonal (star μ)).submatrix c c :=
      Matrix.mul_submatrix_one (Equiv.refl ι) c _
    rw [h1, h2, Matrix.submatrix_diagonal_equiv, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact (hμl j).symm

/-- Every special unitary matrix is a commutator `A * B * star A * star B` of two unitary
matrices. -/
theorem exists_commutator_eq {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.specialUnitaryGroup ι ℂ) :
    ∃ A B : Matrix ι ι ℂ, A ∈ Matrix.unitaryGroup ι ℂ ∧ B ∈ Matrix.unitaryGroup ι ℂ ∧
      U = A * B * star A * star B := by
  obtain ⟨hU1, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hU
  obtain ⟨P, θ, hPP, hPP', rfl⟩ := JonesRep.exists_unitary_diagonalization hU1
  have hprod : ∏ j, Complex.exp (θ j * Complex.I) = 1 := by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, hPP, det_one, one_mul, det_diagonal] at hdet
    exact hdet
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_commutator_eq_diagonal
    (fun j => Complex.exp (θ j * Complex.I)) (fun j => Complex.norm_exp_ofReal_mul_I (θ j)) hprod
  have hP : P ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff.2 hPP
  have hP' : star P ∈ Matrix.unitaryGroup ι ℂ := Unitary.star_mem hP
  have hc : ∀ X : Matrix ι ι ℂ, star P * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hPP', Matrix.one_mul]
  refine ⟨P * A * star P, P * B * star P, mul_mem (mul_mem hP hA) hP',
    mul_mem (mul_mem hP hB) hP', ?_⟩
  rw [hAB]
  simp only [star_mul, star_star, Matrix.mul_assoc, hc]

/-- A complex number of modulus one times a unitary matrix is a unitary matrix. -/
theorem smul_mem_unitaryGroup {z : ℂ} (hz : ‖z‖ = 1) {V : Matrix ι ι ℂ}
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) : z • V ∈ Matrix.unitaryGroup ι ℂ := by
  have h1 : z * star z = 1 := by
    have h := Complex.mul_conj' z
    rw [hz] at h
    simpa using h
  rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mem_unitaryGroup_iff.1 hV, h1, one_smul]

/-- Every unitary matrix is a special unitary matrix times a complex number of modulus one. -/
theorem exists_norm_eq_one_smul_mem_specialUnitaryGroup [Nonempty ι] {V : Matrix ι ι ℂ}
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ s • V ∈ Matrix.specialUnitaryGroup ι ℂ := by
  have hdet : ‖V.det‖ = 1 := by
    have h : V.det * star V.det = 1 := by
      rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, ← Matrix.det_mul,
        Matrix.mem_unitaryGroup_iff.1 hV, Matrix.det_one]
    have h2 := Complex.mul_conj' V.det
    rw [show (starRingEnd ℂ) V.det = star V.det from rfl, h] at h2
    have h3 : ‖V.det‖ ^ 2 = 1 := by exact_mod_cast h2.symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff _).1 hdet
  have hN : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨Complex.exp ((-(φ / Fintype.card ι) : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _,
    Matrix.mem_specialUnitaryGroup_iff.2
      ⟨smul_mem_unitaryGroup (Complex.norm_exp_ofReal_mul_I _) hV, ?_⟩⟩
  rw [Matrix.det_smul, ← hφ, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have h0 : (Fintype.card ι : ℂ) * (((-(φ / Fintype.card ι) : ℝ) : ℂ) * Complex.I) +
      (φ : ℂ) * Complex.I = 0 := by
    push_cast
    field_simp
    ring
  rw [h0, Complex.exp_zero]

omit [DecidableEq ι] in
/-- In a commutator `X * Y * star X * star Y`, complex factors of modulus one of `X` and of `Y`
cancel. -/
theorem smul_mul_smul_mul_star_mul_star {z z' : ℂ} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (X Y : Matrix ι ι ℂ) :
    (z • X) * (z' • Y) * star (z • X) * star (z' • Y) = X * Y * star X * star Y := by
  have h1 : z * star z = 1 := by
    have h := Complex.mul_conj' z
    rw [hz] at h
    simpa using h
  have h2 : z' * star z' = 1 := by
    have h := Complex.mul_conj' z'
    rw [hz'] at h
    simpa using h
  simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  convert one_smul ℂ _ using 2
  linear_combination (z' * star z') * h1 + h2

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The commutator `a * b * star a * star b` of unitary matrices moves, in the Frobenius norm,
by at most twice the distance by which `a` moves plus twice the distance by which `b` moves. -/
theorem norm_commutator_sub_commutator_le {a b a' b' : Matrix ι ι ℂ}
    (ha : a ∈ Matrix.unitaryGroup ι ℂ) (hb : b ∈ Matrix.unitaryGroup ι ℂ)
    (ha' : a' ∈ Matrix.unitaryGroup ι ℂ) (hb' : b' ∈ Matrix.unitaryGroup ι ℂ) :
    ‖a * b * star a * star b - a' * b' * star a' * star b'‖ ≤
      2 * ‖a - a'‖ + 2 * ‖b - b'‖ := by
  have e : a * b * star a * star b - a' * b' * star a' * star b' =
      (a - a') * (b * star a * star b) + a' * ((b - b') * (star a * star b)) +
        a' * b' * (star (a - a') * star b) + a' * b' * star a' * star (b - b') := by
    simp only [star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have h1 : ‖(a - a') * (b * star a * star b)‖ = ‖a - a'‖ :=
    frobenius_norm_mul_unitary _
      (mul_mem (mul_mem hb (Unitary.star_mem ha)) (Unitary.star_mem hb))
  have h2 : ‖a' * ((b - b') * (star a * star b))‖ = ‖b - b'‖ := by
    rw [frobenius_norm_unitary_mul ha',
      frobenius_norm_mul_unitary _ (mul_mem (Unitary.star_mem ha) (Unitary.star_mem hb))]
  have h3 : ‖a' * b' * (star (a - a') * star b)‖ = ‖a - a'‖ := by
    rw [frobenius_norm_unitary_mul (mul_mem ha' hb'),
      frobenius_norm_mul_unitary _ (Unitary.star_mem hb), Matrix.star_eq_conjTranspose,
      Matrix.frobenius_norm_conjTranspose]
  have h4 : ‖a' * b' * star a' * star (b - b')‖ = ‖b - b'‖ := by
    rw [frobenius_norm_unitary_mul (mul_mem (mul_mem ha' hb') (Unitary.star_mem ha')),
      Matrix.star_eq_conjTranspose, Matrix.frobenius_norm_conjTranspose]
  rw [e]
  have t := norm_add_le ((a - a') * (b * star a * star b) + a' * ((b - b') * (star a * star b)) +
    a' * b' * (star (a - a') * star b)) (a' * b' * star a' * star (b - b'))
  have t' := norm_add_le ((a - a') * (b * star a * star b) + a' * ((b - b') * (star a * star b)))
    (a' * b' * (star (a - a') * star b))
  have t'' := norm_add_le ((a - a') * (b * star a * star b)) (a' * ((b - b') * (star a * star b)))
  rw [h1, h2] at t''
  rw [h3] at t'
  rw [h4] at t
  linarith

end Frobenius

variable {α : Type*}

/-- The matrix of a signed letter: the matrix `M a` for the letter `(a, true)` and its conjugate
transpose for the letter `(a, false)`. -/
def signed (M : α → Matrix ι ι ℂ) (x : α × Bool) : Matrix ι ι ℂ :=
  if x.2 then M x.1 else star (M x.1)

/-- The matrix of a signed letter is unitary if the matrices of the letters are. -/
theorem signed_mem_unitaryGroup {M : α → Matrix ι ι ℂ}
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (x : α × Bool) :
    signed M x ∈ Matrix.unitaryGroup ι ℂ := by
  unfold signed
  split_ifs
  · exact hM x.1
  · exact Unitary.star_mem (hM x.1)

omit [Fintype ι] [DecidableEq ι] in
/-- The letter with the other sign has the conjugate transpose matrix. -/
theorem signed_not (M : α → Matrix ι ι ℂ) (x : α × Bool) :
    signed M (x.1, !x.2) = star (signed M x) := by
  unfold signed
  cases x.2 <;> simp

/-- The signed word of a word, all letters with the sign `true`, has the matrix of the word. -/
theorem prod_map_signed_map_true (M : α → Matrix ι ι ℂ) (w : List α) :
    ((w.map fun a => (a, true)).map (signed M)).prod = (w.map M).prod := by
  rw [List.map_map]
  rfl

/-- The reversed word with all letters of sign `false` has the conjugate transpose of the matrix
of the word. -/
theorem prod_map_signed_reverse_map_false (M : α → Matrix ι ι ℂ) (w : List α) :
    ((w.map fun a => (a, false)).reverse.map (signed M)).prod = star (w.map M).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, ih]
    simp [signed, star_mul]

/-- **Words of determinant one from approximation up to a phase.** Let `M a` be unitary matrices,
one for every letter `a`, such that every special unitary matrix is approximated, to any
precision, by a complex number of modulus one times the matrix of a word. Then every special
unitary matrix is approximated, to any precision, by the matrix of a word in the letters and
their inverses whose determinant is one. -/
theorem exists_signed_word_det_eq_one_sum_normSq_lt (M : α → Matrix ι ι ℂ)
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ)
    (hphase : ∀ U ∈ Matrix.specialUnitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε → ∃ (z : ℂ) (w : List α),
      ‖z‖ = 1 ∧ ∑ i, ∑ j, Complex.normSq ((z • (w.map M).prod - U) i j) < ε ^ 2)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.specialUnitaryGroup ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List (α × Bool), ((w.map (signed M)).prod).det = 1 ∧
      ∑ i, ∑ j, Complex.normSq (((w.map (signed M)).prod - U) i j) < ε ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨[], by simp, by simpa using pow_pos hε 2⟩
  obtain ⟨A, B, hA, hB, rfl⟩ := exists_commutator_eq hU
  obtain ⟨sA, hsA, hsA'⟩ := exists_norm_eq_one_smul_mem_specialUnitaryGroup hA
  obtain ⟨sB, hsB, hsB'⟩ := exists_norm_eq_one_smul_mem_specialUnitaryGroup hB
  obtain ⟨zA, wA, hzA, hwA⟩ := hphase _ hsA' (ε / 4) (by positivity)
  obtain ⟨zB, wB, hzB, hwB⟩ := hphase _ hsB' (ε / 4) (by positivity)
  have hρA := prod_map_mem_unitaryGroup hM wA
  have hρB := prod_map_mem_unitaryGroup hM wB
  have hprod : (((wA.map fun a => (a, true)) ++ (wB.map fun a => (a, true)) ++
      (wA.map fun a => (a, false)).reverse ++ (wB.map fun a => (a, false)).reverse).map
        (signed M)).prod =
      (wA.map M).prod * (wB.map M).prod * star (wA.map M).prod * star (wB.map M).prod := by
    simp only [List.map_append, List.prod_append, prod_map_signed_map_true,
      prod_map_signed_reverse_map_false]
  refine ⟨(wA.map fun a => (a, true)) ++ (wB.map fun a => (a, true)) ++
      (wA.map fun a => (a, false)).reverse ++ (wB.map fun a => (a, false)).reverse, ?_, ?_⟩
  · rw [hprod]
    have h1 : (wA.map M).prod.det * (star (wA.map M).prod).det = 1 := by
      rw [← Matrix.det_mul, Matrix.mem_unitaryGroup_iff.1 hρA, Matrix.det_one]
    have h2 : (wB.map M).prod.det * (star (wB.map M).prod).det = 1 := by
      rw [← Matrix.det_mul, Matrix.mem_unitaryGroup_iff.1 hρB, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    linear_combination ((wB.map M).prod.det * (star (wB.map M).prod).det) * h1 + h2
  · rw [hprod, ← smul_mul_smul_mul_star_mul_star hzA hzB,
      ← smul_mul_smul_mul_star_mul_star hsA hsB A B]
    open scoped Matrix.Norms.Frobenius in
    have key := norm_commutator_sub_commutator_le (smul_mem_unitaryGroup hzA hρA)
      (smul_mem_unitaryGroup hzB hρB) (Matrix.mem_specialUnitaryGroup_iff.1 hsA').1
      (Matrix.mem_specialUnitaryGroup_iff.1 hsB').1
    rw [← frobenius_norm_sq] at hwA hwB ⊢
    have hA' := lt_of_pow_lt_pow_left₀ 2 (by positivity) hwA
    have hB' := lt_of_pow_lt_pow_left₀ 2 (by positivity) hwB
    exact pow_lt_pow_left₀ (by linarith) (norm_nonneg _) two_ne_zero

end UnitaryApprox
