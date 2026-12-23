/-
The projective action of the orders of a face on its states.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Symmetry
import Mathlib.GroupTheory.Perm.Fin

/-!
# The projective action of the orders of a face on its states

A change of the order of the three vertices of a face of a tetrahedron acts on the states of
that face by `T` for the transposition of the first two and `S` for the transposition of the last
two, when the order agrees with the boundary orientation, and by the inverse matrices otherwise.
This is well defined up to `N`-th roots of unity, and the two sides of a glued face get inverse
transposed matrices.

## Main definitions

* `SpineCalculus.Dilogarithm.faceKernel N s π`: the matrix of the change of order `π`.

## Main results

* `SpineCalculus.Dilogarithm.kerT_braid`: the braid relation up to an `N`-th root of unity.
* `SpineCalculus.Dilogarithm.genKernel_mul_faceKernel`: compatibility with composition.
* `SpineCalculus.Dilogarithm.transpose_faceKernel_mul`: cancellation on a glued face.
-/

noncomputable section

open Finset QuantumHyperbolic Matrix

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N]

/-- `T` times its inverse. -/
theorem kerT_mul_kerTInv : kerT N * kerTInv N = 1 := by
  ext m n
  rw [mul_apply, sum_kerT, kerTInv, of_apply, one_apply]
  by_cases h : m = n
  · subst h
    rw [if_pos (neg_add_cancel m), if_pos rfl, mul_mul_mul_comm, mul_inv_cancel₀ nu_ne_zero,
      one_mul, neg_sq, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  · rw [if_neg fun e => h (by linear_combination -e), if_neg h, mul_zero]

/-- `S` times its inverse. -/
theorem kerS_mul_kerSInv : kerS N * kerSInv N = 1 := by
  ext m n
  rw [mul_apply, one_apply]
  have e : ∀ j, kerS N m j * kerSInv N j n = chi N (j * (m - n)) / N := fun j => by
    simp only [kerS, kerSInv, of_apply, div_mul_div_comm, rootN_mul_self,
      ← AddChar.map_add_eq_mul]
    ring_nf
  rw [sum_congr rfl fun j _ => e j, ← sum_div, sum_chi_mul]
  simp only [sub_eq_zero]
  by_cases h : m = n
  · rw [if_pos h, if_pos h, div_self (Nat.cast_ne_zero.2 (NeZero.ne N))]
  · rw [if_neg h, if_neg h, zero_div]

/-- The four matrices are symmetric. -/
theorem transpose_kernels :
    (kerT N)ᵀ = kerT N ∧ (kerTInv N)ᵀ = kerTInv N ∧ (kerS N)ᵀ = kerS N ∧
      (kerSInv N)ᵀ = kerSInv N := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext m n <;>
    simp only [kerT, kerTInv, kerS, kerSInv, transpose_apply, of_apply, mul_comm n m]
  all_goals
    by_cases h : m + n = 0
    · rw [if_pos h, if_pos (by rw [add_comm, h]), eq_neg_of_add_eq_zero_right h, neg_sq]
    · rw [if_neg h, if_neg (by rwa [add_comm])]

/-- The entries of `T S⁻¹ T`. -/
theorem kerT_kerSInv_kerT_apply (hN : Odd N) (m n : ZMod N) :
    (kerT N * kerSInv N * kerT N) m n =
      nu N ^ 2 / rootN N * chi N (half N * (m - n) ^ 2) := by
  rw [mul_assoc, mul_apply, sum_kerT, ← transpose_apply (kerSInv N * kerT N), transpose_mul,
    transpose_kernels.1, transpose_kernels.2.2.2, mul_apply, sum_kerT, kerSInv, of_apply]
  rw [show half N * (m - n) ^ 2 = half N * m ^ 2 + (half N * n ^ 2 + -(-n * -m)) by
    linear_combination (-(m * n)) * half_mul_two hN, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  ring

/-- The entries of `S T⁻¹ S`. -/
theorem kerS_kerTInv_kerS_apply (hN : Odd N) (m n : ZMod N) :
    (kerS N * kerTInv N * kerS N) m n =
      ((nu N)⁻¹ / N * ∑ k, chi N (-(half N * k ^ 2))) * chi N (half N * (m - n) ^ 2) := by
  rw [mul_assoc, mul_apply]
  simp only [mul_apply (M := kerTInv N), sum_kerTInv]
  rw [mul_sum, sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight (m - n)) _ _ fun k => ?_
  simp only [kerS, of_apply, Equiv.subRight_apply]
  have e : chi N (m * k) * chi N (-(half N * k ^ 2)) * chi N (-k * n) =
      chi N (-(half N * (k - (m - n)) ^ 2)) * chi N (half N * (m - n) ^ 2) := by
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    linear_combination (-(k * (m - n))) * half_mul_two hN
  rw [← rootN_mul_self]
  linear_combination ((nu N)⁻¹ / (rootN N * rootN N)) * e

/-- The determinant of `T` is that of `S` times a root of unity. -/
theorem det_kerT (hN : Odd N) :
    (kerT N).det = (kerS N).det * chi N (half N * squareSum N + 2 * squareSum N) := by
  have hT : kerT N = of fun i j => (nu N * chi N (half N * i ^ 2)) *
      (1 : Matrix (ZMod N) (ZMod N) ℂ).submatrix (Equiv.neg _) id i j := by
    ext m n
    simp only [kerT, of_apply, submatrix_apply, id_eq, Equiv.neg_apply, one_apply,
      neg_eq_iff_add_eq_zero, mul_ite, mul_one, mul_zero]
  have hS : kerS N = (rootN N)⁻¹ • (fourier N).submatrix (Equiv.neg _) id := by
    ext m n
    simp [kerS, fourier, Matrix.smul_apply, div_eq_inv_mul]
  have hprod : ∏ i : ZMod N, chi N (half N * i ^ 2) = chi N (half N * squareSum N) := by
    rw [squareSum, mul_sum]
    induction (univ : Finset (ZMod N)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [prod_cons, sum_cons, AddChar.map_add_eq_mul, ih]
  have hnu : nu N ^ N = (rootN N)⁻¹ ^ N * ((-1) ^ (N / 2) * weightedProd N 1) := by
    rw [nu, div_pow, mul_pow, dilogG_pow, ← pow_mul (-1 : ℂ), mul_comm (N / 2), pow_mul,
      hN.neg_one_pow, inv_pow]
    ring
  have hchi : chi N (-2 * squareSum N) * chi N (2 * squareSum N) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← add_mul, neg_add_cancel, zero_mul, AddChar.map_zero_eq_one]
  rw [hT, hS, det_mul_column, det_smul, det_permute, det_permute, det_one, det_fourier hN,
    ZMod.card, prod_mul_distrib, prod_const, card_univ, ZMod.card, hnu, hprod,
    AddChar.map_add_eq_mul]
  linear_combination (-((rootN N)⁻¹ ^ N * (-1) ^ (N / 2) * weightedProd N 1 *
    chi N (half N * squareSum N) * ((Equiv.Perm.sign (Equiv.neg (ZMod N)) : ℤ) : ℂ))) * hchi

/-- The braid relation `T S⁻¹ T = S T⁻¹ S` holds up to an `N`-th root of unity. -/
theorem kerT_braid (hN : Odd N) :
    ∃ c : ℂ, c ^ N = 1 ∧
      kerT N * kerSInv N * kerT N = c • (kerS N * kerTInv N * kerS N) := by
  set G : ℂ := (nu N)⁻¹ / N * ∑ k, chi N (-(half N * k ^ 2)) with hG
  have hT : (kerT N).det ≠ 0 := fun e => by
    simpa [e] using congrArg Matrix.det (kerT_mul_kerTInv (N := N))
  have hS : (kerS N).det ≠ 0 := fun e => by
    simpa [e] using congrArg Matrix.det (kerS_mul_kerSInv (N := N))
  have hTi : (kerTInv N).det = (kerT N).det⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← det_mul, kerT_mul_kerTInv, det_one])
  have hSi : (kerSInv N).det = (kerS N).det⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← det_mul, kerS_mul_kerSInv, det_one])
  have hG0 : G ≠ 0 := fun e => by
    have h0 : kerS N * kerTInv N * kerS N = 0 := by
      ext m n
      rw [kerS_kerTInv_kerS_apply hN, ← hG, e, zero_mul, Matrix.zero_apply]
    have h1 := congrArg Matrix.det h0
    rw [det_mul, det_mul, det_zero, hTi] at h1
    simp [hS, hT] at h1
  set c := nu N ^ 2 / rootN N / G with hc
  have he : kerT N * kerSInv N * kerT N = c • (kerS N * kerTInv N * kerS N) := by
    ext m n
    rw [Matrix.smul_apply, kerT_kerSInv_kerT_apply hN, kerS_kerTInv_kerS_apply hN, ← hG,
      smul_eq_mul, ← mul_assoc, hc, div_mul_cancel₀ _ hG0]
  refine ⟨c, ?_, he⟩
  have hd := congrArg Matrix.det he
  rw [det_mul, det_mul, det_smul, det_mul, det_mul, ZMod.card, hTi, hSi] at hd
  have hcN : c ^ N = ((kerT N).det / (kerS N).det) ^ 3 := by
    field_simp at hd ⊢
    linear_combination -hd
  rw [hcN, det_kerT hN, mul_div_cancel_left₀ _ hS, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    Nat.cast_ofNat, show (3 : ZMod N) * (half N * squareSum N + 2 * squareSum N) =
      (half N + 2) * (3 * squareSum N) by ring,
    three_mul_squareSum hN, mul_zero, AddChar.map_zero_eq_one]

variable (N)

/-- The matrix of the transposition of the first two (`a = false`) or last two (`a = true`)
vertices of a face whose order agrees with the boundary orientation exactly when `s` holds. -/
def genKernel (s a : Bool) : Matrix (ZMod N) (ZMod N) ℂ :=
  if a then (if s then kerS N else kerSInv N) else if s then kerT N else kerTInv N

/-- The transposition of the first two or of the last two places of a face. -/
def genPerm (a : Bool) : Equiv.Perm (Fin 3) :=
  if a then Equiv.swap 1 2 else Equiv.swap 0 1

/-- A word in the two transpositions, from the last to the first, for a change of order. -/
def orderWord (π : Equiv.Perm (Fin 3)) : List Bool :=
  if π = 1 then [] else if π = genPerm false then [false] else if π = genPerm true then [true]
  else if π = genPerm false * genPerm true then [false, true]
  else if π = genPerm true * genPerm false then [true, false] else [false, true, false]

/-- The product of the matrices of a word. -/
def wordKernel (s : Bool) : List Bool → Matrix (ZMod N) (ZMod N) ℂ
  | [] => 1
  | a :: w => genKernel N (if w.length % 2 = 0 then s else !s) a * wordKernel s w

/-- The matrix of the change of order `π` of the vertices of a face whose order agrees with the
boundary orientation exactly when `s` holds. -/
def faceKernel (s : Bool) (π : Equiv.Perm (Fin 3)) : Matrix (ZMod N) (ZMod N) ℂ :=
  wordKernel N s (orderWord π)

/-- The parity of a change of order. -/
def oddPerm {k : ℕ} (π : Equiv.Perm (Fin k)) : Bool :=
  decide (Equiv.Perm.sign π = -1)

variable {N}

/-- The trivial change of order acts as the identity. -/
@[simp] theorem faceKernel_one (s : Bool) : faceKernel N s 1 = 1 := by
  simp [faceKernel, orderWord, wordKernel]

/-- A transposition acts by its matrix. -/
theorem faceKernel_genPerm (s a : Bool) : faceKernel N s (genPerm a) = genKernel N s a := by
  have h : ∀ a, orderWord (genPerm a) = [a] := by decide
  simp [faceKernel, h, wordKernel]

/-- A transposition done twice, with the orientation exchanged, acts as the identity. -/
theorem genKernel_not_mul (s a : Bool) : genKernel N (!s) a * genKernel N s a = 1 := by
  match s, a with
  | false, false => exact kerT_mul_kerTInv
  | false, true => exact kerS_mul_kerSInv
  | true, false => exact mul_eq_one_comm.1 kerT_mul_kerTInv
  | true, true => exact mul_eq_one_comm.1 kerS_mul_kerSInv

/-- The same with the orientation exchanged. -/
theorem genKernel_mul_not (s a : Bool) : genKernel N s a * genKernel N (!s) a = 1 := by
  simpa using genKernel_not_mul (N := N) (!s) a

/-- The two sides of a glued face get inverse transposed matrices. -/
theorem transpose_genKernel_mul (s a : Bool) : (genKernel N s a)ᵀ * genKernel N (!s) a = 1 := by
  have h : (genKernel N s a)ᵀ = genKernel N s a := by
    obtain ⟨h1, h2, h3, h4⟩ := transpose_kernels (N := N)
    cases s <;> cases a <;> assumption
  rw [h, genKernel_mul_not]

/-- The two sides of a glued face get inverse transposed matrices, for every change of order. -/
theorem transpose_faceKernel_mul (s : Bool) (π : Equiv.Perm (Fin 3)) :
    (faceKernel N s π)ᵀ * faceKernel N (!s) π = 1 := by
  unfold faceKernel
  induction orderWord π with
  | nil => simp [wordKernel]
  | cons a w ih =>
    simp only [wordKernel, transpose_mul, mul_assoc]
    rw [← mul_assoc (genKernel N _ a)ᵀ]
    split <;> simp [transpose_genKernel_mul, ih, -Bool.not_not]

/-- The braid relation of the two transpositions, for both orientations. -/
theorem genKernel_braid (hN : Odd N) (s : Bool) :
    ∃ c : ℂ, c ^ N = 1 ∧
      genKernel N s false * genKernel N (!s) true * genKernel N s false =
        c • (genKernel N s true * genKernel N (!s) false * genKernel N s true) := by
  obtain ⟨c, hc, h⟩ := kerT_braid hN
  cases s
  · refine ⟨c⁻¹, by rw [inv_pow, hc, inv_one], ?_⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp [NeZero.ne N] at hc
    have hA : (kerTInv N * kerS N * kerTInv N) * (kerT N * kerSInv N * kerT N) = 1 := by
      simp [mul_assoc, mul_eq_one_comm.1 (kerT_mul_kerTInv (N := N)),
        ← mul_assoc (kerTInv N) (kerT N),
        ← mul_assoc (kerS N) (kerSInv N), kerS_mul_kerSInv]
    have hB : (kerS N * kerTInv N * kerS N) * (kerSInv N * kerT N * kerSInv N) = 1 := by
      simp [mul_assoc, kerS_mul_kerSInv, mul_eq_one_comm.1 (kerT_mul_kerTInv (N := N)),
        ← mul_assoc (kerS N) (kerSInv N), ← mul_assoc (kerTInv N) (kerT N)]
    rw [h] at hA
    calc genKernel N false false * genKernel N (!false) true * genKernel N false false
        = (kerTInv N * kerS N * kerTInv N) *
            ((c • (kerS N * kerTInv N * kerS N)) * (c⁻¹ • (kerSInv N * kerT N * kerSInv N))) := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hc0, hB, one_smul, mul_one]; rfl
      _ = c⁻¹ • (genKernel N false true * genKernel N (!false) false * genKernel N false true) := by
          rw [← mul_assoc, hA, one_mul]; rfl
  · exact ⟨c, hc, h⟩

/-- The matrices compose like the changes of order, up to an `N`-th root of unity. -/
theorem genKernel_mul_faceKernel (hN : Odd N) (s a : Bool) (π : Equiv.Perm (Fin 3)) :
    ∃ c : ℂ, c ^ N = 1 ∧
      genKernel N (xor s (oddPerm π)) a * faceKernel N s π =
        c • faceKernel N s (genPerm a * π) := by
  have key : ∀ (π : Equiv.Perm (Fin 3)) (a : Bool),
      (oddPerm π = decide ((orderWord π).length % 2 = 1)) ∧
      (orderWord (genPerm a * π) = a :: orderWord π ∨
        orderWord π = a :: orderWord (genPerm a * π) ∨
        (a = true ∧ orderWord π = [false, true, false] ∧
          orderWord (genPerm a * π) = [false, true]) ∨
        (a = true ∧ orderWord π = [false, true] ∧
          orderWord (genPerm a * π) = [false, true, false])) := by decide
  obtain ⟨hodd, hw⟩ := key π a
  rw [hodd]
  unfold faceKernel
  have one : ∀ M : Matrix (ZMod N) (ZMod N) ℂ,
      ∃ c : ℂ, c ^ N = 1 ∧ M = c • M := fun M => ⟨1, one_pow _, (one_smul _ M).symm⟩
  rcases hw with h | h | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩
  · rw [h]
    convert one _ using 4
    simp only [wordKernel]
    rcases Nat.mod_two_eq_zero_or_one (orderWord π).length with e | e <;> simp [e]
  · rw [h]
    convert one _ using 4
    simp only [wordKernel, List.length_cons, ← mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (orderWord (genPerm a * π)).length with e | e
    · simp [e, Nat.succ_mod_two_eq_one_iff.2 e, genKernel_not_mul]
    · simp [e, Nat.succ_mod_two_eq_zero_iff.2 e, genKernel_mul_not]
  all_goals
    obtain ⟨c, hc, hb⟩ := genKernel_braid hN s
    have hc0 : c ≠ 0 := by rintro rfl; simp [NeZero.ne N] at hc
  · rw [h, h']
    refine ⟨c, hc, ?_⟩
    simp only [wordKernel, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod,
      decide_true, Bool.xor_true, reduceIte, one_ne_zero, mul_one]
    rw [← mul_assoc (genKernel N s false), hb, Matrix.mul_smul, ← mul_assoc, ← mul_assoc,
      genKernel_not_mul, one_mul]
  · rw [h, h']
    refine ⟨c⁻¹, by rw [inv_pow, hc, inv_one], ?_⟩
    simp only [wordKernel, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod,
      decide_false, zero_ne_one, Bool.xor_false, reduceIte, one_ne_zero, mul_one]
    rw [← mul_assoc (genKernel N s false), hb, smul_smul, inv_mul_cancel₀ hc0, one_smul,
      mul_assoc]

end SpineCalculus.Dilogarithm

end
