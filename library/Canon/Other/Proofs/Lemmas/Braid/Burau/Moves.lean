import Canon.Other.Proofs.Lemmas.Braid.Burau.Form
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Stabilisation

/-!
# The Burau minor under the moves on words

For one colour the coloured Burau matrix is the Burau matrix. Its minor is affine in a crossing,
obeys the braid relations at the top, vanishes when a strand is added and is kept by a positive
stabilisation.
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup Matrix

variable {n m : ℕ} {R : Type*} [CommRing R]

/-- One colour passes to itself. -/
theorem labelThrough_const {A : Type*} (t : A) :
    ∀ w : BraidWord n, labelThrough w (fun _ => t) = fun _ => t
  | [] => rfl
  | _ :: w => labelThrough_const t w

/-- The matrix of a word on one colour, from its first letter. -/
theorem burauMatrix_cons_const (t : Rˣ) (l : Fin (n - 1) × Bool) (w : BraidWord n) :
    burauMatrix (l :: w) (fun _ => t) = burauMatrix w (fun _ => t) * burauLetter (fun _ => t) l :=
  rfl

/-- A letter on one colour differs from the identity by a matrix of rank one. -/
theorem burauLetter_const (t : Rˣ) (i : Fin (n - 1)) (b : Bool) :
    burauLetter (fun _ => t) (i, b) = 1 + (bif b then (1 : R) else ((t⁻¹ : Rˣ) : R)) •
      vecMulVec (Pi.single (left i) (-1) + Pi.single (right i) (t : R))
        (Pi.single (left i) 1 + Pi.single (right i) (-1)) := by
  have hne := left_ne_right i
  ext p q
  simp only [burauLetter, of_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Matrix.one_apply, smul_eq_mul, Pi.add_apply]
  rcases em (p = left i) with h₁ | h₁
  · subst p
    rcases em (q = left i) with hq₁ | hq₁
    · subst q
      cases b <;> simp [hne] <;> linear_combination t.inv_mul
    rcases em (q = right i) with hq₂ | hq₂
    · subst q
      cases b <;> simp [hne, hne.symm]
    · cases b <;> simp [hq₁, hq₂, Ne.symm hq₁]
  rcases em (p = right i) with h₂ | h₂
  · subst p
    rcases em (q = left i) with hq₁ | hq₁
    · subst q
      cases b <;> simp [hne, hne.symm]
    rcases em (q = right i) with hq₂ | hq₂
    · subst q
      cases b <;> simp [hne.symm] <;> ring
    · cases b <;> simp [hq₁, hq₂, Ne.symm hq₂, hne.symm]
  · simp [h₁, h₂, Pi.single_apply, eq_comm]

/-- The minor is affine in a crossing: a crossing with exponent the parameter `c` on top gives
the combination of the minors with and without a positive crossing. -/
theorem burauMinor_cons_const (t : Rˣ) (i : Fin (m + 1 - 1)) (b : Bool) (w : BraidWord (m + 1)) :
    burauMinor ((i, b) :: w) (fun _ => t) = burauMinor w (fun _ => t) +
      (bif b then (1 : R) else ((t⁻¹ : Rˣ) : R)) *
        (burauMinor ((i, true) :: w) (fun _ => t) - burauMinor w (fun _ => t)) := by
  set a : Fin (m + 1) → R := Pi.single (left i) (-1) + Pi.single (right i) (t : R)
  set β : Fin (m + 1) → R := Pi.single (left i) 1 + Pi.single (right i) (-1)
  set M := burauMatrix w (fun _ => t) with hM
  set A := (1 - M).submatrix Fin.castSucc Fin.castSucc
  have h : ∀ b, burauMinor ((i, b) :: w) (fun _ => t) = (A + (bif b then (1 : R) else
      ((t⁻¹ : Rˣ) : R)) • vecMulVec ((-(M *ᵥ a)) ∘ Fin.castSucc) (β ∘ Fin.castSucc)).det := by
    intro b
    rw [burauMinor, burauMatrix_cons_const]
    refine congrArg Matrix.det ?_
    rw [burauLetter_const, ← hM,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec]
    ext p q
    simp [A, vecMulVec_apply, a, β]
    ring
  rw [h, h true, det_add_smul_rankOne]
  simp only [cond_true, one_smul]
  rfl

/-- Two positive letters apart commute on colours. -/
theorem colourThrough_comm {G : Type*} [Group G] {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 < j)
    (x : Fin n → G) :
    colourThrough [(i, true), (j, true)] x = colourThrough [(j, true), (i, true)] x := by
  have h : ∀ a b : Fin n, a = b ↔ (a : ℕ) = b := fun a b => Fin.ext_iff
  funext p
  simp only [colourThrough, letterColour, h, left, right]
  split_ifs <;> first | rfl | omega

/-- The braid relation on colours. -/
theorem colourThrough_braid {G : Type*} [Group G] {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    (x : Fin n → G) :
    colourThrough [(i, true), (j, true), (i, true)] x =
      colourThrough [(j, true), (i, true), (j, true)] x := by
  have h₁ : left j = right i := Fin.ext (by simp [left, right]; omega)
  have n₁ := left_ne_right i
  have n₂ := left_ne_right j
  have n₃ : left i ≠ right j := fun h => by simp [Fin.ext_iff, left, right] at h; omega
  rw [h₁] at n₂
  funext p
  rcases em (p = left i) with rfl | hp₁
  · simp [colourThrough, letterColour, h₁, n₁, n₃, n₂.symm, n₃.symm]
  rcases em (p = right i) with rfl | hp₂
  · simp [colourThrough, letterColour, h₁, n₁, n₃, n₁.symm, n₂.symm, n₃.symm, mul_assoc]
  rcases em (p = right j) with rfl | hp₃
  · simp [colourThrough, letterColour, h₁, n₁, n₃, n₁.symm, n₂.symm, n₃.symm, mul_assoc]
  · simp [colourThrough, letterColour, h₁, hp₁, hp₂, hp₃]

/-- The minor for one colour under a change at the top. -/
theorem burauMinor_append_congr (t : Rˣ) {u v : BraidWord (m + 1)} (w : BraidWord (m + 1))
    (h : burauMatrix u (fun _ => t) = burauMatrix v (fun _ => t)) :
    burauMinor (u ++ w : BraidWord (m + 1)) (fun _ => t) =
      burauMinor (v ++ w : BraidWord (m + 1)) (fun _ => t) := by
  rw [burauMinor, burauMinor, burauMatrix_append, burauMatrix_append, labelThrough_const,
    labelThrough_const, h]

/-- A strand added on the right keeps the matrix and is left alone. -/
theorem burauMatrix_addStrand (t : Rˣ) : ∀ (w : BraidWord (m + 1)) (p q : Fin (m + 1)),
    burauMatrix (addStrand w) (fun _ => t) p.castSucc q.castSucc = burauMatrix w (fun _ => t) p q ∧
      burauMatrix (addStrand w) (fun _ => t) p.castSucc (Fin.last (m + 1)) = 0
  | [], p, q => by
    have e : addStrand ([] : BraidWord (m + 1)) = [] := rfl
    simp [e, burauMatrix, Matrix.one_apply, (Fin.castSucc_lt_last p).ne]
  | (i, b) :: w, p, q => by
    have e : addStrand ((i, b) :: w) = (i.castSucc, b) :: addStrand w := rfl
    have hl : left (i.castSucc : Fin (m + 1 + 1 - 1)) = (left i).castSucc := rfl
    have hr : right (i.castSucc : Fin (m + 1 + 1 - 1)) = (right i).castSucc := rfl
    have hrow : ∀ k : Fin (m + 1), ∀ c : Fin (m + 1 + 1),
        burauLetter (fun _ => t) (i.castSucc, b) k.castSucc c =
          Fin.lastCases 0 (fun c' => burauLetter (fun _ => t) (i, b) k c') c := by
      intro k c
      simp only [burauLetter, of_apply, hl, hr, Fin.castSucc_inj]
      cases c using Fin.lastCases <;> split_ifs <;>
        simp [Pi.single_apply, (Fin.castSucc_lt_last _).ne']
    rw [e, burauMatrix_cons_const, burauMatrix_cons_const]
    constructor
    · simp only [Matrix.mul_apply]
      rw [Fin.sum_univ_castSucc, (burauMatrix_addStrand t w p q).2, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(burauMatrix_addStrand t w p k).1, hrow, Fin.lastCases_castSucc]
    · rw [Matrix.mul_apply, Fin.sum_univ_castSucc, (burauMatrix_addStrand t w p q).2, zero_mul,
        add_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [hrow, Fin.lastCases_last, mul_zero]

/-- The minor vanishes when a strand is added. -/
theorem burauMinor_addStrand (t : Rˣ) (w : BraidWord (m + 1)) :
    burauMinor (addStrand w) (fun _ => t) = 0 := by
  have h : (1 - burauMatrix (addStrand w) fun _ => t).submatrix Fin.castSucc Fin.castSucc =
      1 - burauMatrix w fun _ => t := by
    ext p q
    simp [(burauMatrix_addStrand t w p q).1, Matrix.one_apply]
  have hv : (fun p => (tailProduct (fun _ => t) p : R)) ᵥ* (1 - burauMatrix w fun _ => t) = 0 := by
    have h := tailProduct_vecMul_burauMatrix w fun _ => t
    rw [labelThrough_const] at h
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, h, sub_self]
  have h' := congrArg (fun v => v ᵥ* (1 - burauMatrix w fun _ => t).adjugate) hv
  simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, zero_vecMul] at h'
  rw [burauMinor, h]
  simpa [tailProduct_last] using congrFun h' (Fin.last m)

/-- A positive stabilisation keeps the minor. -/
theorem burauMinor_stabilisation (t : Rˣ) (w : BraidWord (m + 1)) :
    burauMinor ((Fin.last m, true) :: addStrand w : BraidWord (m + 1 + 1)) (fun _ => t) =
      burauMinor w (fun _ => t) := by
  set X := (1 - burauMatrix ((Fin.last m, true) :: addStrand w : BraidWord (m + 1 + 1))
    fun _ => t).submatrix Fin.castSucc Fin.castSucc
  have hl : left (Fin.last m : Fin (m + 1 + 1 - 1)) = (Fin.last m).castSucc := rfl
  have hr : right (Fin.last m : Fin (m + 1 + 1 - 1)) = Fin.last (m + 1) := rfl
  have hent : ∀ p q : Fin (m + 1), X p q = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) p q -
      if q = Fin.last m then 0 else burauMatrix w (fun _ => t) p q := by
    intro p q
    simp only [X, submatrix_apply, Matrix.sub_apply]
    rw [burauMatrix_cons_const, mul_burauLetter_apply, hl, hr]
    simp [Matrix.one_apply, (burauMatrix_addStrand t w p q).1,
      (burauMatrix_addStrand t w p q).2]
  show X.det = _
  rw [Matrix.det_succ_column X (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · rw [hent, if_pos rfl, Matrix.one_apply_eq, Fin.succAbove_last]
    simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, sub_zero, mul_one, one_mul]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    simp [hent, (Fin.castSucc_lt_last b).ne]
  · intro p _ hp
    simp [hent, hp]
  · simp

end Canon.BraidWord
