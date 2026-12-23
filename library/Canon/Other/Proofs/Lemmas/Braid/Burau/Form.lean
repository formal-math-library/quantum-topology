import Canon.Other.Proofs.Lemmas.Braid.Burau.Minor

/-!
# The form kept by coloured Burau matrices

An upper triangular matrix made of the colours is carried by the coloured Burau matrices, with
the colours inverted on one side, to that of the colours below (Squier's form, in several
colours). When the colours come back this makes the minor of the matrix symmetric: with all
colours inverted it is the minor times a sign and a monomial in the colours.

## Main results

* `Canon.BraidWord.det_burauMatrix`
* `Canon.BraidWord.burauMinor_inv`

## See more

* C. C. Squier, *The Burau representation is unitary*, Proc. Amer. Math. Soc. 90 (1984).
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup Matrix

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The product over the crossings of the colour of a crossing or its inverse, by its letter. -/
def crossingProduct {A : Type*} [CommGroup A] : BraidWord n → (Fin n → A) → A
  | [], _ => 1
  | l :: w, T => (bif l.2 then T (right l.1) else (T (left l.1))⁻¹) *
      crossingProduct w (labelBelow l T)

/-- A homomorphism carries crossing products to crossing products. -/
theorem map_crossingProduct {A B : Type*} [CommGroup A] [CommGroup B] (φ : A →* B) :
    ∀ (w : BraidWord n) (T : Fin n → A), φ (crossingProduct w T) = crossingProduct w (φ ∘ T)
  | [], _ => map_one φ
  | (i, b) :: w, T => by
    rw [crossingProduct, map_mul, map_crossingProduct φ w]
    cases b <;> simp [crossingProduct] <;> rfl

/-- A column of a matrix times the matrix of a positive crossing. -/
theorem mul_burauLetter_apply (X : Matrix (Fin n) (Fin n) R) (T : Fin n → Rˣ) (i : Fin (n - 1))
    (a q : Fin n) : (X * burauLetter T (i, true)) a q =
      if q = left i then X a (right i) * (T (right i) : R)
      else if q = right i then X a (left i) + X a (right i) * (1 - (T (left i) : R))
      else X a q := by
  have hne := left_ne_right i
  rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_compl (left i),
    ← Finset.add_sum_erase _ _ (show right i ∈ ({left i} : Finset _)ᶜ by simp [hne.symm]),
    Finset.sum_congr rfl (g := fun p => X a p * (Pi.single p 1 : Fin n → R) q) fun p hp => by
      simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton] at hp
      simp [burauLetter, hp.1, hp.2]]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_erase,
    Finset.mem_compl, Finset.mem_singleton]
  split_ifs with h₁ h₂ <;> subst_vars <;> simp_all [burauLetter, hne.symm]

/-- The determinant of the matrix of a crossing. -/
theorem det_burauLetter (T : Fin n → Rˣ) (l : Fin (n - 1) × Bool) :
    (burauLetter T l).det =
      -((bif l.2 then T (right l.1) else (T (left l.1))⁻¹ : Rˣ) : R) := by
  obtain ⟨i, b⟩ := l
  have hne := left_ne_right i
  have key : ∀ x y z w : R, (∀ p, burauLetter T (i, b) p = if p = left i then
      Pi.single (left i) x + Pi.single (right i) y else if p = right i then
        Pi.single (left i) z + Pi.single (right i) w else Pi.single p 1) →
      (burauLetter T (i, b)).det = x * w - y * z := by
    intro x y z w h
    set e : Fin n → R := Pi.single (left i) 1
    set f : Fin n → R := Pi.single (right i) 1
    have hM : burauLetter T (i, b) =
        ((1 : Matrix (Fin n) (Fin n) R).updateRow (left i) (x • e + y • f)).updateRow (right i)
          (z • e + w • f) := by
      ext p q
      rw [h p]
      rcases em (p = right i) with rfl | h₂
      · simp [hne.symm, e, f, Pi.single_apply]
      rcases em (p = left i) with rfl | h₁
      · simp [h₂, e, f, Pi.single_apply]
      · simp [h₁, h₂, Pi.single_apply, Matrix.one_apply, eq_comm]
    have hone : ∀ p, (1 : Matrix (Fin n) (Fin n) R) p = Pi.single p 1 := fun p => by
      ext q; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    have h1 : (((1 : Matrix (Fin n) (Fin n) R).updateRow (left i) e).updateRow (right i) f).det
        = 1 := by
      rw [show e = (1 : Matrix (Fin n) (Fin n) R) (left i) from (hone _).symm,
        show f = (1 : Matrix (Fin n) (Fin n) R) (right i) from (hone _).symm,
        updateRow_eq_self, updateRow_eq_self, det_one]
    have h2 : (((1 : Matrix (Fin n) (Fin n) R).updateRow (left i) f).updateRow (right i) e).det
        = -1 := by
      have : ((1 : Matrix (Fin n) (Fin n) R).updateRow (left i) f).updateRow (right i) e =
          (1 : Matrix (Fin n) (Fin n) R).submatrix (Equiv.swap (left i) (right i)) id := by
        ext p q
        rcases em (p = right i) with rfl | h₂
        · simp [e, hone]
        rcases em (p = left i) with rfl | h₁
        · simp [h₂, f, hone]
        · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne, hone]
      rw [this, det_permute, Equiv.Perm.sign_swap hne, det_one]
      simp
    have h3 : ∀ g, (((1 : Matrix (Fin n) (Fin n) R).updateRow (left i) g).updateRow (right i)
        g).det = 0 := fun g => det_zero_of_row_eq hne (by simp [hne])
    have h4 : ∀ g, (((1 : Matrix (Fin n) (Fin n) R).updateRow (left i) (x • e + y • f)).updateRow
        (right i) g).det = x * (((1 : Matrix (Fin n) (Fin n) R).updateRow (left i) e).updateRow
          (right i) g).det + y * (((1 : Matrix (Fin n) (Fin n) R).updateRow (left i) f).updateRow
          (right i) g).det := by
      intro g
      rw [updateRow_comm _ hne, det_updateRow_add, det_updateRow_smul, det_updateRow_smul,
        updateRow_comm _ hne.symm, updateRow_comm _ hne.symm]
    rw [hM, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, h4, h4, h1, h2, h3, h3]
    ring
  cases b
  · rw [key (((T (left i))⁻¹ : Rˣ) * ((T (right i) : R) - 1)) (((T (left i))⁻¹ : Rˣ) : R) 1 0
      fun p => by funext q; simp [burauLetter]]
    simp
  · rw [key 0 1 (T (right i) : R) (1 - (T (left i) : R)) fun p => by funext q; simp [burauLetter]]
    simp

/-- The determinant of a coloured Burau matrix. -/
theorem det_burauMatrix : ∀ (w : BraidWord n) (T : Fin n → Rˣ),
    (burauMatrix w T).det = (-1) ^ w.length * ((crossingProduct w T : Rˣ) : R)
  | [], T => by simp [burauMatrix, crossingProduct]
  | l :: w, T => by
    rw [burauMatrix, Matrix.det_mul, det_burauMatrix w, det_burauLetter, List.length_cons,
      crossingProduct, Units.val_mul, pow_succ]
    ring

/-- The upper triangular form of the colours. -/
def colourForm (T : Fin n → Rˣ) : Matrix (Fin n) (Fin n) R :=
  .of fun p q =>
    if p = q then ∏ s ∈ Finset.univ.erase p, (1 - (T s : R))
    else if p < q then (∏ s, (1 - (T s : R))) * ∏ s ∈ Finset.Ioc p q, (((T s)⁻¹ : Rˣ) : R)
    else 0

/-- The form is kept by a positive crossing. -/
theorem colourForm_burauLetter_positive (T : Fin n → Rˣ) (i : Fin (n - 1)) :
    (burauLetter (fun p => (T p)⁻¹) (i, true))ᵀ * colourForm (labelBelow (i, true) T) *
      burauLetter T (i, true) = colourForm T := by
  have hne := left_ne_right i
  set l := left i
  set r := right i
  set T' : Fin n → Rˣ := labelBelow (i, true) T with hT'
  have hT'l : T' l = T r := by simp [hT', labelBelow, l, r]
  have hT'r : T' r = T l := by simp [hT', labelBelow, l, r]
  have hval : (r : ℕ) = (l : ℕ) + 1 := rfl
  set P := ∏ s, (1 - (T s : R)) with hP
  have hP' : ∏ s, (1 - (T' s : R)) = P :=
    Fintype.prod_equiv (Equiv.swap l r) _ _ fun _ => rfl
  have hD' : ∀ p, ∏ s ∈ Finset.univ.erase p, (1 - (T' s : R)) =
      ∏ s ∈ Finset.univ.erase (Equiv.swap l r p), (1 - (T s : R)) := fun p =>
    Finset.prod_equiv (Equiv.swap l r) (fun s => by simp) fun _ _ => rfl
  set C : (Fin n → Rˣ) → Fin n → Fin n → R := fun S p q =>
    ∏ s ∈ Finset.Ioc p q, (((S s)⁻¹ : Rˣ) : R) with hC
  have hC' : ∀ p q, p ≠ l → q ≠ l → C T' p q = C T p q := fun p q hp hq => by
    refine Finset.prod_equiv (Equiv.swap l r) (fun s => ?_) fun _ _ => rfl
    simp only [Finset.mem_Ioc, Equiv.swap_apply_def, Fin.lt_def, Fin.le_def, ne_eq,
      Fin.ext_iff] at hp hq ⊢
    split_ifs <;> simp_all <;> omega
  have hI : ∀ p, p < r → Finset.Ioc p r = insert r (Finset.Ioc p l) := fun p hp => by
    ext s
    simp only [Finset.mem_Ioc, Finset.mem_insert, Fin.lt_def, Fin.le_def, Fin.ext_iff] at hp ⊢
    omega
  have hup : ∀ S p, p < r → C S p r = (((S r)⁻¹ : Rˣ) : R) * C S p l := fun S p hp => by
    rw [hC]; dsimp only
    rw [hI p hp, Finset.prod_insert fun h =>
        absurd (Fin.le_def.1 (Finset.mem_Ioc.1 h).2) (by omega)]
  have hlow : ∀ S q, r ≤ q → C S l q = (((S r)⁻¹ : Rˣ) : R) * C S r q := fun S q hq => by
    have : Finset.Ioc l q = insert r (Finset.Ioc r q) := by
      ext s
      simp only [Finset.mem_Ioc, Finset.mem_insert, Fin.lt_def, Fin.le_def, Fin.ext_iff] at hq ⊢
      omega
    rw [hC]; dsimp only
    rw [this, Finset.prod_insert (by simp)]
  have hll : ∀ S, C S l l = 1 := fun S => by simp [hC]
  ext p q
  rw [mul_burauLetter_apply]
  have hleft : ∀ c, ((burauLetter (fun p => (T p)⁻¹) (i, true))ᵀ * colourForm T') p c =
      if p = l then colourForm T' r c * (((T r)⁻¹ : Rˣ) : R)
      else if p = r then colourForm T' l c + colourForm T' r c * (1 - (((T l)⁻¹ : Rˣ) : R))
      else colourForm T' p c := by
    intro c
    rw [← Matrix.transpose_apply (_ * colourForm T') c p, Matrix.transpose_mul,
      Matrix.transpose_transpose, mul_burauLetter_apply]
    simp only [Matrix.transpose_apply]
    rfl
  simp only [hleft]
  have hJ : ∀ S a b, colourForm S a b = if a = b then ∏ s ∈ Finset.univ.erase a, (1 - (S s : R))
      else if a < b then (∏ s, (1 - (S s : R))) * C S a b else 0 := fun _ _ _ => rfl
  have hDl : (∏ s ∈ Finset.univ.erase l, (1 - (T s : R))) * (1 - (T l : R)) = P :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ l)
  simp only [show left i = l from rfl, show right i = r from rfl, hJ, hP', hD', ← hP]
  rcases em (q = l) with rfl | hql
  · rcases em (p = l) with rfl | hpl
    · simp
    rcases em (p = r) with rfl | hpr
    · have hlr : l < r := Fin.lt_def.2 (by omega)
      simp only [hne, hne.symm, if_true, if_false, Equiv.swap_apply_right, hlr, hup T' l hlr, hll,
        hT'r, lt_irrefl, hlr.not_gt, mul_one]
      linear_combination (-(T r : R) * (((T l)⁻¹ : Rˣ) : R)) * hDl -
        ((T r : R) * (∏ s ∈ Finset.univ.erase l, (1 - (T s : R)))) * (T l).inv_mul
    · simp only [hpl, hpr, if_false, if_true]
      have hiff : p < r ↔ p < l := by
        simp only [Fin.lt_def, Fin.ext_iff] at hpl hpr ⊢; omega
      simp only [hiff]
      split_ifs with h
      · rw [hC' p r hpl hne.symm, hup T p (hiff.2 h)]
        simp [mul_comm, mul_left_comm]
      · simp
  rcases em (q = r) with rfl | hqr
  · rcases em (p = l) with rfl | hpl
    · have hlr : l < r := Fin.lt_def.2 (by omega)
      simp only [hne, hne.symm, if_true, if_false, hlr, hlr.not_gt, hup T l hlr, hll,
        Equiv.swap_apply_right, Equiv.swap_apply_left, lt_irrefl]
      linear_combination (((T r)⁻¹ : Rˣ) : R) * hDl
    rcases em (p = r) with rfl | hpr
    · have hlr : l < r := Fin.lt_def.2 (by omega)
      simp only [hne, hne.symm, if_true, if_false, hlr, hlr.not_gt, hup T' l hlr, hll, hT'r,
        Equiv.swap_apply_right, Equiv.swap_apply_left, lt_irrefl]
      linear_combination (-(((T l)⁻¹ : Rˣ) : R) * (1 - (T l : R))) * hDl -
        ((∏ s ∈ Finset.univ.erase l, (1 - (T s : R))) * (1 - (T l : R))) * (T l).inv_mul
    · simp only [hpl, hpr, hne, hne.symm, if_false, if_true]
      have hiff : p < r ↔ p < l := by
        simp only [Fin.lt_def, Fin.ext_iff] at hpl hpr ⊢; omega
      simp only [hiff]
      split_ifs with h
      · have e₁ : C T' p r = (((T r)⁻¹ : Rˣ) : R) * C T p l := by
          rw [hC' p r hpl hne.symm, hup T p (hiff.2 h)]
        have e₂ := hup T' p (hiff.2 h)
        rw [hT'r, e₁] at e₂
        have e₃ : C T' p l = (T l : R) * ((((T r)⁻¹ : Rˣ) : R) * C T p l) := by
          rw [e₂, ← mul_assoc, Units.mul_inv, one_mul]
        rw [e₁, e₃, hup T p (hiff.2 h)]
        ring
      · simp
  · simp only [hql, hqr, if_false]
    rcases em (p = l) with rfl | hpl
    · have hiff : l < q ↔ r < q := by
        simp only [Fin.lt_def, Fin.ext_iff] at hql hqr ⊢; omega
      simp only [if_true, Ne.symm hql, Ne.symm hqr, if_false, hiff]
      split_ifs with h
      · rw [hlow T q h.le, hC' r q hne.symm hql]
        ring
      · simp
    rcases em (p = r) with rfl | hpr
    · have hiff : l < q ↔ r < q := by
        simp only [Fin.lt_def, Fin.ext_iff] at hql hqr ⊢; omega
      simp only [hne.symm, if_true, Ne.symm hql, Ne.symm hqr, if_false, hiff]
      split_ifs with h
      · rw [hlow T' q h.le, hC' r q hne.symm hql, hT'r]
        ring
      · simp
    · simp only [hpl, hpr, if_false, Equiv.swap_apply_of_ne_of_ne hpl hpr, hC' p q hpl hql]

/-- The form is kept by a word, from the colours above it to those below. -/
theorem colourForm_burauMatrix : ∀ (w : BraidWord n) (T : Fin n → Rˣ),
    (burauMatrix w fun p => (T p)⁻¹)ᵀ * colourForm (labelThrough w T) * burauMatrix w T =
      colourForm T
  | [], T => by simp [burauMatrix, labelThrough]
  | (i, b) :: w, T => by
    have hl : colourForm T = (burauLetter (fun p => (T p)⁻¹) (i, b))ᵀ *
        colourForm (labelBelow (i, b) T) * burauLetter T (i, b) := by
      cases b
      · set T' : Fin n → Rˣ := labelBelow (i, false) T with hT'
        have hTT : labelBelow (i, true) T' = T := by
          funext p; simp [hT', labelBelow]
        have hcancel : ∀ S : Fin n → Rˣ,
            burauLetter (labelBelow (i, false) S) (i, true) * burauLetter S (i, false) = 1 :=
          fun S => by
          have h := burauMatrix_congr (u := [(i, false), (i, true)]) (v := []) S
            fun x => letterColour_cancel i false x
          simpa [burauMatrix] using h
        have h := colourForm_burauLetter_positive T' i
        rw [hTT] at h
        rw [← h]
        have h₁ := hcancel T
        have h₂ := congrArg Matrix.transpose (hcancel fun p => (T p)⁻¹)
        rw [transpose_mul, transpose_one] at h₂
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
        change colourForm T = (burauLetter (fun p => (T p)⁻¹) (i, false))ᵀ *
          (burauLetter (labelBelow (i, false) fun p => (T p)⁻¹) (i, true))ᵀ * colourForm T *
            burauLetter (labelBelow (i, false) T) (i, true) * burauLetter T (i, false)
        rw [h₂, one_mul, Matrix.mul_assoc, h₁, mul_one]
      · exact (colourForm_burauLetter_positive T i).symm
    have hw := colourForm_burauMatrix w (labelBelow (i, b) T)
    rw [hl, burauMatrix, labelThrough, burauMatrix, transpose_mul, ← hw]
    simp only [Matrix.mul_assoc]
    rfl

variable {m : ℕ}

/-- The tail products, weighted by the differences from one, add up to one less the product. -/
theorem sum_one_sub_mul_tailProduct : ∀ {n : ℕ} (T : Fin n → Rˣ),
    ∑ p, (1 - (T p : R)) * (tailProduct T p : R) = 1 - ∏ p, (T p : R)
  | 0, T => by simp
  | n + 1, T => by
    have h := sum_one_sub_mul_tailProduct fun p => T p.succ
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    simp only [tailProduct, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, Units.coe_prod] at h ⊢
    linear_combination h

/-- When the colours come back, the minor with all colours inverted is the minor times a sign
and the product of the first colours, divided by the determinant. -/
theorem burauMinor_inv [IsDomain R] {w : BraidWord (m + 1)} {T : Fin (m + 1) → Rˣ}
    (hT : labelThrough w T = T) (hne : ∀ p, (T p : R) ≠ 1) :
    burauMinor w (fun p => (T p)⁻¹) * ((crossingProduct w T : Rˣ) : R) =
      (-1) ^ (m + w.length) * (∏ s ∈ Finset.univ.erase (Fin.last m), (T s : R)) *
        burauMinor w T := by
  set M := burauMatrix w T with hM
  set S : Fin (m + 1) → Rˣ := fun p => (T p)⁻¹ with hS
  set N := burauMatrix w S with hN
  set J := colourForm T with hJ
  set l := Fin.last m with hl
  have hform : Nᵀ * J * M = J := by
    have h := colourForm_burauMatrix w T
    rwa [hT] at h
  have hS' : labelThrough w S = S := by
    conv_rhs => rw [hS, ← hT]
    exact (map_labelThrough (fun x : Rˣ => x⁻¹) w T).symm
  set P := ∏ s, (1 - (T s : R)) with hP
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => sub_ne_zero.2 (hne p).symm
  have hJdet : J.det ≠ 0 := by
    rw [det_of_isUpperTriangular (M := J) fun a b hab => ?_]
    · refine Finset.prod_ne_zero_iff.2 fun p _ => ?_
      simp only [hJ, colourForm, of_apply, if_true]
      exact Finset.prod_ne_zero_iff.2 fun s _ => sub_ne_zero.2 (hne s).symm
    · have hab : b < a := hab
      simp [hJ, colourForm, hab.ne', hab.not_gt]
  have h0 : (1 - M).det = 0 := by
    have hv : (fun p => (tailProduct T p : R)) ᵥ* (1 - M) = 0 := by
      have h := tailProduct_vecMul_burauMatrix w T
      rw [hT] at h
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, h, sub_self]
    have h := congrArg (fun v => v ᵥ* (1 - M).adjugate) hv
    simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, zero_vecMul] at h
    simpa [tailProduct_last] using congrFun h l
  have hMA : M * (1 - M).adjugate = (1 - M).adjugate := by
    have h := mul_adjugate (1 - M)
    rw [h0, zero_smul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hrel : (1 - N)ᵀ * J * M = (-1 : R) • (J * (1 - M)) := by
    rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hform,
      Matrix.mul_sub, Matrix.mul_one, neg_smul, one_smul, neg_sub]
  have hadj := congrArg Matrix.adjugate hrel
  rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_smul, adjugate_mul_distrib,
    Fintype.card_fin, Nat.add_sub_cancel] at hadj
  have key : M.det • ((1 - N)ᵀ.adjugate * J) = (-1 : R) ^ m • (J * (1 - M).adjugate) := by
    have h := congrArg (fun X => J * (M * X) * J) hadj
    simp only [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul] at h
    rw [Matrix.mul_assoc J M, hMA, Matrix.mul_assoc _ J.adjugate J, adjugate_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul] at h
    ext a b
    have e := congrFun (congrFun h a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at e ⊢
    refine mul_left_cancel₀ hJdet ?_
    linear_combination e
  have hll := congrFun (congrFun key l) l
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at hll
  have hJl : ∀ k, J l k * (1 - (T k : R)) = if k = l then P else 0 := fun k => by
    rcases em (k = l) with rfl | hk
    · simp [hJ, colourForm, hP, Finset.prod_erase_mul]
    · simp only [hJ, colourForm, of_apply]
      rw [if_neg (Ne.symm hk), if_neg (Fin.le_last k).not_gt, if_neg hk, zero_mul]
  have hright : (∑ k, J l k * (1 - M).adjugate k l) * (1 - (T l : R)) = burauMinor w T * P := by
    rw [Finset.sum_mul]
    simp only [mul_assoc, hM, adjugate_one_sub_burauMatrix hT, tailProduct_last, hl,
      Units.val_one, mul_one]
    simp only [mul_left_comm (J _ _), ← Finset.mul_sum, ← hl, hJl, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hleft : (∑ k, (1 - N)ᵀ.adjugate l k * J k l) * (1 - (S l : R)) =
      -(burauMinor w S * P * ∏ s, (S s : R)) := by
    have hsum : ∑ k, (1 - (S k : R)) * J k l = -(P * ∏ s, (S s : R)) := by
      have hk : ∀ k, k ≠ l → J k l = P * (tailProduct S k : R) := fun k hk => by
        have hlt : k < l := (Fin.le_last k).lt_of_ne hk
        have hI : Finset.Ioc k l = Finset.Ioi k := by
          ext x; simp [hl, Fin.le_last]
        simp only [hJ, colourForm, of_apply, if_neg hk, if_pos hlt, hI, hP, tailProduct, hS,
          Units.coe_prod]
      have hd : (1 - (S l : R)) * J l l = -((S l : R) * P) := by
        rw [hP, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
        simp only [hJ, colourForm, of_apply, if_true, hS]
        linear_combination (∏ s ∈ Finset.univ.erase l, (1 - (T s : R))) * (-(T l).inv_mul)
      have ht := sum_one_sub_mul_tailProduct S
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l), tailProduct_last, Units.val_one] at ht
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l), hd,
        Finset.sum_congr rfl fun k hk' => by
          rw [hk k (Finset.ne_of_mem_erase hk'), mul_left_comm], ← Finset.mul_sum]
      linear_combination P * ht
    rw [Finset.sum_mul, ← adjugate_transpose]
    simp only [transpose_apply]
    rw [show -(burauMinor w S * P * ∏ s, (S s : R)) = burauMinor w S * -(P * ∏ s, (S s : R)) by
      ring, ← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_right_comm, hN, adjugate_one_sub_burauMatrix hS', tailProduct_last]
    simp
    ring
  have hprod : (∏ s, (S s : R)) * ∏ s, (T s : R) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun s _ => (T s).inv_mul
  rw [← Finset.mul_prod_erase _ (fun s => (T s : R)) (Finset.mem_univ l)] at hprod
  have hSl : 1 - (S l : R) = -(S l : R) * (1 - (T l : R)) := by
    simp only [hS]
    linear_combination -(T l).inv_mul
  have hdet : M.det = (-1) ^ w.length * ((crossingProduct w T : Rˣ) : R) := det_burauMatrix w T
  have e : M.det * burauMinor w S * (∏ s, (S s : R)) * P =
      (-1) ^ m * (S l : R) * burauMinor w T * P := by
    have h := congrArg (· * (1 - (S l : R))) hll
    simp only [mul_assoc] at h
    rw [hleft, hSl, show ∀ x : R, (-1) ^ m * (x * (-(S l : R) * (1 - (T l : R)))) =
      (-1) ^ m * -(S l : R) * (x * (1 - (T l : R))) from fun x => by ring, hright] at h
    linear_combination -h
  have e' := mul_right_cancel₀ hPne e
  rw [hdet] at e'
  have h₁ : ((-1 : R) ^ w.length) * (-1) ^ w.length = 1 := by
    rw [← mul_pow]; simp
  have hT1 : (S l : R) * (T l : R) = 1 := (T l).inv_mul
  linear_combination (-1 : R) ^ w.length * ((T l : R) * ∏ s ∈ Finset.univ.erase l, (T s : R)) * e'
    - burauMinor w S * ((crossingProduct w T : Rˣ) : R) * hprod
    - burauMinor w S * ((crossingProduct w T : Rˣ) : R) * (∏ s, (S s : R)) *
      ((T l : R) * ∏ s ∈ Finset.univ.erase l, (T s : R)) * h₁
    + (-1 : R) ^ (m + w.length) * burauMinor w T *
      (∏ s ∈ Finset.univ.erase l, (T s : R)) * hT1

end Canon.BraidWord
