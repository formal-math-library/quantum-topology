import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TensorMatrix

/-!
# Relations between insertions and contractions of the vector of a cup datum

The operators `cupAt i` insert the vector at the positions `i`, `i + 1`; their adjoints contract
these positions.  We prove the loop relation, the two snake relations and the interchange
relations, and express tensor products with identities through `cupAt`.
-/

namespace FreeOrth

open Matrix

variable {n k l m : ℕ}

namespace CupData

variable (D : CupData n)

/-- Omitting the inserted positions gives back the multi-index. -/
theorem ins_comp_skip {α : Type*} (i : Fin (k + 1)) (J : Fin k → α) (a b : α) :
    (fun p => ins i J a b (skip i p)) = J := by
  funext p
  have hi := i.isLt
  simp only [ins, skip]
  grind

/-- The first inserted value. -/
@[simp]
theorem ins_left {α : Type*} (i : Fin (k + 1)) (J : Fin k → α) (a b : α)
    (h : (i : ℕ) < k + 2) : ins i J a b ⟨i, h⟩ = a := by
  simp [ins]

/-- The second inserted value. -/
@[simp]
theorem ins_right {α : Type*} (i : Fin (k + 1)) (J : Fin k → α) (a b : α)
    (h : (i : ℕ) + 1 < k + 2) : ins i J a b ⟨i + 1, h⟩ = b := by
  simp [ins]

/-- Every multi-index is an insertion. -/
theorem ins_skip {α : Type*} (i : Fin (k + 1)) (I : Fin (k + 2) → α) :
    ins i (fun p => I (skip i p)) (I ⟨i, by omega⟩) (I ⟨i + 1, by omega⟩) = I := by
  funext p
  have hi := i.isLt
  simp only [ins, skip]
  split_ifs <;> congr 1 <;> ext <;> simp only [] <;> omega

/-- Insertion as an equivalence of multi-indices. -/
def insEquiv (α : Type*) (i : Fin (k + 1)) : (Fin k → α) × α × α ≃ (Fin (k + 2) → α) where
  toFun x := ins i x.1 x.2.1 x.2.2
  invFun I := (fun p => I (skip i p), I ⟨i, by omega⟩, I ⟨i + 1, by omega⟩)
  left_inv x := by simp [ins_comp_skip]
  right_inv I := ins_skip i I

/-- A sum over multi-indices, split at an insertion. -/
theorem sum_ins {M : Type*} [AddCommMonoid M] (i : Fin (k + 1))
    (f : (Fin (k + 2) → Fin n) → M) :
    ∑ I, f I = ∑ J : Fin k → Fin n, ∑ a : Fin n, ∑ b : Fin n, f (ins i J a b) := by
  rw [← (insEquiv (Fin n) i).sum_comp f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- Entries of a composition with an insertion on the left. -/
theorem cupAt_mul_apply {ι : Type*} (i : Fin (k + 1)) (X : Matrix (Fin k → Fin n) ι ℂ)
    (I : Fin (k + 2) → Fin n) (K : ι) :
    (D.cupAt i * X) I K =
      D.mat (I ⟨i, by omega⟩) (I ⟨i + 1, by omega⟩) * X (fun p => I (skip i p)) K := by
  simp [Matrix.mul_apply, cupAt, ite_mul]

/-- Entries of a composition with a contraction on the left. -/
theorem capAt_mul_apply {ι : Type*} (i : Fin (k + 1)) (Y : Matrix (Fin (k + 2) → Fin n) ι ℂ)
    (J : Fin k → Fin n) (K : ι) :
    ((D.cupAt i)ᴴ * Y) J K =
      ∑ a : Fin n, ∑ b : Fin n, star (D.mat a b) * Y (ins i J a b) K := by
  rw [Matrix.mul_apply, sum_ins i, Finset.sum_eq_single J]
  · simp [cupAt, ins_comp_skip]
  · intro J' _ hJ
    simp [cupAt, ins_comp_skip, hJ]
  · simp

/-- The loop: contracting an insertion at the same place gives the identity. -/
theorem capAt_cupAt_self {ι : Type*} (i : Fin (k + 1)) (X : Matrix (Fin k → Fin n) ι ℂ) :
    (D.cupAt i)ᴴ * (D.cupAt i * X) = X := by
  ext J K
  simp only [capAt_mul_apply, cupAt_mul_apply, ins_left, ins_right, ins_comp_skip, ← mul_assoc,
    ← Finset.sum_mul]
  have h : ∑ a, ∑ b, star (D.mat a b) * D.mat a b = 1 := by
    rw [Finset.sum_comm, ← D.trace_eq_one]
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h, one_mul]

/-- The snake with the insertion one step to the left. -/
theorem capAt_cupAt_left {ι : Type*} (i j : Fin (k + 1)) (h : (i : ℕ) = j + 1)
    (X : Matrix (Fin k → Fin n) ι ℂ) :
    (D.cupAt i)ᴴ * (D.cupAt j * X) = (D.beta : ℂ) • X := by
  ext J K
  have hi := i.isLt
  simp only [capAt_mul_apply, cupAt_mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hj : (j : ℕ) < k := by omega
  have e₁ : ∀ a b : Fin n, ins i J a b ⟨(j : ℕ), by omega⟩ = J ⟨j, hj⟩ := by
    intro a b; simp [ins, show (j : ℕ) < i by omega]
  have e₂ : ∀ a b : Fin n, ins i J a b ⟨(j : ℕ) + 1, by omega⟩ = a := by
    intro a b; simp [ins, h]
  have e₃ : ∀ a b : Fin n,
      (fun p => ins i J a b (skip j p)) = Function.update J ⟨j, hj⟩ b := by
    intro a b
    funext p
    simp only [ins, skip, Function.update_apply, Fin.ext_iff]
    grind
  simp only [e₁, e₂, e₃]
  rw [Finset.sum_comm]
  have key : ∀ b, ∑ a, star (D.mat a b) * D.mat (J ⟨j, hj⟩) a =
      ((D.beta : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) (J ⟨j, hj⟩) b := by
    intro b
    rw [← D.mul_conj]
    simp [Matrix.mul_apply, mul_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, key]
  simp [Matrix.one_apply, ite_mul]

/-- The snake with the insertion one step to the right. -/
theorem capAt_cupAt_right {ι : Type*} (i j : Fin (k + 1)) (h : (j : ℕ) = i + 1)
    (X : Matrix (Fin k → Fin n) ι ℂ) :
    (D.cupAt i)ᴴ * (D.cupAt j * X) = (D.beta : ℂ) • X := by
  ext J K
  have hi := j.isLt
  simp only [capAt_mul_apply, cupAt_mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hj : (i : ℕ) < k := by omega
  have e₁ : ∀ a b : Fin n, ins i J a b ⟨(j : ℕ), by omega⟩ = b := by
    intro a b; simp [ins, h]
  have e₂ : ∀ a b : Fin n, ins i J a b ⟨(j : ℕ) + 1, by omega⟩ = J ⟨i, hj⟩ := by
    intro a b; simp only [ins]; grind
  have e₃ : ∀ a b : Fin n,
      (fun p => ins i J a b (skip j p)) = Function.update J ⟨i, hj⟩ a := by
    intro a b
    funext p
    simp only [ins, skip, Function.update_apply, Fin.ext_iff]
    grind
  simp only [e₁, e₂, e₃]
  have key : ∀ a, ∑ b, star (D.mat a b) * D.mat b (J ⟨i, hj⟩) =
      ((D.beta : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) a (J ⟨i, hj⟩) := by
    intro a
    rw [← D.conj_mul]
    simp [Matrix.mul_apply]
  simp only [← mul_assoc, ← Finset.sum_mul, key]
  simp [Matrix.one_apply, ite_mul]

/-- A contraction commutes past an insertion two or more steps to its left. -/
theorem capAt_cupAt_far_right {ι : Type*} (i : Fin (k + 3)) (j : Fin (k + 3))
    (i' j' : Fin (k + 1)) (h : (j : ℕ) + 2 ≤ i) (hi : (i' : ℕ) + 2 = i) (hj : (j' : ℕ) = j)
    (X : Matrix (Fin (k + 2) → Fin n) ι ℂ) :
    (D.cupAt i)ᴴ * (D.cupAt j * X) = D.cupAt j' * ((D.cupAt i')ᴴ * X) := by
  ext J K
  have := i.isLt
  simp only [capAt_mul_apply, cupAt_mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e₁ : ins i J a b ⟨(j : ℕ), by omega⟩ = J ⟨j', by omega⟩ := by
    simp [ins, show (j : ℕ) < i by omega, hj]
  have e₂ : ins i J a b ⟨(j : ℕ) + 1, by omega⟩ = J ⟨j' + 1, by omega⟩ := by
    simp [ins, show (j : ℕ) + 1 < i by omega, hj]
  have e₃ : (fun p => ins i J a b (skip j p)) = ins i' (fun p => J (skip j' p)) a b := by
    funext p
    simp only [ins, skip, hj]
    grind
  rw [e₁, e₂, e₃]
  ring

/-- A contraction commutes past an insertion two or more steps to its right. -/
theorem capAt_cupAt_far_left {ι : Type*} (i : Fin (k + 3)) (j : Fin (k + 3))
    (i' j' : Fin (k + 1)) (h : (i : ℕ) + 2 ≤ j) (hi : (i' : ℕ) = i) (hj : (j' : ℕ) + 2 = j)
    (X : Matrix (Fin (k + 2) → Fin n) ι ℂ) :
    (D.cupAt i)ᴴ * (D.cupAt j * X) = D.cupAt j' * ((D.cupAt i')ᴴ * X) := by
  ext J K
  have := j.isLt
  simp only [capAt_mul_apply, cupAt_mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e₁ : ins i J a b ⟨(j : ℕ), by omega⟩ = J ⟨j', by omega⟩ := by
    simp only [ins]
    grind
  have e₂ : ins i J a b ⟨(j : ℕ) + 1, by omega⟩ = J ⟨j' + 1, by omega⟩ := by
    simp only [ins]
    grind
  have e₃ : (fun p => ins i J a b (skip j p)) = ins i' (fun p => J (skip j' p)) a b := by
    funext p
    simp only [ins, skip, hi]
    grind
  rw [e₁, e₂, e₃]
  ring

/-- An insertion tensored with an identity on the right. -/
theorem cupAt_tens_one (i : Fin (k + 1)) :
    tens (D.cupAt i) (1 : TMat n m m) =
      castM rfl (Nat.add_right_comm k m 2) (D.cupAt (⟨i, by omega⟩ : Fin (k + m + 1))) := by
  ext I J
  have := i.isLt
  simp only [tens_apply, castM_apply, cupAt, Matrix.of_apply, Matrix.one_apply, Fin.cast_eq_self]
  have key : ((fun p => I (Fin.cast (Nat.add_right_comm k m 2) (skip i p))) = J) ↔
      ((fun p => I (Fin.castAdd m (skip i p))) = fun p => J (Fin.castAdd m p)) ∧
        (fun p => I (Fin.natAdd (k + 2) p)) = fun p => J (Fin.natAdd k p) := by
    constructor
    · intro h
      subst h
      refine ⟨?_, ?_⟩ <;> funext p <;> congr 1 <;> ext <;> simp [skip]
      all_goals grind
    · rintro ⟨h₁, h₂⟩
      funext p
      refine Fin.addCases (fun q => ?_) (fun q => ?_) p
      · rw [← congrFun h₁ q]; congr 1
      · rw [← congrFun h₂ q]; congr 1; ext; simp [skip]; grind
  simp only [key]
  by_cases h₁ : (fun p => I (Fin.castAdd m (skip i p))) = fun p => J (Fin.castAdd m p) <;>
    by_cases h₂ : (fun p => I (Fin.natAdd (k + 2) p)) = fun p => J (Fin.natAdd k p) <;>
    simp [h₁, h₂]

/-- An insertion tensored with an identity on the left. -/
theorem one_tens_cupAt (i : Fin (k + 1)) :
    tens (1 : TMat n m m) (D.cupAt i) =
      castM rfl (Nat.add_assoc m k 2) (D.cupAt (⟨m + i, by omega⟩ : Fin (m + k + 1))) := by
  ext I J
  simp only [tens_apply, castM_apply, cupAt, Matrix.of_apply, Matrix.one_apply, Fin.cast_eq_self]
  have key : ((fun p => I (Fin.cast (Nat.add_assoc m k 2) (skip (m + i : ℕ) p))) = J) ↔
      ((fun p => I (Fin.castAdd (k + 2) p)) = fun p => J (Fin.castAdd k p)) ∧
        (fun p => I (Fin.natAdd m (skip i p))) = fun p => J (Fin.natAdd m p) := by
    constructor
    · intro h
      subst h
      constructor <;> funext p <;> congr 1 <;> ext <;> simp [skip] <;> grind
    · rintro ⟨h₁, h₂⟩
      funext p
      refine Fin.addCases (fun q => ?_) (fun q => ?_) p
      · rw [← congrFun h₁ q]; congr 1; ext; simp [skip]; omega
      · rw [← congrFun h₂ q]; congr 1; ext; simp [skip]; grind
  erw [if_congr key rfl rfl]
  by_cases h₁ : (fun p => I (Fin.castAdd (k + 2) p)) = fun p => J (Fin.castAdd k p) <;>
    by_cases h₂ : (fun p => I (Fin.natAdd m (skip i p))) = fun p => J (Fin.natAdd m p) <;>
    simp [h₁, h₂]
  all_goals rfl

/-- The cup vector is the only insertion into no factor. -/
theorem cupAt_zero : D.cupAt (0 : Fin 1) = D.cupVec := by
  ext I J
  simp [cupAt, cupVec, Subsingleton.elim J (fun p => I (skip 0 p))]

end CupData

end FreeOrth
