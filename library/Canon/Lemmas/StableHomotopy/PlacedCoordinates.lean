import Canon.Lemmas.StableHomotopy.ThomLine
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Matrices, frames and vectors placed on some of the coordinates

An injective map `σ` of coordinates places a square matrix on the coordinates in its image, the
identity on the others, and likewise a frame of `ℝ^{q+n}` and a vector of `ℝ^{q+n}` in `ℝ^{q+N}`.
The stabilisations, the appending of coordinate vectors and the renaming of coordinates are of
this kind. An orthogonal matrix that carries the coordinates of `σ` to those of `τ` carries what
is placed by `σ` to what is placed by `τ`.

## Main definitions

* `StiefelThom.embedMatrix σ`, `StiefelThom.placeMatrix σ`, `StiefelThom.placeFrame σ`,
  `StiefelThom.placeVec σ`.
-/

open Matrix

noncomputable section

namespace StiefelThom

variable {n N M q : ℕ}

/-- The matrix whose columns are the coordinate vectors of the indices `σ i`. -/
def embedMatrix (σ : Fin n → Fin N) : Matrix (Fin N) (Fin n) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ).submatrix id σ

/-- The matrix `A` on the coordinates in the image of `σ`, the identity on the others. -/
def placeMatrix (σ : Fin n → Fin N) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  embedMatrix σ * A * (embedMatrix σ)ᵀ + (1 - embedMatrix σ * (embedMatrix σ)ᵀ)

/-- The frame placed by `σ`, with the coordinate vectors outside the image of `σ`. -/
def placeFrame (σ : Fin n → Fin N) (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    Matrix (Fin q ⊕ Fin N) (Fin N) ℝ :=
  fromRows (A.toRows₁ * (embedMatrix σ)ᵀ) (placeMatrix σ A.toRows₂)

/-- The vector placed by `σ`, with zeros outside the image of `σ`. -/
def placeVec (σ : Fin n → Fin N) (v : Fin q ⊕ Fin n → ℝ) : Fin q ⊕ Fin N → ℝ :=
  Sum.elim (fun i => v (Sum.inl i)) (embedMatrix σ *ᵥ fun i => v (Sum.inr i))

theorem embedMatrix_apply (σ : Fin n → Fin N) (a : Fin N) (i : Fin n) :
    embedMatrix σ a i = if a = σ i then 1 else 0 :=
  one_apply

theorem transpose_embedMatrix_mul {σ : Fin n → Fin N} (hσ : Function.Injective σ) :
    (embedMatrix σ)ᵀ * embedMatrix σ = 1 := by
  ext i j
  simp [Matrix.mul_apply, embedMatrix_apply, one_apply, hσ.eq_iff, eq_comm]

theorem embedMatrix_mul (τ : Fin N → Fin M) (σ : Fin n → Fin N) :
    embedMatrix τ * embedMatrix σ = embedMatrix (τ ∘ σ) := by
  ext a i
  simp [Matrix.mul_apply, embedMatrix_apply]

/-- A matrix carries the coordinates of `σ` to those of `τ` when it does so on each vector. -/
theorem mul_embedMatrix_eq {R : Matrix (Fin N) (Fin N) ℝ} {σ τ : Fin n → Fin N}
    (h : ∀ i, R *ᵥ Pi.single (σ i) 1 = Pi.single (τ i) 1) :
    R * embedMatrix σ = embedMatrix τ := by
  ext a i
  have := congrFun (h i) a
  rw [mulVec_single_one, col_apply, Pi.single_apply] at this
  simp [Matrix.mul_apply, embedMatrix_apply, this]

/-- Placing twice is placing by the composite. -/
theorem placeMatrix_placeMatrix {τ : Fin N → Fin M} (σ : Fin n → Fin N)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    placeMatrix τ (placeMatrix σ A) = placeMatrix (τ ∘ σ) A := by
  simp only [placeMatrix, ← embedMatrix_mul, transpose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- An orthogonal matrix that carries the coordinates of `σ` to those of `τ` conjugates what is
placed by `σ` to what is placed by `τ`. -/
theorem mul_placeMatrix_mul {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1)
    {σ τ : Fin n → Fin N} (h : R * embedMatrix σ = embedMatrix τ)
    (A : Matrix (Fin n) (Fin n) ℝ) : R * placeMatrix σ A * Rᵀ = placeMatrix τ A := by
  simp only [placeMatrix, ← h, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hR]

theorem transpose_placeMatrix (σ : Fin n → Fin N) (A : Matrix (Fin n) (Fin n) ℝ) :
    (placeMatrix σ A)ᵀ = placeMatrix σ Aᵀ := by
  simp [placeMatrix, transpose_mul, transpose_sub, Matrix.mul_assoc]

theorem placeMatrix_one (σ : Fin n → Fin N) : placeMatrix σ 1 = 1 := by
  simp [placeMatrix]

theorem placeMatrix_mul {σ : Fin n → Fin N} (hσ : Function.Injective σ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    placeMatrix σ (A * B) = placeMatrix σ A * placeMatrix σ B := by
  have h := transpose_embedMatrix_mul hσ
  have h' : ∀ C : Matrix (Fin n) (Fin N) ℝ, (embedMatrix σ)ᵀ * (embedMatrix σ * C) = C :=
    fun C => by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  simp only [placeMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, h']
  abel

section Entries

variable {σ : Fin n → Fin N} (hσ : Function.Injective σ) (A : Matrix (Fin n) (Fin n) ℝ)
include hσ

theorem placeMatrix_apply_apply (i j : Fin n) : placeMatrix σ A (σ i) (σ j) = A i j := by
  simp [placeMatrix, Matrix.mul_apply, embedMatrix_apply, one_apply, hσ.eq_iff]

omit hσ in
theorem placeMatrix_apply_of_notMem {a b : Fin N} (h : a ∉ Set.range σ ∨ b ∉ Set.range σ) :
    placeMatrix σ A a b = if a = b then 1 else 0 := by
  rcases h with h | h
  · have h' : ∀ i, a ≠ σ i := fun i e => h ⟨i, e.symm⟩
    simp [placeMatrix, Matrix.mul_apply, embedMatrix_apply, one_apply, h']
  · have h' : ∀ i, b ≠ σ i := fun i e => h ⟨i, e.symm⟩
    simp [placeMatrix, Matrix.mul_apply, embedMatrix_apply, one_apply, h']

/-- A matrix is placed by `σ` when it has the entries of `A` on the image and those of the
identity elsewhere. -/
theorem eq_placeMatrix {B : Matrix (Fin N) (Fin N) ℝ} (h₁ : ∀ i j, B (σ i) (σ j) = A i j)
    (h₂ : ∀ a b, (a ∉ Set.range σ ∨ b ∉ Set.range σ) → B a b = if a = b then 1 else 0) :
    B = placeMatrix σ A := by
  ext a b
  by_cases h : a ∈ Set.range σ ∧ b ∈ Set.range σ
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h
    rw [h₁, placeMatrix_apply_apply hσ]
  · rw [h₂ a b (not_and_or.1 h), placeMatrix_apply_of_notMem A (not_and_or.1 h)]

theorem embedMatrix_mulVec_apply (v : Fin n → ℝ) (i : Fin n) :
    (embedMatrix σ *ᵥ v) (σ i) = v i := by
  simp [mulVec, dotProduct, embedMatrix_apply, hσ.eq_iff]

omit hσ in
theorem embedMatrix_mulVec_apply_of_notMem (v : Fin n → ℝ) {a : Fin N} (h : a ∉ Set.range σ) :
    (embedMatrix σ *ᵥ v) a = 0 := by
  have h' : ∀ i, a ≠ σ i := fun i e => h ⟨i, e.symm⟩
  simp [mulVec, dotProduct, embedMatrix_apply, h']

end Entries

theorem succDiag_eq_placeMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    succDiag A = placeMatrix Fin.succ A := by
  refine eq_placeMatrix (Fin.succ_injective n) A (fun i j => succDiag_succ_succ A i j) ?_
  intro a b h
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp_all [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

theorem extendMatrix_eq_placeMatrix (h : n ≤ N) (A : Matrix (Fin n) (Fin n) ℝ) :
    extendMatrix h A = placeMatrix (Fin.castLE h) A := by
  refine eq_placeMatrix (Fin.castLE_injective h) A (fun i j => by simp [extendMatrix]) ?_
  intro a b hab
  have hr : ∀ c : Fin N, c ∈ Set.range (Fin.castLE h) ↔ (c : ℕ) < n := fun c => by
    rw [Fin.range_castLE]
    rfl
  rw [hr, hr] at hab
  simp only [extendMatrix, of_apply]
  split_ifs <;> simp_all [Fin.ext_iff]

theorem consFrame_eq_placeFrame (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    consFrame A = placeFrame Fin.succ A := by
  ext i j
  rcases i with i | i
  · induction j using Fin.cases <;>
      simp [placeFrame, Matrix.mul_apply, embedMatrix_apply, toRows₁,
        Ne.symm (Fin.succ_ne_zero _)]
  · refine Eq.trans ?_ (congrFun (congrFun (succDiag_eq_placeMatrix A.toRows₂) i) j)
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp [toRows₂]

theorem cons_eq_placeVec (v : Fin q ⊕ Fin n → ℝ) : cons v 0 = placeVec Fin.succ v := by
  funext i
  rcases i with i | i
  · rfl
  · induction i using Fin.cases with
    | zero =>
      exact (embedMatrix_mulVec_apply_of_notMem _ (fun ⟨j, hj⟩ => Fin.succ_ne_zero j hj)).symm
    | succ i =>
      exact (embedMatrix_mulVec_apply (Fin.succ_injective n) (fun i => v (Sum.inr i)) i).symm

theorem extendFrame_eq_placeFrame (h : n ≤ N) (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    extendFrame h A = placeFrame (Fin.castLE h) A := by
  ext i j
  rcases i with i | i
  · by_cases hj : (j : ℕ) < n
    · obtain ⟨a, rfl⟩ : ∃ a, Fin.castLE h a = j := ⟨⟨j, hj⟩, rfl⟩
      simp [extendFrame, placeFrame, Matrix.mul_apply, embedMatrix_apply, toRows₁]
    · have hne : ∀ a : Fin n, j ≠ Fin.castLE h a := fun a e => hj (by rw [e]; exact a.2)
      simp [extendFrame, placeFrame, Matrix.mul_apply, embedMatrix_apply, hj, hne]
  · refine Eq.trans ?_ (congrFun (congrFun (extendMatrix_eq_placeMatrix h A.toRows₂) i) j)
    simp only [extendFrame, extendMatrix, extendZero, of_apply, toRows₂]
    split_ifs <;> simp_all [Fin.ext_iff]
    all_goals first | rfl | omega

theorem extendZero_eq_placeVec (h : n ≤ N) (v : Fin q ⊕ Fin n → ℝ) :
    extendZero h v = placeVec (Fin.castLE h) v := by
  funext i
  rcases i with i | i
  · simp [placeVec, extendZero]
  · by_cases hi : (i : ℕ) < n
    · obtain ⟨a, rfl⟩ : ∃ a, Fin.castLE h a = i := ⟨⟨i, hi⟩, rfl⟩
      exact (extendZero_inr_castLE h v a).trans
        (embedMatrix_mulVec_apply (Fin.castLE_injective h) (fun i => v (Sum.inr i)) a).symm
    · exact (show extendZero h v (Sum.inr i) = 0 by simp [extendZero, hi]).trans
        (embedMatrix_mulVec_apply_of_notMem _ (fun ⟨a, ha⟩ => hi (by rw [← ha]; exact a.2))).symm

/-- Placing frames twice is placing by the composite. -/
theorem placeFrame_placeFrame (τ : Fin N → Fin M) (σ : Fin n → Fin N)
    (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    placeFrame τ (placeFrame σ A) = placeFrame (τ ∘ σ) A := by
  simp only [placeFrame, toRows₁_fromRows, toRows₂_fromRows, placeMatrix_placeMatrix,
    ← embedMatrix_mul, transpose_mul, Matrix.mul_assoc]

theorem placeVec_placeVec (τ : Fin N → Fin M) (σ : Fin n → Fin N) (v : Fin q ⊕ Fin n → ℝ) :
    placeVec τ (placeVec σ v) = placeVec (τ ∘ σ) v := by
  simp only [placeVec, Sum.elim_inl, Sum.elim_inr, ← embedMatrix_mul, ← mulVec_mulVec]

/-- The matrix `diag(1, R)` carries a frame placed by `σ` to one placed by `τ`, the vectors
renamed by `R`. -/
theorem fromBlocks_mul_placeFrame {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1)
    {σ τ : Fin n → Fin N} (h : R * embedMatrix σ = embedMatrix τ)
    (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 R * placeFrame σ A * Rᵀ = placeFrame τ A := by
  rw [placeFrame, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul,
    add_zero, zero_add, fromRows_mul, mul_placeMatrix_mul hR h, Matrix.mul_assoc, ← transpose_mul,
    h, placeFrame]

theorem fromBlocks_mulVec_placeVec {R : Matrix (Fin N) (Fin N) ℝ}
    {σ τ : Fin n → Fin N} (h : R * embedMatrix σ = embedMatrix τ) (v : Fin q ⊕ Fin n → ℝ) :
    fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 R *ᵥ placeVec σ v = placeVec τ v := by
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add, placeVec,
    placeVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_mulVec, h]

/-- Renaming the coordinates of a frame by `e` places it by `e`. -/
theorem submatrix_rename_eq_placeFrame (e : Fin n ≃ Fin N)
    (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    A.submatrix ((Equiv.refl (Fin q)).sumCongr e.symm) e.symm = placeFrame e A := by
  ext i j
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases i with i | i
  · simp [placeFrame, Matrix.mul_apply, embedMatrix_apply, toRows₁, e.injective.eq_iff]
  · obtain ⟨i, rfl⟩ := e.surjective i
    exact (by simp : A.submatrix _ _ (Sum.inr (e i)) (e j) = A (Sum.inr i) j).trans
      (placeMatrix_apply_apply e.injective A.toRows₂ i j).symm

theorem comp_rename_eq_placeVec (e : Fin n ≃ Fin N) (v : Fin q ⊕ Fin n → ℝ) :
    v ∘ (Equiv.refl (Fin q)).sumCongr e.symm = placeVec e v := by
  funext i
  rcases i with i | i
  · rfl
  · obtain ⟨i, rfl⟩ := e.surjective i
    exact (by simp : (v ∘ _) (Sum.inr (e i)) = v (Sum.inr i)).trans
      (embedMatrix_mulVec_apply e.injective (fun i => v (Sum.inr i)) i).symm

end StiefelThom
