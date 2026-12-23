/-
Chains of blocks of a chain over a ring and a vector.
-/
import Canon.Lemmas.Torsion.ConjugateBlocks

/-!
# Chains tensored with a vector

A column over a ring that acts on `F ^ k` and a vector give a column of vectors; multiplication by
a matrix over the ring becomes multiplication by the matrix of blocks.

* `Torsion.blockVec`: the column.
* `Torsion.comp_map_mulVec_blockVec`: its images.
-/

open Matrix

namespace Torsion

universe u

variable {Λ : Type*} [Ring Λ] {F : Type u} [CommRing F] {k : ℕ}
  (Φ : Λ →+* Matrix (Fin k) (Fin k) F) {ι κ : Type*}

/-- A column over the ring tensored with a vector. -/
def blockVec (x : ι → Λ) (P : Fin k → F) : ι × Fin k → F :=
  fun q => (Φ (x q.1) *ᵥ P) q.2

theorem blockVec_add (x y : ι → Λ) (P : Fin k → F) :
    blockVec Φ (x + y) P = blockVec Φ x P + blockVec Φ y P := by
  funext q
  simp [blockVec, add_mulVec]

theorem blockVec_zero (P : Fin k → F) : blockVec Φ (0 : ι → Λ) P = 0 := by
  funext q
  simp [blockVec]

theorem blockVec_sub (x y : ι → Λ) (P : Fin k → F) :
    blockVec Φ (x - y) P = blockVec Φ x P - blockVec Φ y P := by
  funext q
  simp [blockVec, sub_mulVec]

theorem blockVec_neg (x : ι → Λ) (P : Fin k → F) :
    blockVec Φ (-x) P = -blockVec Φ x P := by
  funext q
  simp [blockVec, neg_mulVec]

theorem blockVec_sum {α : Type*} (s : Finset α) (x : α → ι → Λ) (P : Fin k → F) :
    blockVec Φ (∑ a ∈ s, x a) P = ∑ a ∈ s, blockVec Φ (x a) P := by
  funext q
  simp [blockVec, Finset.sum_apply, sum_mulVec]

theorem blockVec_smul (x : ι → Λ) (c : F) (P : Fin k → F) :
    blockVec Φ x (c • P) = c • blockVec Φ x P := by
  funext q
  simp [blockVec, mulVec_smul]

/-- Multiplying the column on the right moves the image of the factor onto the vector. -/
theorem blockVec_mul (x : ι → Λ) (a : Λ) (P : Fin k → F) :
    blockVec Φ (fun i => x i * a) P = blockVec Φ x (Φ a *ᵥ P) := by
  funext q
  simp [blockVec, map_mul, mulVec_mulVec]

/-- The column of one entry. -/
theorem blockVec_single [DecidableEq ι] (i : ι) (a : Λ) (P : Fin k → F) (q : ι × Fin k) :
    blockVec Φ (Pi.single i a) P q = if q.1 = i then (Φ a *ᵥ P) q.2 else 0 := by
  by_cases h : q.1 = i
  · simp [blockVec, h]
  · simp [blockVec, h]

/-- **The blocks of a matrix carry the column to that of the product.** -/
theorem comp_map_mulVec_blockVec [Fintype κ] (A : Matrix ι κ Λ) (x : κ → Λ) (P : Fin k → F) :
    Matrix.comp _ _ _ _ F (A.map Φ) *ᵥ blockVec Φ x P = blockVec Φ (A *ᵥ x) P := by
  funext q
  have h : Φ ((A *ᵥ x) q.1) *ᵥ P = ∑ j, Φ (A q.1 j) *ᵥ (Φ (x j) *ᵥ P) := by
    simp only [mulVec_mulVec, ← map_mul, ← sum_mulVec, ← map_sum]
    rfl
  rw [show blockVec Φ (A *ᵥ x) P q = (Φ ((A *ᵥ x) q.1) *ᵥ P) q.2 from rfl, h]
  simp [blockVec, mulVec, dotProduct, Finset.sum_apply, Fintype.sum_prod_type, comp_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- A column of vectors is a sum of columns of one entry. -/
theorem eq_sum_blockVec [Fintype ι] [DecidableEq ι] (X : ι × Fin k → F) :
    X = ∑ i, blockVec Φ (Pi.single i 1) fun a => X (i, a) := by
  funext q
  simp [Finset.sum_apply, blockVec_single]

end Torsion
