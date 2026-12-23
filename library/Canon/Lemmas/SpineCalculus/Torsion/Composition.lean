/-
The torsion of the cone of a composition of chain maps.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Cone

/-!
# Cones of compositions

For chain maps `f : A → B` and `g : B → D` of complexes of matrices, the torsion of the cone of
`g f` is the product of those of the cones of `g` and `f`, up to a sign that only depends on the
index types (`exists_matTorsion_coneMat_mul`).  The proof compares `[[f, 1], [0, g]]` with
`[[0, 1], [-g f, 0]]` as chain maps `A ⊕ B → B ⊕ D`.
-/

open Matrix

namespace SpineCalculus.Torsion

variable {F : Type} [Field F] {α β δ : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
  [∀ n, Fintype (δ n)]

omit [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (δ n)] in
/-- Index types of bounded complexes have bounded sums. -/
theorem isEmpty_sum {m : ℕ} (hα : ∀ i, m < i → IsEmpty (α i))
    (hβ : ∀ i, m < i → IsEmpty (β i)) (i : ℕ) (hi : m < i) : IsEmpty (α i ⊕ β i) :=
  ⟨fun p => p.elim (hα i hi).elim (hβ i hi).elim⟩

omit [∀ n, Fintype (δ n)] in
/-- The direct sum of two complexes of matrices is a complex. -/
theorem fromBlocks_diag_mul_eq_zero {A : ∀ n, Matrix (α n) (α (n + 1)) F}
    {B : ∀ n, Matrix (β n) (β (n + 1)) F} (hA : ∀ n, A n * A (n + 1) = 0)
    (hB : ∀ n, B n * B (n + 1) = 0) (n : ℕ) :
    fromBlocks (A n) 0 0 (B n) * fromBlocks (A (n + 1)) 0 0 (B (n + 1)) = 0 := by
  rw [fromBlocks_multiply, hA, hB]
  simp

variable [∀ n, DecidableEq (α n)] [∀ n, DecidableEq (β n)] [∀ n, DecidableEq (δ n)]

/-- **Compositions.**  If the cone of `f` is acyclic, the torsion of the cone of `g f` is the
product of the torsions of the cones of `g` and `f`, up to a sign that only depends on the index
types. -/
theorem exists_matTorsion_coneMat_mul {m : ℕ} (hα : ∀ i, m < i → IsEmpty (α i))
    (hβ : ∀ i, m < i → IsEmpty (β i)) (hδ : ∀ i, m < i → IsEmpty (δ i)) :
    ∃ s : ℤˣ, ∀ (A : ∀ n, Matrix (α n) (α (n + 1)) F) (B : ∀ n, Matrix (β n) (β (n + 1)) F)
      (D : ∀ n, Matrix (δ n) (δ (n + 1)) F) (f : ∀ n, Matrix (β n) (α n) F)
      (g : ∀ n, Matrix (δ n) (β n) F),
      (∀ n, A n * A (n + 1) = 0) → (∀ n, B n * B (n + 1) = 0) → (∀ n, D n * D (n + 1) = 0) →
      (∀ n, B n * f (n + 1) = f n * A n) → (∀ n, D n * g (n + 1) = g n * B n) →
      matTorsion (coneMat B A f) ≠ 0 →
      matTorsion (coneMat D A fun n => g n * f n) =
        ((s : ℤ) : F) * (matTorsion (coneMat D B g) * matTorsion (coneMat B A f)) := by
  obtain ⟨s₁, hs₁⟩ := exists_matTorsion_coneMat_fromBlocks (F := F) hβ hα hδ hβ
  obtain ⟨s₂, hs₂⟩ := exists_matTorsion_coneMat_submatrix (F := F)
    (fun n => Equiv.refl (β n ⊕ δ n)) (fun n => Equiv.sumComm (β n) (α n))
    (isEmpty_sum hβ hδ) (isEmpty_sum hα hβ)
  obtain ⟨s₃, hs₃⟩ := exists_matTorsion_coneMat_fromBlocks (F := F) hβ hβ hδ hα
  obtain ⟨s₄, hs₄⟩ := exists_matTorsion_coneMat_one (F := F) hβ
  obtain ⟨s₅, hs₅⟩ := exists_matTorsion_coneMat_neg (F := F) hδ hα
  refine ⟨s₁ * s₂ * (s₃ * s₄ * s₅), fun A B D f g hA hB hD hf hg hne => ?_⟩
  have hAB := fromBlocks_diag_mul_eq_zero hA hB
  have hBD := fromBlocks_diag_mul_eq_zero hB hD
  have hBA := fromBlocks_diag_mul_eq_zero hB hA
  have h1 := hs₁ B A f D B g (fun _ => 0) (fun _ => 0) (fun n => 1)
    (coneMat_mul_eq_zero _ _ _ hBD hAB fun n => by
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp [hf n, hg n]) hne
  have hconj := matTorsion_coneMat_conj
    (M := fun n => fromBlocks (B n) 0 0 (D n)) (M₂ := fun n => fromBlocks (B n) 0 0 (D n))
    (M' := fun n => fromBlocks (A n) 0 0 (B n)) (M'₂ := fun n => fromBlocks (A n) 0 0 (B n))
    (f := fun n => fromBlocks 0 1 (-(g n * f n)) 0)
    (f₂ := fun n => fromBlocks (f n) 1 0 (g n))
    (D := fun n => fromBlocks 1 0 (-g n) 1) (D' := fun n => fromBlocks 1 0 (f n) 1)
    (fun n => by rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]; exact isUnit_one)
    (fun n => by rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]; exact isUnit_one)
    (fun n => by
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp [hg n])
    (fun n => by
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp [hf n])
    (fun n => by
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp)
    (isEmpty_sum hβ hδ) (isEmpty_sum hα hβ)
  simp only [det_fromBlocks_zero₁₂, det_one, one_mul, _root_.one_zpow, Finset.prod_const_one]
    at hconj
  have hswap := hs₂ (fun n => fromBlocks (B n) 0 0 (D n)) (fun n => fromBlocks (A n) 0 0 (B n))
    (fun n => fromBlocks 0 1 (-(g n * f n)) 0)
  have hsub : coneMat (fun n => (fromBlocks (B n) 0 0 (D n)).submatrix (Equiv.refl (β n ⊕ δ n))
        (Equiv.refl (β (n + 1) ⊕ δ (n + 1))))
      (fun n => (fromBlocks (A n) 0 0 (B n)).submatrix (Equiv.sumComm (β n) (α n))
        (Equiv.sumComm (β (n + 1)) (α (n + 1))))
      (fun n => (fromBlocks (0 : Matrix (β n) (α n) F) 1 (-(g n * f n)) 0).submatrix
        (Equiv.refl (β n ⊕ δ n)) (Equiv.sumComm (β n) (α n))) =
      coneMat (fun n => fromBlocks (B n) 0 0 (D n)) (fun n => fromBlocks (B n) 0 0 (A n))
        (fun n => fromBlocks 1 0 0 (-(g n * f n))) := by
    congr 1 <;> funext n <;> ext (i | i) (j | j) <;> rfl
  rw [hsub] at hswap
  have hid : matTorsion (coneMat B B fun n => 1) = ((s₄ : ℤ) : F) := hs₄ B hB
  have h3 := hs₃ B B (fun n => 1) D A (fun n => -(g n * f n)) (fun _ => 0) (fun _ => 0)
    (fun _ => 0)
    (coneMat_mul_eq_zero _ _ _ hBD hBA fun n => by
      rw [fromBlocks_multiply, fromBlocks_multiply]
      have h : D n * (g (n + 1) * f (n + 1)) = g n * f n * A n := by
        rw [← Matrix.mul_assoc, hg n, Matrix.mul_assoc, hf n, Matrix.mul_assoc]
      simp [h])
    (by rw [hid]; exact intUnit_cast_ne_zero s₄)
  rw [hid, hs₅, hswap, ← hconj, h1] at h3
  rw [eq_intUnit_cast_mul (eq_intUnit_cast_mul (eq_intUnit_cast_mul h3).symm).symm]
  simp only [intUnit_cast_mul]
  ring

end SpineCalculus.Torsion
