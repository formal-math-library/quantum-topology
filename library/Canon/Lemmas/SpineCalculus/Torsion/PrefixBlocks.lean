/-
Acyclicity of the diagonal blocks from that of the initial parts.
-/
import Canon.Lemmas.SpineCalculus.Torsion.BlockTriangular

/-!
# Diagonal blocks of filtered chain maps

If a chain map is block triangular for labels and its restrictions to all initial parts have
acyclic cones, the cones of all diagonal blocks are acyclic.

## Main results

* `SpineCalculus.Torsion.matTorsion_diagBlock_ne_zero`
-/

open Matrix

namespace SpineCalculus.Torsion

variable {F : Type} [Field F] {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Fintype (ι' n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (ι' n)]

/-- The part of a matrix with rows and columns satisfying given conditions. -/
def restrictMat {α β : ℕ → Type} (p : ∀ n, α n → Prop) (q : ∀ n, β n → Prop) {d : ℕ → ℕ}
    (M : ∀ n, Matrix (α n) (β (d n)) F) (n : ℕ) :
    Matrix {x // p n x} {y // q (d n) y} F :=
  (M n).submatrix Subtype.val Subtype.val

/-- The restriction of a product to a part that is closed under the second factor. -/
theorem restrictMat_mul {α β δ : Type} [Fintype β] {p : α → Prop} {q : β → Prop}
    [DecidablePred q] {r : δ → Prop} (M : Matrix α β F) (N : Matrix β δ F)
    (h : ∀ y z, r z → ¬ q y → N y z = 0) :
    (M.submatrix (Subtype.val : {x // p x} → α) (Subtype.val : {y // q y} → β)) *
        N.submatrix Subtype.val (Subtype.val : {z // r z} → δ) =
      (M * N).submatrix Subtype.val Subtype.val := by
  ext x z
  simp only [mul_apply, submatrix_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter q) (by simp) fun y => M x.1 y * N y z.1]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => by
    rw [h y z.1 z.2 (by simpa using hy), mul_zero]

/-- **Diagonal blocks.**  If the cones of the restrictions to the indices with label below `j`
and below `j + 1` are acyclic, so is that of the diagonal block of label `j`. -/
theorem matTorsion_diagBlock_ne_zero {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i))
    (hι' : ∀ i, m < i → IsEmpty (ι' i)) (b : ∀ n, ι n → ℕ) (b' : ∀ n, ι' n → ℕ) (j : ℕ)
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F)
    (f : ∀ n, Matrix (ι n) (ι' n) F) (hM : ∀ n, M n * M (n + 1) = 0)
    (hM' : ∀ n, M' n * M' (n + 1) = 0) (hf : ∀ n, M n * f (n + 1) = f n * M' n)
    (tM : ∀ n x y, b (n + 1) y < b n x → M n x y = 0)
    (tM' : ∀ n x y, b' (n + 1) y < b' n x → M' n x y = 0)
    (tf : ∀ n x y, b' n y < b n x → f n x y = 0)
    (h₀ : matTorsion (coneMat
      (restrictMat (fun n x => b n x < j) (fun n x => b n x < j) (d := fun n => n + 1) M)
      (restrictMat (fun n x => b' n x < j) (fun n x => b' n x < j) (d := fun n => n + 1) M')
      (restrictMat (fun n x => b n x < j) (fun n x => b' n x < j) (d := id) f)) ≠ 0)
    (h₁ : matTorsion (coneMat
      (restrictMat (fun n x => b n x < j + 1) (fun n x => b n x < j + 1) (d := fun n => n + 1) M)
      (restrictMat (fun n x => b' n x < j + 1) (fun n x => b' n x < j + 1) (d := fun n => n + 1) M')
      (restrictMat (fun n x => b n x < j + 1) (fun n x => b' n x < j + 1) (d := id) f)) ≠ 0) :
    matTorsion (coneMat (diagBlock b b j (p := fun n => n + 1) M)
      (diagBlock b' b' j (p := fun n => n + 1) M') (diagBlock b b' j (p := id) f)) ≠ 0 := by
  let split : ∀ {α : Type} (c : α → ℕ),
      {x // c x < j} ⊕ {x // c x = j} ≃ {x // c x < j + 1} := fun c =>
    { toFun := Sum.elim (fun x => ⟨x.1, x.2.trans (Nat.lt_succ_self j)⟩)
        fun x => ⟨x.1, x.2.trans_lt (Nat.lt_succ_self j)⟩
      invFun := fun x => if h : c x.1 < j then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, by have := x.2; omega⟩
      left_inv := fun x => by
        rcases x with x | x
        · simp [x.2]
        · simp [x.2]
      right_inv := fun x => by dsimp only; split_ifs <;> rfl }
  have hsub : ∀ {α : ℕ → Type}, (∀ i, m < i → IsEmpty (α i)) → ∀ (p : ∀ n, α n → Prop),
      ∀ i, m < i → IsEmpty {x // p i x} := fun h p i hi => ⟨fun x => (h i hi).elim x.1⟩
  obtain ⟨s₁, hs₁⟩ := exists_matTorsion_coneMat_submatrix (F := F) (fun n => split (b n))
    (fun n => split (b' n)) (hsub hι fun n x => b n x < j + 1)
    (hsub hι' fun n x => b' n x < j + 1)
  obtain ⟨s₂, hs₂⟩ := exists_matTorsion_coneMat_fromBlocks (F := F) (m := m)
    (hsub hι fun n x => b n x < j) (hsub hι' fun n x => b' n x < j)
    (hsub hι fun n x => b n x = j) (hsub hι' fun n x => b' n x = j)
  let A : ∀ n, Matrix {x // b n x < j + 1} {y // b (n + 1) y < j + 1} F := fun n =>
    (M n).submatrix Subtype.val Subtype.val
  let A' : ∀ n, Matrix {x // b' n x < j + 1} {y // b' (n + 1) y < j + 1} F := fun n =>
    (M' n).submatrix Subtype.val Subtype.val
  let g : ∀ n, Matrix {x // b n x < j + 1} {y // b' n y < j + 1} F := fun n =>
    (f n).submatrix Subtype.val Subtype.val
  have hAA : ∀ n, A n * A (n + 1) = 0 := fun n => by
    simp only [A]
    rw [restrictMat_mul _ _ fun y z hz hy => tM (n + 1) y z (by omega), hM, submatrix_zero]
    rfl
  have hAA' : ∀ n, A' n * A' (n + 1) = 0 := fun n => by
    simp only [A']
    rw [restrictMat_mul _ _ fun y z hz hy => tM' (n + 1) y z (by omega), hM', submatrix_zero]
    rfl
  have hgA : ∀ n, A n * g (n + 1) = g n * A' n := fun n => by
    simp only [A, A', g]
    rw [restrictMat_mul _ _ fun y z hz hy => tf (n + 1) y z (by omega),
      restrictMat_mul _ _ fun y z hz hy => tM' n y z (by omega), hf]
  have h2 := hs₁ A A' g
  have e₁ : (fun n => (A n).submatrix (split (b n)) (split (b (n + 1)))) = fun n => fromBlocks
      (restrictMat (fun n x => b n x < j) (fun n x => b n x < j) (d := fun n => n + 1) M n)
      ((M n).submatrix Subtype.val Subtype.val) 0 (diagBlock b b j (p := fun n => n + 1) M n) := by
    funext n
    ext (x | x) (y | y) <;>
      first | rfl | exact tM n x.1 y.1 (by have := x.2; have := y.2; omega)
  have e₂ : (fun n => (A' n).submatrix (split (b' n)) (split (b' (n + 1)))) = fun n => fromBlocks
      (restrictMat (fun n x => b' n x < j) (fun n x => b' n x < j) (d := fun n => n + 1) M' n)
      ((M' n).submatrix Subtype.val Subtype.val) 0
      (diagBlock b' b' j (p := fun n => n + 1) M' n) := by
    funext n
    ext (x | x) (y | y) <;>
      first | rfl | exact tM' n x.1 y.1 (by have := x.2; have := y.2; omega)
  have e₃ : (fun n => (g n).submatrix (split (b n)) (split (b' n))) = fun n => fromBlocks
      (restrictMat (fun n x => b n x < j) (fun n x => b' n x < j) (d := id) f n)
      ((f n).submatrix Subtype.val Subtype.val) 0 (diagBlock b b' j (p := id) f n) := by
    funext n
    ext (x | x) (y | y) <;> first | rfl | exact tf n x.1 y.1 (by have := x.2; have := y.2; omega)
  have hc := coneMat_mul_eq_zero (fun n => (A n).submatrix (split (b n)) (split (b (n + 1))))
    (fun n => (A' n).submatrix (split (b' n)) (split (b' (n + 1))))
    (fun n => (g n).submatrix (split (b n)) (split (b' n)))
    (fun n => by rw [submatrix_mul_equiv, hAA, submatrix_zero, Pi.zero_apply, Pi.zero_apply])
    (fun n => by rw [submatrix_mul_equiv, hAA', submatrix_zero, Pi.zero_apply, Pi.zero_apply])
    (fun n => by rw [submatrix_mul_equiv, submatrix_mul_equiv, hgA])
  rw [e₁, e₂, e₃] at hc h2
  rw [hs₂ _ _ _ _ _ _ _ _ _ hc h₀] at h2
  intro hzero
  rw [hzero, mul_zero, mul_zero] at h2
  exact h₁ ((mul_eq_zero.1 h2.symm).resolve_left (intUnit_cast_ne_zero s₁))

end SpineCalculus.Torsion
