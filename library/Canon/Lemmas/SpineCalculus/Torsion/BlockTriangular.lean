/-
The torsion of the cone of a block triangular chain map with many blocks.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Cone

/-!
# Chain maps that are block triangular for labels

Let the indices of two complexes of matrices carry labels `b`, `b'` below `K`, and let the
differentials and a chain map vanish at the places where the label of the row is larger than that
of the column.  If the cones of the diagonal blocks are acyclic, the torsion of the cone is the
product of the torsions of these cones, up to a sign that only depends on the labels
(`exists_matTorsion_coneMat_blockTriangular`).
-/

open Matrix

namespace SpineCalculus.Torsion

variable {F : Type} [Field F]

/-- The matrices of the diagonal block of label `j`. -/
def diagBlock {α β : ℕ → Type} (a : ∀ n, α n → ℕ) (b : ∀ n, β n → ℕ) (j : ℕ) {p : ℕ → ℕ}
    (M : ∀ n, Matrix (α n) (β (p n)) F) (n : ℕ) :
    Matrix {x // a n x = j} {y // b (p n) y = j} F :=
  (M n).submatrix Subtype.val Subtype.val

/-- The indices of label `j < K` among those of label less than `K`. -/
def labelEquiv {α : Type} (b : α → ℕ) {j K : ℕ} (hj : j < K) :
    {x : {x // b x < K} // b x.1 = j} ≃ {x // b x = j} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, x.2.trans_lt hj⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The indices whose label is not less than `K` are those of label `K`, if the labels are at
most `K`. -/
def topLabelEquiv {α : Type} (b : α → ℕ) {K : ℕ} (h : ∀ x, b x < K + 1) :
    {x // ¬b x < K} ≃ {x // b x = K} :=
  Equiv.subtypeEquivRight fun x => ⟨fun hx => by have := h x; omega, fun hx => by omega⟩

/-- Restricted to index sets across which the right factor vanishes, a product is the product of
the restrictions. -/
theorem submatrix_val_mul {α β γ : Type} [Fintype β] {p : α → Prop} {q : β → Prop} {r : γ → Prop}
    [Fintype {y // q y}] (A : Matrix α β F) (B : Matrix β γ F)
    (hB : ∀ y z, ¬q y → r z → B y z = 0) :
    (A.submatrix (Subtype.val : {x // p x} → α) (Subtype.val : {y // q y} → β)) *
        B.submatrix Subtype.val (Subtype.val : {z // r z} → γ) =
      (A * B).submatrix Subtype.val Subtype.val := by
  classical
  ext x z
  simp only [mul_apply, submatrix_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter q) (by simp) (fun y => A x.1 y * B y z.1)]
  exact Finset.sum_filter_of_ne fun y _ hy => by_contra fun hq =>
    hy (by rw [hB y z.1 hq z.2, mul_zero])

/-- **Block triangular chain maps with many blocks.**  The torsion of the cone is the product of
the torsions of the cones of the diagonal blocks, up to a sign that only depends on the
labels. -/
theorem exists_matTorsion_coneMat_blockTriangular {m : ℕ} (K : ℕ) :
    ∀ {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι n)]
      [∀ n, DecidableEq (ι' n)] (b : ∀ n, ι n → ℕ) (b' : ∀ n, ι' n → ℕ),
      (∀ n x, b n x < K) → (∀ n x, b' n x < K) →
      (∀ i, m < i → IsEmpty (ι i)) → (∀ i, m < i → IsEmpty (ι' i)) →
      ∃ s : ℤˣ, ∀ (M : ∀ n, Matrix (ι n) (ι (n + 1)) F)
        (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F) (f : ∀ n, Matrix (ι n) (ι' n) F),
        (∀ n, M n * M (n + 1) = 0) → (∀ n, M' n * M' (n + 1) = 0) →
        (∀ n, M n * f (n + 1) = f n * M' n) →
        (∀ n x y, b (n + 1) y < b n x → M n x y = 0) →
        (∀ n x y, b' (n + 1) y < b' n x → M' n x y = 0) →
        (∀ n x y, b' n y < b n x → f n x y = 0) →
        (∀ j < K, matTorsion (coneMat (diagBlock b b j (p := fun n => n + 1) M)
          (diagBlock b' b' j (p := fun n => n + 1) M') (diagBlock b b' j (p := id) f)) ≠ 0) →
        matTorsion (coneMat M M' f) = ((s : ℤ) : F) * ∏ j ∈ Finset.range K,
          matTorsion (coneMat (diagBlock b b j (p := fun n => n + 1) M)
            (diagBlock b' b' j (p := fun n => n + 1) M') (diagBlock b b' j (p := id) f)) := by
  induction K with
  | zero =>
    intro ι ι' _ _ _ _ b b' hb hb' hι hι'
    have e : ∀ n, IsEmpty (ι n) := fun n => ⟨fun x => (hb n x).not_ge (Nat.zero_le _)⟩
    have e' : ∀ n, IsEmpty (ι' n) := fun n => ⟨fun x => (hb' n x).not_ge (Nat.zero_le _)⟩
    obtain ⟨s₁, hs₁⟩ := exists_matTorsion_coneMat_submatrix (F := F) (fun n => Equiv.refl (ι n))
      (fun n => Equiv.equivOfIsEmpty (ι' n) (ι n)) hι hι
    obtain ⟨s₂, hs₂⟩ := exists_matTorsion_coneMat_one (F := F) hι
    refine ⟨s₁ * s₂, fun M M' f hM _ _ _ _ _ _ => ?_⟩
    rw [Finset.prod_range_zero, mul_one, intUnit_cast_mul, ← hs₂ M hM, ← hs₁]
    congr 2 <;> funext n
    · ext x
      exact (e' n).elim x
    · ext x
      exact (e n).elim x
  | succ K ih =>
    intro ι ι' _ _ _ _ b b' hb hb' hι hι'
    let E : ∀ n, {x // b n x < K} ⊕ {x // ¬b n x < K} ≃ ι n := fun n => Equiv.sumCompl _
    let E' : ∀ n, {x // b' n x < K} ⊕ {x // ¬b' n x < K} ≃ ι' n := fun n => Equiv.sumCompl _
    have hsub : ∀ {α : ℕ → Type}, (∀ i, m < i → IsEmpty (α i)) → ∀ (p : ∀ n, α n → Prop),
        ∀ i, m < i → IsEmpty {x // p i x} := fun h p i hi =>
      ⟨fun x => (h i hi).elim x.1⟩
    obtain ⟨s₁, hs₁⟩ := exists_matTorsion_coneMat_submatrix (F := F) E E' hι hι'
    obtain ⟨s₂, hs₂⟩ := exists_matTorsion_coneMat_fromBlocks (F := F) (m := m)
      (hsub hι fun n x => b n x < K) (hsub hι' fun n x => b' n x < K)
      (hsub hι fun n x => ¬b n x < K) (hsub hι' fun n x => ¬b' n x < K)
    obtain ⟨s₃, hs₃⟩ := ih (ι := fun n => {x // b n x < K}) (ι' := fun n => {x // b' n x < K})
      (fun n x => b n x.1) (fun n x => b' n x.1) (fun n x => x.2) (fun n x => x.2)
      (hsub hι fun n x => b n x < K) (hsub hι' fun n x => b' n x < K)
    obtain ⟨s₄, hs₄⟩ := exists_matTorsion_coneMat_submatrix (F := F)
      (fun n => topLabelEquiv (b n) (hb n)) (fun n => topLabelEquiv (b' n) (hb' n))
      (hsub hι fun n x => b n x = K) (hsub hι' fun n x => b' n x = K)
    have hlow : ∀ j, ∃ t : ℤˣ, ∀ (hj : j < K) (M : ∀ n, Matrix (ι n) (ι (n + 1)) F)
        (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F) (f : ∀ n, Matrix (ι n) (ι' n) F),
        matTorsion (coneMat
          (fun n => (diagBlock b b j (p := fun n => n + 1) M n).submatrix
            (labelEquiv (b n) hj) (labelEquiv (b (n + 1)) hj))
          (fun n => (diagBlock b' b' j (p := fun n => n + 1) M' n).submatrix
            (labelEquiv (b' n) hj) (labelEquiv (b' (n + 1)) hj))
          (fun n => (diagBlock b b' j (p := id) f n).submatrix
            (labelEquiv (b n) hj) (labelEquiv (b' n) hj))) =
          ((t : ℤ) : F) * matTorsion (coneMat (diagBlock b b j (p := fun n => n + 1) M)
            (diagBlock b' b' j (p := fun n => n + 1) M') (diagBlock b b' j (p := id) f)) := by
      intro j
      by_cases hj : j < K
      · obtain ⟨t, ht⟩ := exists_matTorsion_coneMat_submatrix (F := F)
          (fun n => labelEquiv (b n) hj) (fun n => labelEquiv (b' n) hj)
          (hsub hι fun n x => b n x = j) (hsub hι' fun n x => b' n x = j)
        exact ⟨t, fun _ M M' f => ht _ _ _⟩
      · exact ⟨1, fun h => absurd h hj⟩
    choose t ht using hlow
    refine ⟨s₁ * s₂ * s₃ * (∏ j ∈ Finset.range K, t j) * s₄,
      fun M M' f hM hM' hf tM tM' tf hne => ?_⟩
    -- the two blocks
    have hMb : (fun n => (M n).submatrix (E n) (E (n + 1))) = fun n => fromBlocks
        ((M n).submatrix Subtype.val Subtype.val) ((M n).submatrix Subtype.val Subtype.val) 0
        ((M n).submatrix Subtype.val Subtype.val) := by
      funext n
      ext (x | x) (y | y) <;> first | rfl | exact tM n x.1 y.1 (by have := x.2; have := y.2; omega)
    have hM'b : (fun n => (M' n).submatrix (E' n) (E' (n + 1))) = fun n => fromBlocks
        ((M' n).submatrix Subtype.val Subtype.val) ((M' n).submatrix Subtype.val Subtype.val) 0
        ((M' n).submatrix Subtype.val Subtype.val) := by
      funext n
      ext (x | x) (y | y) <;>
        first | rfl | exact tM' n x.1 y.1 (by have := x.2; have := y.2; omega)
    have hfb : (fun n => (f n).submatrix (E n) (E' n)) = fun n => fromBlocks
        ((f n).submatrix Subtype.val Subtype.val) ((f n).submatrix Subtype.val Subtype.val) 0
        ((f n).submatrix Subtype.val Subtype.val) := by
      funext n
      ext (x | x) (y | y) <;> first | rfl | exact tf n x.1 y.1 (by have := x.2; have := y.2; omega)
    have hcone : ∀ n, coneMat (fun n => (M n).submatrix (E n) (E (n + 1)))
          (fun n => (M' n).submatrix (E' n) (E' (n + 1)))
              (fun n => (f n).submatrix (E n) (E' n)) n *
        coneMat (fun n => (M n).submatrix (E n) (E (n + 1)))
          (fun n => (M' n).submatrix (E' n) (E' (n + 1)))
          (fun n => (f n).submatrix (E n) (E' n)) (n + 1) = 0 := by
      refine coneMat_mul_eq_zero _ _ _ (fun n => ?_) (fun n => ?_) (fun n => ?_)
      · rw [submatrix_mul_equiv, hM, submatrix_zero, Pi.zero_apply, Pi.zero_apply]
      · rw [submatrix_mul_equiv, hM', submatrix_zero, Pi.zero_apply, Pi.zero_apply]
      · rw [submatrix_mul_equiv, submatrix_mul_equiv, hf]
    -- the lower block
    let A : ∀ n, Matrix {x // b n x < K} {y // b (n + 1) y < K} F := fun n =>
      (M n).submatrix Subtype.val Subtype.val
    let A' : ∀ n, Matrix {x // b' n x < K} {y // b' (n + 1) y < K} F := fun n =>
      (M' n).submatrix Subtype.val Subtype.val
    let fA : ∀ n, Matrix {x // b n x < K} {y // b' n y < K} F := fun n =>
      (f n).submatrix Subtype.val Subtype.val
    have hA : ∀ n, A n * A (n + 1) = 0 := fun n => by
      rw [submatrix_val_mul _ _ fun y z hy hz => tM (n + 1) y z (by omega), hM, submatrix_zero,
        Pi.zero_apply, Pi.zero_apply]
    have hA' : ∀ n, A' n * A' (n + 1) = 0 := fun n => by
      rw [submatrix_val_mul _ _ fun y z hy hz => tM' (n + 1) y z (by omega), hM', submatrix_zero,
        Pi.zero_apply, Pi.zero_apply]
    have hfA : ∀ n, A n * fA (n + 1) = fA n * A' n := fun n => by
      rw [submatrix_val_mul _ _ fun y z hy hz => tf (n + 1) y z (by omega),
        submatrix_val_mul _ _ fun y z hy hz => tM' n y z (by omega), hf]
    have hdiag : ∀ j, j < K →
        matTorsion (coneMat (diagBlock (fun n (x : {x // b n x < K}) => b n x.1)
            (fun n (x : {x // b n x < K}) => b n x.1) j
            (p := fun n => n + 1) A)
          (diagBlock (fun n (x : {x // b' n x < K}) => b' n x.1)
              (fun n (x : {x // b' n x < K}) => b' n x.1) j (p := fun n => n + 1) A')
          (diagBlock (fun n (x : {x // b n x < K}) => b n x.1)
              (fun n (x : {x // b' n x < K}) => b' n x.1) j (p := id) fA)) =
        ((t j : ℤ) : F) * matTorsion (coneMat (diagBlock b b j (p := fun n => n + 1) M)
          (diagBlock b' b' j (p := fun n => n + 1) M') (diagBlock b b' j (p := id) f)) :=
      fun j hj => (ht j hj M M' f).trans rfl
    have hlow := hs₃ A A' fA hA hA' hfA (fun n x y h => tM n x.1 y.1 h)
      (fun n x y h => tM' n x.1 y.1 h) (fun n x y h => tf n x.1 y.1 h) fun j hj => by
        rw [hdiag j hj]
        exact mul_ne_zero (intUnit_cast_ne_zero _) (hne j (Nat.lt_succ_of_lt hj))
    rw [Finset.prod_congr rfl fun j hj => hdiag j (Finset.mem_range.1 hj),
      Finset.prod_mul_distrib, ← Int.cast_prod, ← Units.coe_prod] at hlow
    have hlow0 : matTorsion (coneMat A A' fA) ≠ 0 := by
      rw [hlow]
      exact mul_ne_zero (intUnit_cast_ne_zero _) (mul_ne_zero (intUnit_cast_ne_zero _)
        (Finset.prod_ne_zero_iff.2 fun j hj => hne j (Nat.lt_succ_of_lt (Finset.mem_range.1 hj))))
    have h1 := hs₁ M M' f
    rw [hMb, hM'b, hfb] at hcone h1
    rw [hs₂ _ _ _ _ _ _ _ _ _ hcone hlow0, hlow] at h1
    have h4 := hs₄ (diagBlock b b K (p := fun n => n + 1) M)
      (diagBlock b' b' K (p := fun n => n + 1) M') (diagBlock b b' K (p := id) f)
    have htop : coneMat (fun n => ((M n).submatrix Subtype.val Subtype.val :
          Matrix {x // ¬b n x < K} {y // ¬b (n + 1) y < K} F))
        (fun n => ((M' n).submatrix Subtype.val Subtype.val :
          Matrix {x // ¬b' n x < K} {y // ¬b' (n + 1) y < K} F))
        (fun n => ((f n).submatrix Subtype.val Subtype.val :
          Matrix {x // ¬b n x < K} {y // ¬b' n y < K} F)) =
        coneMat (fun n => (diagBlock b b K (p := fun n => n + 1) M n).submatrix
            (topLabelEquiv (b n) (hb n)) (topLabelEquiv (b (n + 1)) (hb (n + 1))))
          (fun n => (diagBlock b' b' K (p := fun n => n + 1) M' n).submatrix
            (topLabelEquiv (b' n) (hb' n)) (topLabelEquiv (b' (n + 1)) (hb' (n + 1))))
          (fun n => (diagBlock b b' K (p := id) f n).submatrix
            (topLabelEquiv (b n) (hb n)) (topLabelEquiv (b' n) (hb' n))) := rfl
    rw [htop, h4] at h1
    rw [eq_intUnit_cast_mul h1, Finset.prod_range_succ]
    simp only [intUnit_cast_mul]
    ring

end SpineCalculus.Torsion
