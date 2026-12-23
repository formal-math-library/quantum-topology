import Canon.MatrixFactorization.Complex

/-!
# Homomorphisms of graded factorizations with a root

A linear map `E` between graded factorizations has the root `ρ` (`GradedFactorization.HasRoot`)
when some map back composes with it, on both sides, to the multiplication by `ρ` up to homotopy.
The property survives signs and tensoring with identities.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

/-- A linear map `E` from the graded factorization `A` to the graded factorization `B` has the
root `ρ`: there is a linear map `E'` back, even and of degree `2`, that commutes with the
differentials and such that `E' E` and `E E'` are the multiplication by `ρ` up to homotopies,
odd maps `h`, `h'` of degree `1 - n` with `E' E - ρ = h d + d h` and `E E' - ρ = h' d + d h'`. -/
def HasRoot {w w' : MvPolynomial ι ℚ} (A : GradedFactorization ι n w)
    (B : GradedFactorization ι n w') (E : A.carrier →ₗ[MvPolynomial ι ℚ] B.carrier)
    (ρ : MvPolynomial ι ℚ) : Prop :=
  ∃ (E' : B.carrier →ₗ[MvPolynomial ι ℚ] A.carrier)
    (h : A.carrier →ₗ[MvPolynomial ι ℚ] A.carrier)
    (h' : B.carrier →ₗ[MvPolynomial ι ℚ] B.carrier),
    IsGradedMap B.basis B.parity B.deg A.basis A.parity A.deg E' 0 2 ∧
    E' ∘ₗ B.d = A.d ∘ₗ E' ∧
    IsGradedMap A.basis A.parity A.deg A.basis A.parity A.deg h 1 (1 - n) ∧
    IsGradedMap B.basis B.parity B.deg B.basis B.parity B.deg h' 1 (1 - n) ∧
    E' ∘ₗ E - ρ • LinearMap.id = h ∘ₗ A.d + A.d ∘ₗ h ∧
    E ∘ₗ E' - ρ • LinearMap.id = h' ∘ₗ B.d + B.d ∘ₗ h'

/-- The negative of a map with a root has the same root. -/
theorem HasRoot.neg {w w' : MvPolynomial ι ℚ} {A : GradedFactorization ι n w}
    {B : GradedFactorization ι n w'} {E : A.carrier →ₗ[MvPolynomial ι ℚ] B.carrier}
    {ρ : MvPolynomial ι ℚ} (hE : HasRoot A B E ρ) : HasRoot A B (-E) ρ := by
  obtain ⟨E', h, h', hE', hd, hh, hh', e1, e2⟩ := hE
  refine ⟨-E', h, h', hE'.neg, ?_, hh, hh', ?_, ?_⟩
  · rw [LinearMap.neg_comp, LinearMap.comp_neg, hd]
  · rw [← e1, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
  · rw [← e2, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]

/-- The tensor product of a map with a root and an identity on the right has the same root. -/
theorem HasRoot.tensor_left {w w' : MvPolynomial ι ℚ} {A : GradedFactorization ι n w}
    {B : GradedFactorization ι n w'} {E : A.carrier →ₗ[MvPolynomial ι ℚ] B.carrier}
    {ρ : MvPolynomial ι ℚ} (hE : HasRoot A B E ρ) (N : GradedFactorization ι n w₂) :
    HasRoot (A.tensor N) (B.tensor N) (TensorProduct.map E LinearMap.id) ρ := by
  obtain ⟨E', h, h', hE', hd, hh, hh', e1, e2⟩ := hE
  have hd' : ∀ x, E' (B.d x) = A.d (E' x) := fun x => LinearMap.congr_fun hd x
  have e1' : ∀ x, E' (E x) - ρ • x = h (A.d x) + A.d (h x) :=
    fun x => LinearMap.congr_fun e1 x
  have e2' : ∀ x, E (E' x) - ρ • x = h' (B.d x) + B.d (h' x) :=
    fun x => LinearMap.congr_fun e2 x
  refine ⟨TensorProduct.map E' LinearMap.id, TensorProduct.map h LinearMap.id,
    TensorProduct.map h' LinearMap.id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := IsGradedMap.tensorMap hE' (IsGradedMap.id (b := N.basis) (pb := N.parity)
      (db := N.deg))
    simp only [add_zero] at this
    exact this
  · apply TensorProduct.ext'
    intro x y
    show TensorProduct.map E' LinearMap.id ((TensorProduct.map B.d LinearMap.id
        + TensorProduct.map B.sign N.d :
          B.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
            (x ⊗ₜ[MvPolynomial ι ℚ] y))
      = (TensorProduct.map A.d LinearMap.id + TensorProduct.map A.sign N.d :
          A.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
        (TensorProduct.map E' LinearMap.id (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [hd', sign_comp_of_even hE']
  · have := IsGradedMap.tensorMap hh (IsGradedMap.id (b := N.basis) (pb := N.parity)
      (db := N.deg))
    simp only [add_zero] at this
    exact this
  · have := IsGradedMap.tensorMap hh' (IsGradedMap.id (b := N.basis) (pb := N.parity)
      (db := N.deg))
    simp only [add_zero] at this
    exact this
  · apply TensorProduct.ext'
    intro x y
    show TensorProduct.map E' LinearMap.id (TensorProduct.map E LinearMap.id
          (x ⊗ₜ[MvPolynomial ι ℚ] y)) - ρ • (x ⊗ₜ[MvPolynomial ι ℚ] y)
      = TensorProduct.map h LinearMap.id ((TensorProduct.map A.d LinearMap.id
        + TensorProduct.map A.sign N.d :
          A.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
            (x ⊗ₜ[MvPolynomial ι ℚ] y))
        + (TensorProduct.map A.d LinearMap.id + TensorProduct.map A.sign N.d :
          A.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
          (TensorProduct.map h LinearMap.id (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [sign_comp_of_odd hh, TensorProduct.neg_tmul, TensorProduct.smul_tmul',
      ← TensorProduct.sub_tmul, e1', TensorProduct.add_tmul]
    abel
  · apply TensorProduct.ext'
    intro x y
    show TensorProduct.map E LinearMap.id (TensorProduct.map E' LinearMap.id
          (x ⊗ₜ[MvPolynomial ι ℚ] y)) - ρ • (x ⊗ₜ[MvPolynomial ι ℚ] y)
      = TensorProduct.map h' LinearMap.id ((TensorProduct.map B.d LinearMap.id
        + TensorProduct.map B.sign N.d :
          B.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
            (x ⊗ₜ[MvPolynomial ι ℚ] y))
        + (TensorProduct.map B.d LinearMap.id + TensorProduct.map B.sign N.d :
          B.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
          (TensorProduct.map h' LinearMap.id (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [sign_comp_of_odd hh', TensorProduct.neg_tmul, TensorProduct.smul_tmul',
      ← TensorProduct.sub_tmul, e2', TensorProduct.add_tmul]
    abel

/-- The tensor product of an identity on the left and a map with a root has the same root. -/
theorem HasRoot.tensor_right {w w' : MvPolynomial ι ℚ} {A : GradedFactorization ι n w}
    {B : GradedFactorization ι n w'} {E : A.carrier →ₗ[MvPolynomial ι ℚ] B.carrier}
    {ρ : MvPolynomial ι ℚ} (hE : HasRoot A B E ρ) (M : GradedFactorization ι n w₁) :
    HasRoot (M.tensor A) (M.tensor B) (TensorProduct.map LinearMap.id E) ρ := by
  obtain ⟨E', h, h', hE', hd, hh, hh', e1, e2⟩ := hE
  have hd' : ∀ x, E' (B.d x) = A.d (E' x) := fun x => LinearMap.congr_fun hd x
  have e1' : ∀ x, E' (E x) - ρ • x = h (A.d x) + A.d (h x) :=
    fun x => LinearMap.congr_fun e1 x
  have e2' : ∀ x, E (E' x) - ρ • x = h' (B.d x) + B.d (h' x) :=
    fun x => LinearMap.congr_fun e2 x
  refine ⟨TensorProduct.map LinearMap.id E', TensorProduct.map M.sign h,
    TensorProduct.map M.sign h', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := IsGradedMap.tensorMap (IsGradedMap.id (b := M.basis) (pb := M.parity)
      (db := M.deg)) hE'
    simp only [zero_add] at this
    exact this
  · apply TensorProduct.ext'
    intro x y
    show TensorProduct.map LinearMap.id E' ((TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign B.d :
          M.carrier ⊗[MvPolynomial ι ℚ] B.carrier →ₗ[MvPolynomial ι ℚ] _)
            (x ⊗ₜ[MvPolynomial ι ℚ] y))
      = (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign A.d :
          M.carrier ⊗[MvPolynomial ι ℚ] A.carrier →ₗ[MvPolynomial ι ℚ] _)
        (TensorProduct.map LinearMap.id E' (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [hd']
  · have := IsGradedMap.tensorMap M.sign_graded hh
    simp only [zero_add] at this
    exact this
  · have := IsGradedMap.tensorMap M.sign_graded hh'
    simp only [zero_add] at this
    exact this
  · apply TensorProduct.ext'
    intro x y
    show TensorProduct.map LinearMap.id E' (TensorProduct.map LinearMap.id E
          (x ⊗ₜ[MvPolynomial ι ℚ] y)) - ρ • (x ⊗ₜ[MvPolynomial ι ℚ] y)
      = TensorProduct.map M.sign h ((TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign A.d :
          M.carrier ⊗[MvPolynomial ι ℚ] A.carrier →ₗ[MvPolynomial ι ℚ] _)
            (x ⊗ₜ[MvPolynomial ι ℚ] y))
        + (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign A.d :
          M.carrier ⊗[MvPolynomial ι ℚ] A.carrier →ₗ[MvPolynomial ι ℚ] _)
          (TensorProduct.map M.sign h (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [sign_comp_of_odd M.d_graded, sign_sign, TensorProduct.neg_tmul,
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, e1', TensorProduct.tmul_add]
    abel
  · apply TensorProduct.ext'
    intro x y
    show TensorProduct.map LinearMap.id E (TensorProduct.map LinearMap.id E'
          (x ⊗ₜ[MvPolynomial ι ℚ] y)) - ρ • (x ⊗ₜ[MvPolynomial ι ℚ] y)
      = TensorProduct.map M.sign h' ((TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign B.d :
          M.carrier ⊗[MvPolynomial ι ℚ] B.carrier →ₗ[MvPolynomial ι ℚ] _)
            (x ⊗ₜ[MvPolynomial ι ℚ] y))
        + (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign B.d :
          M.carrier ⊗[MvPolynomial ι ℚ] B.carrier →ₗ[MvPolynomial ι ℚ] _)
          (TensorProduct.map M.sign h' (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [sign_comp_of_odd M.d_graded, sign_sign, TensorProduct.neg_tmul,
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, e2', TensorProduct.tmul_add]
    abel

end GradedFactorization

end MatrixFactorization
