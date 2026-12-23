import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureSplitting

/-!
# The signature of a unimodular matrix with a prescribed dual block

If a unimodular symmetric matrix has the principal block `A₂` and its inverse has on the other
indices the block `-A`, up to signs of the basis vectors, then its signature is that of `A₂` minus
that of `A`.

## Main results

* `Canon.IntegralForm.signature_eq_sub_of_dual`
-/

open Matrix QuadraticMap

namespace Canon.IntegralForm

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Renaming the indices keeps the signature. -/
theorem signature_submatrix_equiv (e : m ≃ n) (A : Matrix n n ℤ) :
    signature (A.submatrix e e) = signature A := by
  have h := equivalent_realForm_reindex e.symm A
  rw [signature, signature, h.sigPos_eq, h.sigNeg_eq]
  rfl

/-- A change of sign of the matrix changes that of the signature, whatever the signs of the basis
vectors. -/
theorem signature_eq_neg_of_signs {A B : Matrix n n ℤ} (s : n → ℤˣ)
    (h : ∀ i j, A i j = -(s i * s j : ℤ) * B i j) : signature A = -signature B := by
  let e : (n → ℝ) ≃ₗ[ℝ] n → ℝ := LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfUnit (Units.map (Int.castRingHom ℝ).toMonoidHom (s i))
  have he : (realForm A).Equivalent (-realForm B) := ⟨⟨e, fun x => by
    show -(realForm B (e x)) = realForm A x
    simp only [realForm_eq_dotProduct, dotProduct, mulVec, Matrix.map_apply, h,
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [e, LinearEquiv.smulOfUnit, Units.smul_def]
    ring⟩⟩
  rw [signature, signature, he.sigPos_eq, he.sigNeg_eq, sigPos_neg, sigNeg_neg]
  ring

/-- The signature of a unimodular matrix with block `A₂` whose inverse has the block `-A` on the
other indices, up to signs of the basis vectors. -/
theorem signature_eq_sub_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℤ}
    (hT : T.IsSymm) (hu : IsUnit T.det) (e : m ⊕ n ≃ ι) {A₂ : Matrix m m ℤ}
    (h₂ : ∀ i j, T (e (.inl i)) (e (.inl j)) = A₂ i j) {A : Matrix n n ℤ} (s : n → ℤˣ)
    (h : ∀ i j, A i j = -(s i * s j : ℤ) * T⁻¹ (e (.inr i)) (e (.inr j))) :
    signature T = signature A₂ - signature A := by
  set t : Finset ι := Finset.univ.image fun i => e (.inl i) with ht
  have hl : ∀ i, e (.inl i) ∈ t := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hr : ∀ j, e (.inr j) ∈ tᶜ := fun j => by
    simp [ht, e.injective.eq_iff]
  have hfl : Function.Bijective fun i => (⟨e (.inl i), hl i⟩ : t) :=
    ⟨fun a b hab => Sum.inl_injective (e.injective (congrArg Subtype.val hab)), fun ⟨x, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨i, rfl⟩⟩
  have hfr : Function.Bijective fun j => (⟨e (.inr j), hr j⟩ : (tᶜ : Finset ι)) :=
    ⟨fun a b hab => Sum.inr_injective (e.injective (congrArg Subtype.val hab)), fun ⟨x, hx⟩ => by
      obtain ⟨y, rfl⟩ := e.surjective x
      rcases y with i | j
      · exact absurd (hl i) (Finset.mem_compl.1 hx)
      · exact ⟨j, rfl⟩⟩
  have e₂ : signature (T.submatrix (fun i : t => i.1) fun i => i.1) = signature A₂ := by
    rw [← signature_submatrix_equiv (Equiv.ofBijective _ hfl), submatrix_submatrix]
    exact congrArg signature (Matrix.ext fun i j => h₂ i j)
  have e₁ : signature (T⁻¹.submatrix (fun i : (tᶜ : Finset ι) => i.1) fun i => i.1) =
      -signature A := by
    rw [← signature_submatrix_equiv (Equiv.ofBijective _ hfr), submatrix_submatrix,
      signature_eq_neg_of_signs s (fun i j => h i j), neg_neg]
    rfl
  rw [signature_eq_add_submatrix_inv hT hu t, e₂, e₁, sub_eq_add_neg]

end Canon.IntegralForm
