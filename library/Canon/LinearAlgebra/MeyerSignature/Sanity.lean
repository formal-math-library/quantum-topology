/-
Tests for Meyer's signature of two symplectic matrices.
-/
import Canon.LinearAlgebra.MeyerSignature
import Canon.Lemmas.LinearAlgebra.MeyerSignatureValues
import Canon.Lemmas.Inertia.QuadraticForm
import Canon.Lemmas.LinearAlgebra.MeyerTransvection
import Canon.Topology.MappingClassGroup.MeyerCocycle.Sanity

/-!
# Tests for `Matrix.meyerSignature`

* For symplectic matrices Meyer's form is symmetric, and its signature is the signature of
  `LinearMap.BilinForm.meyerFormSig` for the standard form.
* It is the number of positive less that of negative eigenvalues of the Gram matrix of Meyer's
  form in any basis.
* The cocycle identity, the invariance under conjugation by symplectic matrices, the change of
  sign at the inverses in the other order, and the value zero at the identity and at a matrix
  with its inverse.
* Values in every genus `g`: `g` at two positive shears, `-g` at two negative ones and `-2 g` at
  two quarter turns.
* It is not the triple-index cocycle `σ((f g) L, f L, L)` of a lagrangian `L`.
-/

noncomputable section

namespace Matrix.MeyerSignatureSanity

open QuadraticMap LinearMap.BilinForm

variable {l : Type*} [Fintype l] [DecidableEq l] {A B C : symplecticGroup l ℝ}

/-- An invertible matrix as a linear automorphism. -/
def equivHom : GL (l ⊕ l) ℝ →* ((l ⊕ l → ℝ) ≃ₗ[ℝ] (l ⊕ l → ℝ)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ _).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin : GL (l ⊕ l) ℝ ≃* _).toMonoidHom

/-- The automorphism of a matrix multiplies by the matrix. -/
theorem equivHom_apply (A : GL (l ⊕ l) ℝ) (x : l ⊕ l → ℝ) :
    equivHom A x = (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ x :=
  rfl

/-- The automorphism of a symplectic matrix. -/
def sympHom : symplecticGroup l ℝ →* ((l ⊕ l → ℝ) ≃ₗ[ℝ] (l ⊕ l → ℝ)) :=
  equivHom.comp (symplecticToGL l)

/-- The automorphism of a symplectic matrix multiplies by it. -/
theorem sympHom_apply (A : symplecticGroup l ℝ) (x : l ⊕ l → ℝ) :
    sympHom A x = (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ x :=
  rfl

/-- A symplectic matrix keeps the standard form. -/
theorem apply_sympHom (A : symplecticGroup l ℝ) (x y : l ⊕ l → ℝ) :
    meyerSymplecticForm l (sympHom A x) (sympHom A y) = meyerSymplecticForm l x y := by
  rw [sympHom_apply, sympHom_apply, meyerSymplecticForm, toBilin'_apply', toBilin'_apply',
    mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, (SymplecticGroup.mem_iff'.1 A.2)]

/-- The standard form pairs the two halves of a vector with the sign `1` in this order. -/
theorem meyerSymplecticForm_apply (x y : l ⊕ l → ℝ) :
    meyerSymplecticForm l x y = ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) :=
  toBilin'_neg_J_apply x y

/-- The standard form is alternating. -/
theorem isAlt_meyerSymplecticForm : (meyerSymplecticForm l).IsAlt := fun x => by
  simp [meyerSymplecticForm_apply, mul_comm]

/-- The standard form is nondegenerate. -/
theorem nondegenerate_meyerSymplecticForm : (meyerSymplecticForm l).Nondegenerate :=
  (Matrix.nondegenerate_of_det_ne_zero (by
    rw [det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (isUnit_det_J l ℝ).ne_zero)).toBilin'

/-- Meyer's space of two matrices is the space of the two automorphisms. -/
theorem mem_meyerDomain_iff (A B : GL (l ⊕ l) ℝ) (p : (l ⊕ l → ℝ) × (l ⊕ l → ℝ)) :
    p ∈ meyerDomain A B ↔ p ∈ meyerSpace (equivHom A) (equivHom B) := by
  simp only [meyerDomain, meyerSpace, LinearMap.mem_ker, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, mulVecLin_apply,
    LinearMap.sub_apply, LinearMap.id_apply, sub_mulVec, one_mulVec, LinearEquiv.coe_coe,
    equivHom_apply]
  rw [show (equivHom A).symm p.1 = ((A⁻¹ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ p.1 by
    rw [← equivHom_apply, map_inv]; rfl]

/-- **The link**: the value is the signature of Meyer's form of the two automorphisms. -/
theorem meyerSignature_eq (A B : symplecticGroup l ℝ) :
    meyerSignature A B = meyerFormSig (meyerSymplecticForm l) (sympHom A) (sympHom B) := by
  have e : Equivalent (meyerPairing (symplecticToGL l A) (symplecticToGL l B)).toQuadraticMap
      (meyerForm (meyerSymplecticForm l) (sympHom A) (sympHom B)).toQuadraticMap :=
    ⟨{ toLinearEquiv := LinearEquiv.ofEq _ _ (SetLike.ext (mem_meyerDomain_iff _ _))
       map_app' := fun p => by
        change meyerSymplecticForm l _ _ = meyerSymplecticForm l _ _
        simp [sympHom_apply, show ((symplecticToGL l B : GL (l ⊕ l) ℝ) :
          Matrix (l ⊕ l) (l ⊕ l) ℝ) = B from rfl] }⟩
  rw [meyerSignature, meyerFormSig, e.sigPos_eq, e.sigNeg_eq]

/-- For symplectic matrices Meyer's form is symmetric. -/
theorem meyerPairing_comm (A B : symplecticGroup l ℝ)
    (p q : meyerDomain (symplecticToGL l A) (symplecticToGL l B)) :
    meyerPairing (symplecticToGL l A) (symplecticToGL l B) p q =
      meyerPairing (symplecticToGL l A) (symplecticToGL l B) q p := by
  have h := meyerForm_comm isAlt_meyerSymplecticForm (apply_sympHom A) (apply_sympHom B)
    ⟨p.1, (mem_meyerDomain_iff _ _ _).1 p.2⟩ ⟨q.1, (mem_meyerDomain_iff _ _ _).1 q.2⟩
  simpa [meyerForm_apply, meyerPairing, sub_mulVec, sympHom_apply,
    show ((symplecticToGL l B : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) = B from rfl] using h

/-- **The signature of the form**: in every basis of `V_{A,B}` the value is the number of positive
less that of negative eigenvalues of the Gram matrix of Meyer's symmetric form. -/
theorem meyerSignature_eq_signature_gram (A B : symplecticGroup l ℝ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℝ (meyerDomain (symplecticToGL l A) (symplecticToGL l B))) :
    meyerSignature A B =
      (LinearMap.toMatrix₂ b b (meyerPairing (symplecticToGL l A) (symplecticToGL l B))).signature := by
  have h : QuadraticMap.associated (R := ℝ)
      (meyerPairing (symplecticToGL l A) (symplecticToGL l B)).toQuadraticMap =
        meyerPairing (symplecticToGL l A) (symplecticToGL l B) :=
    QuadraticMap.associated_left_inverse ℝ fun p q => meyerPairing_comm A B p q
  rw [meyerSignature, Matrix.signature, ← QuadraticForm.posInertia_toMatrix _ b,
    ← QuadraticForm.negInertia_toMatrix _ b, QuadraticForm.toMatrix, h]

/-- **The cocycle identity.** -/
theorem meyerSignature_cocycle (A B C : symplecticGroup l ℝ) :
    meyerSignature A B + meyerSignature (A * B) C =
      meyerSignature A (B * C) + meyerSignature B C := by
  simp only [meyerSignature_eq, map_mul]
  exact meyerFormSig_cocycle isAlt_meyerSymplecticForm nondegenerate_meyerSymplecticForm
    (apply_sympHom A) (apply_sympHom B) (apply_sympHom C)

/-- The value is zero when the first matrix is the identity. -/
theorem meyerSignature_one_left (B : symplecticGroup l ℝ) : meyerSignature 1 B = 0 := by
  rw [meyerSignature_eq, map_one]
  exact meyerFormSig_one_left _ _

/-- The value is zero when the second matrix is the identity. -/
theorem meyerSignature_one_right (A : symplecticGroup l ℝ) : meyerSignature A 1 = 0 := by
  rw [meyerSignature_eq, map_one]
  exact meyerFormSig_one_right isAlt_meyerSymplecticForm nondegenerate_meyerSymplecticForm
    (apply_sympHom A)

/-- The value at a matrix and its inverse is zero. -/
theorem meyerSignature_inv (A : symplecticGroup l ℝ) : meyerSignature A A⁻¹ = 0 := by
  rw [meyerSignature_eq, map_inv]
  exact meyerFormSig_inv isAlt_meyerSymplecticForm nondegenerate_meyerSymplecticForm
    (apply_sympHom A)

/-- The value changes sign at the inverses in the other order. -/
theorem meyerSignature_inv_inv (A B : symplecticGroup l ℝ) :
    meyerSignature B⁻¹ A⁻¹ = -meyerSignature A B := by
  rw [meyerSignature_eq, meyerSignature_eq, map_inv, map_inv]
  exact meyerFormSig_inv_inv isAlt_meyerSymplecticForm nondegenerate_meyerSymplecticForm
    (apply_sympHom A) (apply_sympHom B)

/-- The value is invariant under conjugation by a symplectic matrix. -/
theorem meyerSignature_conj (A B C : symplecticGroup l ℝ) :
    meyerSignature (C * A * C⁻¹) (C * B * C⁻¹) = meyerSignature A B := by
  simp only [meyerSignature_eq, map_mul, map_inv]
  exact meyerFormSig_conj (apply_sympHom A) (apply_sympHom C)

section Values

variable (l)

/-- **The value at two equal shears** of parameter `t` is `g` times the sign of `t`. -/
theorem meyerSignature_shear_shear {t : ℝ} (ht : t ≠ 0) :
    meyerSignature (symplecticShearElem l t) (symplecticShearElem l t) =
      (SignType.sign t : ℤ) * Fintype.card l :=
  meyerSignature_symplecticShear_self l ht

/-- Two positive shears have the value `g`. -/
theorem meyerSignature_shear_one :
    meyerSignature (symplecticShearElem l 1) (symplecticShearElem l 1) = Fintype.card l := by
  simp [meyerSignature_shear_shear l one_ne_zero]

/-- Two negative shears have the value `-g`. -/
theorem meyerSignature_shear_neg_one :
    meyerSignature (symplecticShearElem l (-1)) (symplecticShearElem l (-1)) = -(Fintype.card l : ℤ) := by
  simp [meyerSignature_shear_shear l (neg_ne_zero.2 one_ne_zero)]

/-- Two quarter turns have the value `-2 g`. -/
theorem meyerSignature_quarterTurn :
    meyerSignature (quarterTurnElem l) (quarterTurnElem l) = -2 * (Fintype.card l : ℤ) := by
  set S := quarterTurn l
  have hdom : ∀ p : meyerDomain S S, ∀ i,
      p.1.1 (.inl i) = -p.1.2 (.inr i) ∧ p.1.1 (.inr i) = p.1.2 (.inl i) := fun p i => by
    have h1 := congrFun (LinearMap.mem_ker.1 p.2) (.inl i)
    have h2 := congrFun (LinearMap.mem_ker.1 p.2) (.inr i)
    simp [S, quarterTurn, J_mulVec] at h1 h2
    constructor <;> linarith
  rw [meyerSignature, show symplecticToGL l (quarterTurnElem l) = S from Units.ext rfl,
    QuadraticForm.sigPos_sub_sigNeg_eq_of_dotProduct _
    (LinearMap.snd ℝ _ _ ∘ₗ (meyerDomain S S).subtype) (-2 : ℝ)
    (fun v => ⟨⟨(Sum.elim (fun i => -v (.inr i)) (fun i => v (.inl i)), v), LinearMap.mem_ker.2 (by
      ext (i | i) <;> simp [S, quarterTurn, J_mulVec] <;> ring)⟩, rfl⟩)
    fun p => ?_, sign_neg (by norm_num : (-2 : ℝ) < 0)]
  · simp [Fintype.card_sum]
    ring
  change meyerSymplecticForm l (p.1.1 + p.1.2)
    (((1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) - (S : Matrix (l ⊕ l) (l ⊕ l) ℝ)) *ᵥ p.1.2) = _
  rw [meyerSymplecticForm_apply, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply]
  simp [S, quarterTurn, sub_mulVec, J_mulVec, (hdom p i).1, (hdom p i).2]
  ring

/-- **Another function than the triple-index cocycle of a lagrangian.**  The span `L` of the
first half of the basis is fixed by the positive shear `f`, so `σ((f f) L, f L, L)` vanishes,
while `τ(f, f)` is the genus. -/
theorem meyerSignature_ne_tripleIndex :
    let f := Matrix.toLin' ((symplecticShear l 1 : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)
    let L := LinearMap.ker (LinearMap.funLeft ℝ ℝ (Sum.inr : l → l ⊕ l))
    (meyerSymplecticForm l).meyerCocycle L f f = 0 ∧
      meyerSignature (symplecticShearElem l 1) (symplecticShearElem l 1) = Fintype.card l := by
  intro f L
  refine ⟨?_, meyerSignature_shear_one l⟩
  have mem : ∀ {v}, v ∈ L ↔ ∀ i, v (.inr i) = 0 := fun {v} => by
    simp [L, funext_iff, LinearMap.funLeft_apply]
  have fix : ∀ v ∈ L, f v = v := fun v hv => by
    ext (i | i) <;> simp [f, symplecticShear, fromBlocks_mulVec, mem.1 hv]
  have image : L.map f = L := by
    ext v
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ (fix w hw).symm ▸ hw, fun hv => ⟨v, hv, fix v hv⟩⟩
  rw [← LinearMap.BilinForm.meyerCocycle_one_left (meyerSymplecticForm l) (L := L)
    (fun x hx y hy => by simp [meyerSymplecticForm_apply, mem.1 hx, mem.1 hy]) 1]
  unfold LinearMap.BilinForm.meyerCocycle
  rw [Module.End.mul_eq_comp, Submodule.map_comp, image, image, one_mul, Module.End.one_eq_id,
    Submodule.map_id]

/-- The signature is not zero on the symplectic matrices of genus one. -/
theorem exists_meyerSignature_ne_zero :
    ∃ A B : symplecticGroup (Fin 1) ℝ, meyerSignature A B ≠ 0 :=
  ⟨symplecticShearElem (Fin 1) 1, symplecticShearElem (Fin 1) 1, by
    rw [meyerSignature_shear_one]; simp⟩

end Values

end Matrix.MeyerSignatureSanity

end
