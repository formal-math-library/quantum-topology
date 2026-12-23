/-
Meyer's signature of matrices as the signature of a form on isometries.
-/
import Canon.Lemmas.LinearAlgebra.MeyerSignature
import Canon.Surface.MeyerCocycle
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Meyer's signature of symplectic matrices

The signature of matrices is that of Meyer's form of the isometries they define.  So on the
mapping classes whose matrices are symplectic Meyer's function is a two-cocycle.

## Main results

* `Matrix.meyerSignature_eq_meyerFormSig`
* `Surface.meyerCocycle_mem_cocycles₂`
-/

open CategoryTheory AlgebraicTopology
open scoped Manifold Matrix

noncomputable section

namespace Matrix

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- The linear automorphism of an invertible matrix. -/
def linearEquivHom (n : Type*) [Fintype n] [DecidableEq n] :
    GL n ℝ →* ((n → ℝ) ≃ₗ[ℝ] (n → ℝ)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ _).toMonoidHom.comp
    GeneralLinearGroup.toLin.toMonoidHom

/-- The automorphism multiplies by the matrix. -/
@[simp] theorem linearEquivHom_apply {n : Type*} [Fintype n] [DecidableEq n] (A : GL n ℝ)
    (v : n → ℝ) : linearEquivHom n A v = (A : Matrix n n ℝ) *ᵥ v :=
  GeneralLinearGroup.toLin_apply A v

/-- The inverse automorphism multiplies by the inverse matrix. -/
theorem linearEquivHom_symm_apply {n : Type*} [Fintype n] [DecidableEq n] (A : GL n ℝ)
    (v : n → ℝ) : (linearEquivHom n A).symm v = ((A⁻¹ : GL n ℝ) : Matrix n n ℝ) *ᵥ v := by
  rw [← linearEquivHom_apply, map_inv]
  rfl

/-- The standard form is alternating. -/
theorem meyerSymplecticForm_isAlt : (meyerSymplecticForm l).IsAlt := fun v => by
  have h : v ⬝ᵥ (-J l ℝ) *ᵥ v = -(v ⬝ᵥ (-J l ℝ) *ᵥ v) := by
    conv_lhs => rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, transpose_neg,
      J_transpose]
    rw [neg_neg, ← dotProduct_neg, neg_mulVec, neg_neg]
  rw [meyerSymplecticForm, toBilin'_apply']
  linarith

/-- The standard form is nondegenerate. -/
theorem meyerSymplecticForm_nondegenerate : (meyerSymplecticForm l).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (IsUnit.ne_zero ?_)
  rw [det_neg]
  exact (IsUnit.pow _ isUnit_one.neg).mul (isUnit_det_J l ℝ)

/-- A matrix with `Aᵀ J A = J` keeps the standard form. -/
theorem meyerSymplecticForm_mulVec {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hA : Aᵀ * J l ℝ * A = J l ℝ)
    (v w : l ⊕ l → ℝ) :
    meyerSymplecticForm l (A *ᵥ v) (A *ᵥ w) = meyerSymplecticForm l v w := by
  have h : meyerSymplecticForm l (A *ᵥ v) (A *ᵥ w) =
      toBilin' (Aᵀ * (-J l ℝ) * A) v w := by
    rw [← toBilin'_comp]
    rfl
  rw [h, mul_neg, neg_mul, hA]
  rfl

/-- **Meyer's signature of matrices is that of Meyer's form of their automorphisms.** -/
theorem meyerSignature_eq_meyerFormSig (A B : symplecticGroup l ℝ) :
    meyerSignature A B = LinearMap.BilinForm.meyerFormSig (meyerSymplecticForm l)
      (linearEquivHom _ (symplecticToGL l A)) (linearEquivHom _ (symplecticToGL l B)) := by
  have hdom : meyerDomain (symplecticToGL l A) (symplecticToGL l B) =
      LinearMap.BilinForm.meyerSpace (linearEquivHom _ (symplecticToGL l A)) (linearEquivHom _ (symplecticToGL l B)) := by
    ext p
    simp [meyerDomain, LinearMap.BilinForm.meyerSpace, linearEquivHom_symm_apply]
  have he : (meyerPairing (symplecticToGL l A) (symplecticToGL l B)).toQuadraticMap.Equivalent
      (LinearMap.BilinForm.meyerForm (meyerSymplecticForm l) (linearEquivHom _ (symplecticToGL l A))
        (linearEquivHom _ (symplecticToGL l B))).toQuadraticMap :=
    ⟨{ toLinearEquiv := LinearEquiv.ofEq _ _ hdom
       map_app' := fun p => by
        simp [meyerPairing, LinearMap.BilinForm.meyerForm_apply] }⟩
  rw [meyerSignature, LinearMap.BilinForm.meyerFormSig, he.sigPos_eq, he.sigNeg_eq]

end Matrix

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S} {g : ℕ}
  {b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

/-- A symplectic integer matrix keeps the standard real form. -/
theorem meyerSymplecticForm_realHomologyMatrix
    (hb : ∀ φ : HomeoMod o (∅ : Set S), LinearMap.toMatrix b b (HomeoMod.homologyAction o φ) ∈
      Matrix.symplecticGroup (Fin g) ℤ) (φ : HomeoMod o (∅ : Set S)) (v w : Fin g ⊕ Fin g → ℝ) :
    Matrix.meyerSymplecticForm (Fin g) (Matrix.linearEquivHom _ (realHomologyMatrix o b φ) v)
        (Matrix.linearEquivHom _ (realHomologyMatrix o b φ) w) =
      Matrix.meyerSymplecticForm (Fin g) v w := by
  have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (SymplecticGroup.mem_iff'.1 (hb φ))
  rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.transpose_map, hJ] at h
  rw [Matrix.linearEquivHom_apply, Matrix.linearEquivHom_apply]
  exact Matrix.meyerSymplecticForm_mulVec h v w

/-- Symplectic integer matrices give symplectic real matrices. -/
theorem realHomologyMatrix_mem_symplecticGroup
    (hb : ∀ φ : HomeoMod o (∅ : Set S), LinearMap.toMatrix b b (HomeoMod.homologyAction o φ) ∈
      Matrix.symplecticGroup (Fin g) ℤ) (φ : HomeoMod o (∅ : Set S)) :
    (realHomologyMatrix o b φ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) ∈
      Matrix.symplecticGroup (Fin g) ℝ := by
  have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (SymplecticGroup.mem_iff.1 (hb φ))
  rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.transpose_map, hJ] at h
  exact SymplecticGroup.mem_iff.2 h

/-- When the matrices are symplectic, Meyer's function is the signature of Meyer's form of their
automorphisms. -/
theorem meyerSignature_eq_meyerFormSig
    (hb : ∀ φ : HomeoMod o (∅ : Set S), LinearMap.toMatrix b b (HomeoMod.homologyAction o φ) ∈
      Matrix.symplecticGroup (Fin g) ℤ) (φ ψ : HomeoMod o (∅ : Set S)) :
    HomeoMod.homologySignature o b (φ, ψ) =
      LinearMap.BilinForm.meyerFormSig (Matrix.meyerSymplecticForm (Fin g))
        (Matrix.linearEquivHom _ (realHomologyMatrix o b φ))
        (Matrix.linearEquivHom _ (realHomologyMatrix o b ψ)) := by
  rw [HomeoMod.homologySignature, dif_pos ⟨realHomologyMatrix_mem_symplecticGroup hb φ,
    realHomologyMatrix_mem_symplecticGroup hb ψ⟩, Matrix.meyerSignature_eq_meyerFormSig]
  congr 2 <;> exact Units.ext rfl

/-- **Meyer's function is a cocycle** when the matrices are symplectic. -/
theorem meyerCocycle_mem_cocycles₂
    (hb : ∀ φ : HomeoMod o (∅ : Set S), LinearMap.toMatrix b b (HomeoMod.homologyAction o φ) ∈
      Matrix.symplecticGroup (Fin g) ℤ) :
    HomeoMod.homologySignature o b ∈
      groupCohomology.cocycles₂ (Rep.trivial ℤ (HomeoMod o (∅ : Set S)) ℤ) := by
  refine (groupCohomology.mem_cocycles₂_iff
    (A := Rep.trivial ℤ (HomeoMod o (∅ : Set S)) ℤ) _).2 fun φ ψ χ => ?_
  have h := LinearMap.BilinForm.meyerFormSig_cocycle Matrix.meyerSymplecticForm_isAlt
    Matrix.meyerSymplecticForm_nondegenerate (meyerSymplecticForm_realHomologyMatrix hb φ)
    (meyerSymplecticForm_realHomologyMatrix hb ψ) (meyerSymplecticForm_realHomologyMatrix hb χ)
  simp only [meyerSignature_eq_meyerFormSig hb, map_mul]
  exact ((add_comm _ _).trans h).trans (add_comm _ _)

end Surface

end
