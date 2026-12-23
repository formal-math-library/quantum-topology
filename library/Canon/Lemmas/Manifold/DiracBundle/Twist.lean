/-
Dual bundles and twisted Dirac bundles.
-/
import Canon.Lemmas.Manifold.DiracBundle.Dirac
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Twisted Dirac bundles

A Hermitian bundle with unitary connection has a dual with the conjugate matrices.  A Dirac
bundle tensored with a Hermitian bundle with unitary connection over the same cover is a Dirac
bundle, with Clifford multiplication on the first factor.  A grading of a Dirac bundle is a
self-adjoint involution commuting with the transition matrices and the connection forms and
anticommuting with Clifford multiplication; it passes to twists.

## Main definitions

* `Manifold.UnitaryConnection.dual`, `Manifold.DiracBundle.twist`.
* `Manifold.DiracBundle.IsGrading B ε`.

## Main results

* `Manifold.DiracBundle.IsGrading.twist`.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology Kronecker ComplexConjugate

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {k l k' l' : Type}

/-- The derivative of a Kronecker product. -/
theorem matrixDeriv_kronecker {P : X → Matrix k l ℂ} {Q : X → Matrix k' l' ℂ} {x : X}
    (hP : ∀ a b, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => P y a b) x)
    (hQ : ∀ a b, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => Q y a b) x) (v : TangentSpace I x) :
    matrixDeriv I (fun y => P y ⊗ₖ Q y) x v =
      matrixDeriv I P x v ⊗ₖ Q x + P x ⊗ₖ matrixDeriv I Q x v := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  have h := ((hP a b).hasMFDerivAt.mul (hQ a' b').hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L v) h).trans ?_
  exact (add_comm _ _).trans (congrArg₂ (· + ·) (mul_comm _ _) rfl)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {U : FrameCover M} {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν]
  [DecidableEq ν]

namespace UnitaryConnection

/-- The dual bundle, given by the conjugate matrices. -/
def dual (C : UnitaryConnection n U κ) : UnitaryConnection n U κ where
  coord i j x := (C.coord i j x)ᴴᵀ
  coord_mem_unitaryGroup i j x hx := by
    have h := C.coord_mem_unitaryGroup i j x hx
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h ⊢
    rw [show ((C.coord i j x)ᴴᵀ)ᴴ = (C.coord i j x)ᵀ by ext; simp, ← transpose_mul, h,
      transpose_one]
  coord_mul i j k x hx := by
    rw [← C.coord_mul i j k x hx, conjTranspose_mul, transpose_mul]
  contMDiffOn_coord i j a b :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp_contMDiffOn (C.contMDiffOn_coord i j a b)
  form i x :=
    { toFun := fun v => (C.form i x v)ᴴᵀ
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp }
  conjTranspose_form i x hx v := by
    show ((C.form i x v)ᴴᵀ)ᴴ = -(C.form i x v)ᴴᵀ
    rw [show ((C.form i x v)ᴴᵀ)ᴴ = (C.form i x v)ᵀ by ext; simp, C.conjTranspose_form i x hx v,
      transpose_neg, neg_neg]
  contMDiffAt_form i x hx V hV a b :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.contMDiffAt.comp x (C.contMDiffAt_form i x hx V hV a b)
  form_coordChange i j x hx v a b := by
    have hd : ∀ r s, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (fun y => C.coord i j y r s) x := fun r s =>
      ((C.contMDiffOn_coord i j r s).contMDiffAt (((U.isOpen_baseSet i).inter
        (U.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
    have key : (matrixDeriv (𝓡 n) (fun y => (C.coord i j y)ᴴ) x v)ᵀ +
        (C.form i x v)ᴴᵀ * (C.coord i j x)ᴴᵀ = (C.coord i j x)ᴴᵀ * (C.form j x v)ᴴᵀ := by
      have h : matrixDeriv (𝓡 n) (C.coord i j) x v + C.form i x v * C.coord i j x =
          C.coord i j x * C.form j x v := Matrix.ext fun r s => C.form_coordChange i j x hx v r s
      rw [matrixDeriv_conjTranspose hd, ← transpose_mul, ← conjTranspose_mul, ← transpose_add,
        ← conjTranspose_add, h, conjTranspose_mul, transpose_mul]
    exact congrFun (congrFun key a) b

end UnitaryConnection

namespace DiracBundle

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- A Dirac bundle tensored with a bundle with connection. -/
def twist (B : DiracBundle g U κ) (C : UnitaryConnection n U ν) : DiracBundle g U (κ × ν) where
  coord i j x := B.coord i j x ⊗ₖ C.coord i j x
  coord_mem_unitaryGroup i j x hx :=
    kronecker_mem_unitary (B.coord_mem_unitaryGroup i j x hx) (C.coord_mem_unitaryGroup i j x hx)
  coord_mul i j k x hx := by
    rw [← mul_kronecker_mul, B.coord_mul i j k x hx, C.coord_mul i j k x hx]
  contMDiffOn_coord i j a b :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn
      ((B.contMDiffOn_coord i j a.1 b.1).prodMk_space (C.contMDiffOn_coord i j a.2 b.2))
  form i x :=
    { toFun := fun v => B.form i x v ⊗ₖ (1 : Matrix ν ν ℂ) + (1 : Matrix κ κ ℂ) ⊗ₖ C.form i x v
      map_add' := fun v w => by
        rw [map_add, map_add, add_kronecker, kronecker_add]; abel
      map_smul' := fun c v => by
        rw [map_smul, map_smul, smul_kronecker, kronecker_smul, RingHom.id_apply, smul_add] }
  conjTranspose_form i x hx v := by
    show (B.form i x v ⊗ₖ (1 : Matrix ν ν ℂ) + (1 : Matrix κ κ ℂ) ⊗ₖ C.form i x v)ᴴ = -_
    rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
      B.conjTranspose_form i x hx v, C.conjTranspose_form i x hx v, conjTranspose_one,
      conjTranspose_one, ← neg_one_smul ℂ (B.form i x v), smul_kronecker,
      ← neg_one_smul ℂ (C.form i x v), kronecker_smul, ← smul_add, neg_one_smul]
    rfl
  contMDiffAt_form i x hx V hV a b :=
    (((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp x
        ((B.contMDiffAt_form i x hx V hV a.1 b.1).prodMk_space contMDiffAt_const)).add
      (((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp x
        (contMDiffAt_const.prodMk_space (C.contMDiffAt_form i x hx V hV a.2 b.2)))
  form_coordChange i j x hx v a b := by
    have hW := ((U.isOpen_baseSet i).inter (U.isOpen_baseSet j)).mem_nhds hx
    have hB : matrixDeriv (𝓡 n) (B.coord i j) x v + B.form i x v * B.coord i j x =
        B.coord i j x * B.form j x v := Matrix.ext fun r s => B.form_coordChange i j x hx v r s
    have hC : matrixDeriv (𝓡 n) (C.coord i j) x v + C.form i x v * C.coord i j x =
        C.coord i j x * C.form j x v := Matrix.ext fun r s => C.form_coordChange i j x hx v r s
    have key : matrixDeriv (𝓡 n) (fun y => B.coord i j y ⊗ₖ C.coord i j y) x v +
        (B.form i x v ⊗ₖ (1 : Matrix ν ν ℂ) + (1 : Matrix κ κ ℂ) ⊗ₖ C.form i x v) *
          (B.coord i j x ⊗ₖ C.coord i j x) =
        (B.coord i j x ⊗ₖ C.coord i j x) *
          (B.form j x v ⊗ₖ (1 : Matrix ν ν ℂ) + (1 : Matrix κ κ ℂ) ⊗ₖ C.form j x v) := by
      rw [matrixDeriv_kronecker
        (fun r s => ((B.contMDiffOn_coord i j r s).contMDiffAt hW).mdifferentiableAt (by simp))
        (fun r s => ((C.contMDiffOn_coord i j r s).contMDiffAt hW).mdifferentiableAt (by simp)),
        Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one, ← hB, ← hC, add_kronecker, kronecker_add]
      abel
    exact congrFun (congrFun key a) b
  clifford i x :=
    { toFun := fun v => B.clifford i x v ⊗ₖ (1 : Matrix ν ν ℂ)
      map_add' := fun v w => by rw [map_add, add_kronecker]
      map_smul' := fun c v => by rw [map_smul, smul_kronecker, RingHom.id_apply] }
  clifford_coordChange i j x hx v := by
    show (B.clifford i x v ⊗ₖ (1 : Matrix ν ν ℂ)) * (B.coord i j x ⊗ₖ C.coord i j x) =
      (B.coord i j x ⊗ₖ C.coord i j x) * (B.clifford j x v ⊗ₖ 1)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, B.clifford_coordChange i j x hx v,
      Matrix.one_mul, Matrix.mul_one]
  conjTranspose_clifford i x hx v := by
    show (B.clifford i x v ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ = -_
    rw [conjTranspose_kronecker, B.conjTranspose_clifford i x hx v, conjTranspose_one,
      ← neg_one_smul ℂ (B.clifford i x v), smul_kronecker, neg_one_smul]
    rfl
  clifford_mul_self i x hx v := by
    show (B.clifford i x v ⊗ₖ (1 : Matrix ν ν ℂ)) * (B.clifford i x v ⊗ₖ 1) = _
    rw [← mul_kronecker_mul, B.clifford_mul_self i x hx v, Matrix.one_mul, ← neg_one_smul ℂ,
      smul_kronecker, smul_kronecker, one_kronecker_one, neg_one_smul]
  contMDiffAt_clifford i x hx Y hY a b :=
    ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp x
      ((B.contMDiffAt_clifford i x hx Y hY a.1 b.1).prodMk_space contMDiffAt_const)
  parallel i x hx Y hY v a b := by
    have hd : ∀ r s, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (fun y => B.clifford i y (Y y) r s) x :=
      fun r s => (B.contMDiffAt_clifford i x hx Y hY r s).mdifferentiableAt (by simp)
    have hB : matrixDeriv (𝓡 n) (fun y => B.clifford i y (Y y)) x v +
        (B.form i x v * B.clifford i x (Y x) - B.clifford i x (Y x) * B.form i x v) =
        B.clifford i x (leviCivita g Y x v) :=
      Matrix.ext fun r s => B.parallel i x hx Y hY v r s
    have key : matrixDeriv (𝓡 n) (fun y => B.clifford i y (Y y) ⊗ₖ (1 : Matrix ν ν ℂ)) x v +
        ((B.form i x v ⊗ₖ (1 : Matrix ν ν ℂ) + (1 : Matrix κ κ ℂ) ⊗ₖ C.form i x v) *
            (B.clifford i x (Y x) ⊗ₖ 1) -
          (B.clifford i x (Y x) ⊗ₖ 1) *
            (B.form i x v ⊗ₖ (1 : Matrix ν ν ℂ) + (1 : Matrix κ κ ℂ) ⊗ₖ C.form i x v)) =
        B.clifford i x (leviCivita g Y x v) ⊗ₖ 1 := by
      rw [matrixDeriv_kronecker hd (Q := fun _ => (1 : Matrix ν ν ℂ))
          (fun _ _ => mdifferentiableAt_const), matrixDeriv_const, ← hB, Matrix.add_mul,
        Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.one_mul, add_kronecker, sub_eq_add_neg (B.form i x v * _), add_kronecker,
        ← neg_one_smul ℂ (B.clifford i x (Y x) * B.form i x v), smul_kronecker, neg_one_smul,
        kronecker_zero]
      abel
    exact congrFun (congrFun key a) b

/-- A grading of a Dirac bundle. -/
structure IsGrading (B : DiracBundle g U κ) (ε : Matrix κ κ ℂ) : Prop where
  /-- It is self-adjoint. -/
  conjTranspose_eq : εᴴ = ε
  /-- It is an involution. -/
  mul_self : ε * ε = 1
  /-- It does not depend on the frame. -/
  commute_coord : ∀ i j, ∀ x ∈ U.baseSet i ∩ U.baseSet j, Commute ε (B.coord i j x)
  /-- It is parallel. -/
  commute_form : ∀ i, ∀ x ∈ U.baseSet i, ∀ v, Commute ε (B.form i x v)
  /-- Clifford multiplication exchanges its eigenspaces. -/
  anticommute_clifford : ∀ i, ∀ x ∈ U.baseSet i, ∀ v,
    ε * B.clifford i x v = -(B.clifford i x v * ε)

/-- A grading passes to the twisted bundle. -/
theorem IsGrading.twist {B : DiracBundle g U κ} {ε : Matrix κ κ ℂ} (h : B.IsGrading ε)
    (C : UnitaryConnection n U ν) : (B.twist C).IsGrading (ε ⊗ₖ 1) where
  conjTranspose_eq := by rw [conjTranspose_kronecker, h.conjTranspose_eq, conjTranspose_one]
  mul_self := by rw [← mul_kronecker_mul, h.mul_self, Matrix.one_mul, one_kronecker_one]
  commute_coord i j x hx := by
    show (ε ⊗ₖ (1 : Matrix ν ν ℂ)) * (B.coord i j x ⊗ₖ C.coord i j x) =
      (B.coord i j x ⊗ₖ C.coord i j x) * (ε ⊗ₖ (1 : Matrix ν ν ℂ))
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, (h.commute_coord i j x hx).eq, Matrix.one_mul,
      Matrix.mul_one]
  commute_form i x hx v := by
    show (ε ⊗ₖ (1 : Matrix ν ν ℂ)) * (B.form i x v ⊗ₖ 1 + 1 ⊗ₖ C.form i x v) =
      (B.form i x v ⊗ₖ 1 + 1 ⊗ₖ C.form i x v) * (ε ⊗ₖ (1 : Matrix ν ν ℂ))
    simp only [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, (h.commute_form i x hx v).eq,
      Matrix.one_mul, Matrix.mul_one]
  anticommute_clifford i x hx v := by
    show (ε ⊗ₖ (1 : Matrix ν ν ℂ)) * (B.clifford i x v ⊗ₖ 1) =
      -((B.clifford i x v ⊗ₖ 1) * (ε ⊗ₖ (1 : Matrix ν ν ℂ)))
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.anticommute_clifford i x hx v,
      ← neg_one_smul ℂ (B.clifford i x v * ε), smul_kronecker, neg_one_smul]

end DiracBundle

end Manifold
