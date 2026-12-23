/-
A representation of the algebra of a loop on two copies of the reflection algebra.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionOperators

/-!
# The representation of a loop on `REA ⊗ REA`

Let `A` act by left multiplication on the first factor and let `D` be `Ψ⁻ D Ψₐ⁻¹`, the middle
matrix acting on the second factor and the operators on the first, `Ψₐ` that of
`A ↦ R A R₂₁`.  These satisfy the equations of a loop, and at `1 ⊗ y` the matrix `D` multiplies
`y` on the left.

* `QuantumGroup.QuiverFrobenius.isLoopPair_loopRep`: the equations.
* `QuantumGroup.QuiverFrobenius.loopRepLeft`, `loopRepRight`: the two copies of the reflection
  algebra in the representation.
* `QuantumGroup.QuiverFrobenius.loopRep_apply_one`: the value at `1 ⊗ 1`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix TensorProduct
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] (q : kˣ) (N : ℕ)

/-- Operators on the first factor. -/
def loopOpLeft : Module.End k (ReflectionAlgebra q N) →ₐ[k]
    Module.End k (ReflectionAlgebra q N ⊗[k] ReflectionAlgebra q N) :=
  Module.End.rTensorAlgHom k (ReflectionAlgebra q N) (ReflectionAlgebra q N)

/-- Left multiplications on the second factor. -/
def loopOpRight : ReflectionAlgebra q N →ₐ[k]
    Module.End k (ReflectionAlgebra q N ⊗[k] ReflectionAlgebra q N) :=
  (Module.End.lTensorAlgHom k (ReflectionAlgebra q N) (ReflectionAlgebra q N)).comp
    (Algebra.lmul k _)

/-- Left multiplications on the first factor. -/
def loopRepLeft : ReflectionAlgebra q N →ₐ[k]
    Module.End k (ReflectionAlgebra q N ⊗[k] ReflectionAlgebra q N) :=
  (loopOpLeft q N).comp (Algebra.lmul k _)

/-- The matrix `A` of the representation. -/
def loopMatA : Matrix (Fin N) (Fin N)
    (Module.End k (ReflectionAlgebra q N ⊗[k] ReflectionAlgebra q N)) :=
  (reflGen q N).map (loopRepLeft q N)

/-- The matrix `D` of the representation. -/
def loopMatD : Matrix (Fin N) (Fin N)
    (Module.End k (ReflectionAlgebra q N ⊗[k] ReflectionAlgebra q N)) :=
  (reflPsi q N false false (Or.inl rfl)).map (loopOpLeft q N) *
    (reflGen q N).map (loopOpRight q N) *
      (reflPsiInv q N true false (Or.inr rfl)).map (loopOpLeft q N)

/-- The inverse of the matrix `D` of the representation. -/
def loopMatDInv : Matrix (Fin N) (Fin N)
    (Module.End k (ReflectionAlgebra q N ⊗[k] ReflectionAlgebra q N)) :=
  (reflPsi q N true false (Or.inr rfl)).map (loopOpLeft q N) *
    (reflInv q N).map (loopOpRight q N) *
      (reflPsiInv q N false false (Or.inl rfl)).map (loopOpLeft q N)

variable {q N}

/-- An endomorphism of the left factor acts on elementary tensors through that factor. -/
theorem loopOpLeft_tmul (f : Module.End k (ReflectionAlgebra q N)) (x y : ReflectionAlgebra q N) :
    loopOpLeft q N f (x ⊗ₜ y) = f x ⊗ₜ y := rfl

/-- An element of the right factor multiplies elementary tensors on the right leg. -/
theorem loopOpRight_tmul (r x y : ReflectionAlgebra q N) :
    loopOpRight q N r (x ⊗ₜ y) = x ⊗ₜ (r * y) := rfl

/-- The left representation multiplies elementary tensors on the left leg. -/
theorem loopRepLeft_tmul (r x y : ReflectionAlgebra q N) :
    loopRepLeft q N r (x ⊗ₜ y) = (r * x) ⊗ₜ y := rfl

/-- Operators on different factors commute. -/
theorem commute_loopOpRight_loopOpLeft (r : ReflectionAlgebra q N)
    (f : Module.End k (ReflectionAlgebra q N)) :
    Commute (loopOpRight q N r) (loopOpLeft q N f) :=
  TensorProduct.ext' fun _ _ => rfl

/-- The matrix of the loop operators times its candidate inverse is the identity. -/
theorem loopMatD_mul_inv : loopMatD q N * loopMatDInv q N = 1 := by
  simp only [loopMatD, loopMatDInv, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((reflPsiInv q N true false _).map _), ← Matrix.map_mul,
    reflPsiInv_mul, map_one_matrix, Matrix.one_mul,
    ← Matrix.mul_assoc ((reflGen q N).map _), (reflGen_map_mul (loopOpRight q N)).1,
    Matrix.one_mul, ← Matrix.map_mul, reflPsi_mul_inv, map_one_matrix]

/-- The candidate inverse times the matrix of the loop operators is the identity. -/
theorem loopMatDInv_mul : loopMatDInv q N * loopMatD q N = 1 := by
  simp only [loopMatD, loopMatDInv, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((reflPsiInv q N false false _).map _), ← Matrix.map_mul,
    reflPsiInv_mul, map_one_matrix, Matrix.one_mul,
    ← Matrix.mul_assoc ((reflInv q N).map _), (reflGen_map_mul (loopOpRight q N)).2,
    Matrix.one_mul, ← Matrix.map_mul, reflPsi_mul_inv, map_one_matrix]

/-- The operators cross the matrix `A` of the representation. -/
theorem loopOpLeft_cross (σ τ : Bool) (h : σ = τ ∨ σ = true) :
    legOne ((reflPsi q N σ τ h).map (loopOpLeft q N)) N * legTwo N (loopMatA q N) =
      (crossR q⁻¹ N σ).map (algebraMap k _) * legTwo N (loopMatA q N) *
        (crossR q N τ).map (algebraMap k _) *
          legOne ((reflPsi q N σ τ h).map (loopOpLeft q N)) N := by
  have e := congrArg (fun X => X.map (loopOpLeft q N)) (reflPsi_cross (q := q) (N := N) σ τ h)
  simp only [Matrix.map_mul, map_kronecker, map_one_matrix, Matrix.map_map] at e
  exact e

/-- **The representation satisfies the equations of a loop.** -/
theorem isLoopPair_loopRep : IsLoopPair q (loopMatA q N) (loopMatD q N) := by
  set S := (reflPsi q N false false (Or.inl rfl)).map (loopOpLeft q N)
  set T := (reflPsi q N true false (Or.inr rfl)).map (loopOpLeft q N)
  set T' := (reflPsiInv q N true false (Or.inr rfl)).map (loopOpLeft q N)
  set D₀ := (reflGen q N).map (loopOpRight q N)
  set A := loopMatA q N
  have comm : ∀ (U : Matrix (Fin N) (Fin N) (Module.End k (ReflectionAlgebra q N))) i j a b,
      Commute (D₀ i j) ((U.map (loopOpLeft q N)) a b) :=
    fun _ _ _ _ _ => commute_loopOpRight_loopOpLeft _ _
  have hS := (exch_reflPsi (q := q) (N := N) (σ₁ := false) (τ₁ := false) (σ₂ := false)
    (τ₂ := false) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).map (loopOpLeft q N)
  have hT := (exch_reflPsi (q := q) (N := N) (σ₁ := true) (τ₁ := false) (σ₂ := true)
    (τ₂ := false) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)).map (loopOpLeft q N)
  have hm := (exch_reflPsi (q := q) (N := N) (σ₁ := true) (τ₁ := false) (σ₂ := false)
    (τ₂ := false) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)).map (loopOpLeft q N)
  refine ⟨(isReflection_reflGen q).1.map q _,
    reflection_gauge ((isReflection_reflGen q).1.map q _) hS hm hT.inv (comm _) (comm _) (comm _)
      (comm _), ?_⟩
  have hS₂ : legOne S N * legTwo N A =
      (rMat21 q⁻¹ N : Matrix _ _ _) * legTwo N A * rMat21 q N * legOne S N :=
    loopOpLeft_cross false false (Or.inl rfl)
  have hT₂ : legOne T N * legTwo N A =
      (rMat q⁻¹⁻¹ N : Matrix _ _ _) * legTwo N A * rMat21 q N * legOne T N :=
    loopOpLeft_cross true false (Or.inr rfl)
  rw [inv_inv] at hT₂
  have hTT : T * T' = 1 := hT.t_mul
  have hT'T : T' * T = 1 := hT.t'_mul
  have hT₂' : legOne T' N * rMat q N * legTwo N A = legTwo N A * legOne T' N * rMat21 q⁻¹ N := by
    calc legOne T' N * rMat q N * legTwo N A
        = legOne T' N * (rMat q N * legTwo N A * rMat21 q N * legOne T N) * legOne T' N *
            rMat21 q⁻¹ N := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (legOne T N), kronecker_one_mul, hTT, one_kronecker_one,
            Matrix.one_mul, rMat21_mul_inv, Matrix.mul_one]
      _ = legTwo N A * legOne T' N * rMat21 q⁻¹ N := by
          rw [← hT₂, ← Matrix.mul_assoc, kronecker_one_mul, hT'T, one_kronecker_one,
            Matrix.one_mul]
  show rMat21 q N * legOne (S * D₀ * T') N * rMat q N * legTwo N A =
    legTwo N A * rMat21 q N * legOne (S * D₀ * T') N * rMat21 q⁻¹ N
  simp only [legOne, legTwo, ← kronecker_one_mul, Matrix.mul_assoc] at hS₂ hT₂' ⊢
  rw [hT₂', ← reassoc (leg_comm D₀ A fun i j a b =>
      commute_loopOpRight_loopOpLeft (reflGen q N i j) _), reassoc hS₂]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rMat21 q N : Matrix _ _ _) (rMat21 q⁻¹ N), rMat21_mul_inv,
    Matrix.one_mul]

/-- The copy of the reflection algebra given by `D`. -/
def loopRepRight : ReflectionAlgebra q N →ₐ[k]
    Module.End k (ReflectionAlgebra q N ⊗[k] ReflectionAlgebra q N) :=
  reflectionLift (loopMatD q N) (loopMatDInv q N) isLoopPair_loopRep.dd loopMatD_mul_inv
    loopMatDInv_mul

/-- The right representation sends the reflection generators to the loop matrix. -/
theorem reflGen_map_loopRepRight :
    (reflGen q N).map (loopRepRight (q := q) (N := N)) = loopMatD q N :=
  Matrix.ext fun i j => reflectionLift_gen _ _ _ i j

/-- Gauged left multiplications on the second factor at `1 ⊗ y`. -/
theorem loopGauge_apply_one (σ τ σ' τ' : Bool) (h : σ = τ ∨ σ = true) (h' : σ' = τ' ∨ σ' = true)
    (W : Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)) (i j : Fin N)
    (y : ReflectionAlgebra q N) :
    ((reflPsi q N σ τ h).map (loopOpLeft q N) * W.map (loopOpRight q N) *
      (reflPsiInv q N σ' τ' h').map (loopOpLeft q N)) i j (1 ⊗ₜ y) = 1 ⊗ₜ (W i j * y) := by
  have hS : ∀ a, reflPsi q N σ τ h i a 1 = if i = a then 1 else 0 := fun a => by
    rw [reflPsi, entryOp_apply_one, Matrix.one_apply]
  have hS' : ∀ b, reflPsiInv q N σ' τ' h' b j 1 = if b = j then 1 else 0 := fun b => by
    rw [reflPsiInv, entryOpT_apply_one, Matrix.one_apply]
  simp only [Matrix.mul_apply, LinearMap.sum_apply, Finset.sum_mul, Module.End.mul_apply,
    Matrix.map_apply, loopOpLeft_tmul, hS', loopOpRight_tmul]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single i (fun a _ ha => by simp [hS, Ne.symm ha]) (by simp)]
  simp [hS]

/-- `D` acts on `1 ⊗ y` by left multiplication. -/
theorem loopRepRight_apply (r y : ReflectionAlgebra q N) :
    loopRepRight r (1 ⊗ₜ y) = (1 : ReflectionAlgebra q N) ⊗ₜ[k] (r * y) := by
  revert y
  refine reflection_induction (S :=
    { carrier := {r | ∀ y, loopRepRight r (1 ⊗ₜ y) = (1 : ReflectionAlgebra q N) ⊗ₜ[k] (r * y)}
      mul_mem' := fun {r s} hr hs y => by
        rw [map_mul, Module.End.mul_apply, hs, hr, mul_assoc]
      add_mem' := fun {r s} hr hs y => by
        rw [map_add, LinearMap.add_apply, hr, hs, ← tmul_add, add_mul]
      algebraMap_mem' := fun t y => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply, ← Algebra.smul_def, tmul_smul] })
    (fun i j y => ?_) (fun i j y => ?_) r
  · rw [loopRepRight, reflectionLift_gen]
    exact loopGauge_apply_one _ _ _ _ _ _ _ i j y
  · rw [loopRepRight, reflectionLift_inv]
    exact loopGauge_apply_one _ _ _ _ _ _ _ i j y

/-- The value of the representation at `1 ⊗ 1`. -/
theorem loopRep_apply_one (r s : ReflectionAlgebra q N) :
    (loopRepLeft q N r * loopRepRight s) (1 ⊗ₜ 1) = r ⊗ₜ[k] s := by
  rw [Module.End.mul_apply, loopRepRight_apply, loopRepLeft_tmul, mul_one, mul_one]

end QuantumGroup.QuiverFrobenius
