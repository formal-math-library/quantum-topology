import Canon.AlgebraicGeometry.HodgeStructure.MumfordTate
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

noncomputable section

universe u v

open TensorProduct Module.Free LinearMap.GeneralLinearGroup
open LinearMap (GeneralLinearGroup)

namespace NT.Witnesses.AlgebraicGeometry.HodgeStructure.MumfordTate

section Scalar

variable (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The equations `x_{ij} = 0` (`i ≠ j`) and `x_{ii} - x_{jj} = 0` of the scalar matrices. -/
def scalarEquations : Set (MvPolynomial (ChooseBasisIndex k V × ChooseBasisIndex k V) k) :=
  {f | ∃ ij : ChooseBasisIndex k V × ChooseBasisIndex k V,
    (ij.1 ≠ ij.2 ∧ f = MvPolynomial.X ij) ∨
      f = MvPolynomial.X (ij.1, ij.1) - MvPolynomial.X (ij.2, ij.2)}

/-- A scalar matrix: diagonal with constant diagonal. -/
def IsScalarMatrix {ι R : Type*} [Zero R] (M : Matrix ι ι R) : Prop :=
  M.IsDiag ∧ ∀ i j, M i i = M j j

variable {k V}

theorem coord_eq_toMatrix (A : Type u) [CommRing A] [Algebra k A]
    (g : GeneralLinearGroup A (A ⊗[k] V)) (ij : ChooseBasisIndex k V × ChooseBasisIndex k V) :
    coord A g ij = LinearMap.toMatrix (Algebra.TensorProduct.basis A (chooseBasis k V))
      (Algebra.TensorProduct.basis A (chooseBasis k V)) (g : Module.End A (A ⊗[k] V)) ij.1 ij.2 :=
  (LinearMap.toMatrix_apply _ _ _ _ _).symm

theorem mem_scalar_iff (A : Type u) [CommRing A] [Algebra k A]
    (g : GeneralLinearGroup A (A ⊗[k] V)) :
    g ∈ zeroLocus V (scalarEquations k V) A ↔
      IsScalarMatrix (LinearMap.toMatrix (Algebra.TensorProduct.basis A (chooseBasis k V))
        (Algebra.TensorProduct.basis A (chooseBasis k V)) (g : Module.End A (A ⊗[k] V))) := by
  constructor
  · intro hg
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · have := hg _ ⟨(i, j), Or.inl ⟨hij, rfl⟩⟩
      rwa [MvPolynomial.aeval_X, coord_eq_toMatrix] at this
    · have := hg _ ⟨(i, j), Or.inr rfl⟩
      rwa [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_eq_zero, coord_eq_toMatrix,
        coord_eq_toMatrix] at this
  · rintro ⟨hd, hc⟩ f ⟨ij, (⟨hij, rfl⟩ | rfl)⟩
    · rw [MvPolynomial.aeval_X, coord_eq_toMatrix]
      exact hd hij
    · rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_eq_zero, coord_eq_toMatrix,
        coord_eq_toMatrix]
      exact hc _ _

theorem IsScalarMatrix.eq_diagonal {ι R : Type*} [DecidableEq ι] [Zero R] {M : Matrix ι ι R}
    (hM : IsScalarMatrix M) : M = Matrix.diagonal (Matrix.diag M) :=
  hM.1.diagonal_diag.symm

theorem isScalarMatrix_diagonal {ι R : Type*} [DecidableEq ι] [Zero R] (d : ι → R)
    (hd : ∀ i j, d i = d j) : IsScalarMatrix (Matrix.diagonal d) :=
  ⟨Matrix.isDiag_diagonal d, fun i j => by simp [hd i j]⟩

variable (k V) in
/-- The scalar torus `𝔾_m ⊆ GL(V)`: `H(A) = Aˣ · 1`. -/
def scalarSubgroup : LinearMap.GeneralLinearGroup.AlgebraicSubgroup k V where
  equations := scalarEquations k V
  one_mem A _ _ := (mem_scalar_iff A 1).2 (by
    rw [Units.val_one, LinearMap.toMatrix_one]
    exact ⟨Matrix.isDiag_one, fun i j => by simp⟩)
  mul_mem A _ _ g g' hg hg' := by
    rw [mem_scalar_iff] at hg hg' ⊢
    rw [Units.val_mul, LinearMap.toMatrix_mul, hg.eq_diagonal, hg'.eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact isScalarMatrix_diagonal _ fun i j => by simp [hg.2 i j, hg'.2 i j]
  inv_mem A _ _ g hg := by
    rw [mem_scalar_iff] at hg ⊢
    set b := Algebra.TensorProduct.basis A (chooseBasis k V)
    set M := LinearMap.toMatrix b b g.val
    set N := LinearMap.toMatrix b b (g⁻¹ : GeneralLinearGroup A (A ⊗[k] V)).val
    have h1 : N * Matrix.diagonal (Matrix.diag M) = 1 := by
      rw [← hg.eq_diagonal, ← LinearMap.toMatrix_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, LinearMap.toMatrix_one]
    have e : ∀ i j, N i j * M j j = (1 : Matrix _ _ A) i j := fun i j => by
      rw [← h1, Matrix.mul_diagonal]
      rfl
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · have e1 := e i j
      have e2 := e i i
      rw [Matrix.one_apply_ne hij, ← hg.2 i j] at e1
      rw [Matrix.one_apply_eq] at e2
      linear_combination (-N i j) * e2 + N i i * e1
    · have e1 := e i i
      have e2 := e j j
      rw [Matrix.one_apply_eq] at e1 e2
      rw [← hg.2 i j] at e2
      linear_combination N j j * e1 - N i i * e2

/-- `H(k)` for the scalar torus: `e ∈ H(k)` iff `e` is a scalar. -/
theorem mem_scalar_baseChange_iff [Nontrivial V] (e : V ≃ₗ[k] V) :
    ofLinearEquiv (e.baseChange k k V V) ∈ zeroLocus V (scalarEquations k V) k ↔
      ∃ c : k, ∀ v, e v = c • v := by
  rw [mem_scalar_iff]
  set b := Algebra.TensorProduct.basis k (chooseBasis k V)
  set g := (ofLinearEquiv (e.baseChange k k V V) : GeneralLinearGroup k (k ⊗[k] V))
  constructor
  · intro hM
    obtain ⟨i₀⟩ : Nonempty (ChooseBasisIndex k V) := inferInstance
    set M := LinearMap.toMatrix b b g.val
    refine ⟨M i₀ i₀, fun v => ?_⟩
    have hg : g.val = M i₀ i₀ • 1 := by
      apply (LinearMap.toMatrix b b).injective
      rw [map_smul, LinearMap.toMatrix_one]
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        exact hM.2 i i₀
      · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
        exact hM.1 hij
    have := congrArg (fun f : Module.End k (k ⊗[k] V) => TensorProduct.lid k V (f (1 ⊗ₜ v))) hg
    simpa [g] using this
  · rintro ⟨c, hc⟩
    have hg : g.val = c • 1 := by
      refine LinearMap.ext fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [g, hc, TensorProduct.tmul_smul]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hg, map_smul, LinearMap.toMatrix_one]
    exact ⟨Matrix.isDiag_one.smul c, fun i j => by simp⟩

end Scalar

/-- The scalar torus `𝔾_m ⊆ GL₂` over `ℚ`, the Mumford–Tate group of `ℚ(1) ⊕ ℚ(1)`. -/
def scalarTorusRatTwo : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ (Fin 2 → ℚ) :=
  scalarSubgroup ℚ (Fin 2 → ℚ)

/-- The `𝔾_m`-structure on `ℚ²` given by the identity — the class of isomorphisms
`ℚ² ≃ ℚ²` up to a nonzero scalar. -/
def scalarStructureRatTwo :
    LinearMap.GeneralLinearGroup.AlgebraicSubgroup.HStructure scalarTorusRatTwo (Fin 2 → ℚ) :=
  .ofIso scalarTorusRatTwo (LinearEquiv.refl ℚ (Fin 2 → ℚ))

theorem mem_scalarStructureRatTwo_iff (t : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) :
    t ∈ scalarStructureRatTwo.isos ↔ ∃ c : ℚ, ∀ v, t v = c • v :=
  mem_scalar_baseChange_iff (t.trans (LinearEquiv.refl ℚ _).symm)

/-- Non-degeneracy: the class contains `2 • id ≠ id`, so it is not one isomorphism. -/
theorem smul_two_mem_scalarStructureRatTwo :
    LinearEquiv.smulOfNeZero ℚ (Fin 2 → ℚ) 2 two_ne_zero ∈ scalarStructureRatTwo.isos :=
  (mem_scalarStructureRatTwo_iff _).2 ⟨2, fun _ => rfl⟩

/-- Non-degeneracy: the coordinate swap is not in the class, so it is not every isomorphism. -/
theorem swap_not_mem_scalarStructureRatTwo :
    LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap (0 : Fin 2) 1) ∉ scalarStructureRatTwo.isos := by
  rw [mem_scalarStructureRatTwo_iff]
  rintro ⟨c, hc⟩
  have h := congrFun (hc (Pi.single 0 1)) 1
  have h' := congrFun (hc (Pi.single 0 1)) 0
  simp [LinearEquiv.funCongrLeft_apply] at h h'

end NT.Witnesses.AlgebraicGeometry.HodgeStructure.MumfordTate
