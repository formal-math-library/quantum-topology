/-
Matrices as real linear operators, scalar matrices, and smooth solutions of linear equations.
-/
import Canon.Lemmas.Riemannian.ChartMetric
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrices as operators of spinors

Spinor matrices act on Euclidean spaces over `ℂ`, regarded as real inner product spaces.

## Main definitions

* `Manifold.SpincFour.matrixOp`: the real algebra map from matrices to bounded operators.
* `Manifold.SpincFour.entriesOp`: the same as a bounded linear map on families of entries.

## Main results

* `Matrix.eq_smul_one_of_commute_anticommuting`: a two by two matrix that commutes with two
  anticommuting units is a scalar.
* `ContDiffAt.of_apply_eq`: the solution of a smoothly varying injective linear equation with
  smooth right hand side is smooth.
-/

open Matrix
open scoped ContDiff Topology

noncomputable section

namespace Matrix

/-- A two by two complex matrix that commutes with two anticommuting invertible matrices is a
scalar. -/
theorem eq_smul_one_of_commute_anticommuting {T X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsUnit X)
    (hY : IsUnit Y) (hXY : X * Y = -(Y * X)) (hTX : T * X = X * T) (hTY : T * Y = Y * T) :
    ∃ c : ℂ, T = c • 1 := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (toLin' T)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hTv : T *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  refine ⟨μ, ?_⟩
  set K : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker (toLin' (T - μ • 1)) with hK
  have hmem : ∀ w, w ∈ K ↔ T *ᵥ w = μ • w := fun w => by
    rw [hK, LinearMap.mem_ker, toLin'_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have hinv : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, T * Z = Z * T → ∀ w ∈ K, Z *ᵥ w ∈ K :=
    fun Z hZ w hw => by
      rw [hmem] at hw ⊢
      rw [mulVec_mulVec, hZ, ← mulVec_mulVec, hw, mulVec_smul]
  have hK2 : Module.finrank ℂ K = 2 := by
    have hpos : 0 < Module.finrank ℂ K := Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨v, (hmem v).2 hTv⟩, fun h => hv0 (congrArg Subtype.val h)⟩
    have hle : Module.finrank ℂ K ≤ 2 := (Submodule.finrank_le K).trans (by simp)
    by_contra h2
    have h1 : Module.finrank ℂ K = 1 := by omega
    have hline : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, T * Z = Z * T → ∃ a : ℂ, Z *ᵥ v = a • v :=
      fun Z hZ => by
        obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one h1 (x := ⟨v, (hmem v).2 hTv⟩)
          (fun h => hv0 (congrArg Subtype.val h)) ⟨Z *ᵥ v, hinv Z hZ v ((hmem v).2 hTv)⟩
        exact ⟨a, (congrArg Subtype.val ha).symm⟩
    obtain ⟨a, ha⟩ := hline X hTX
    obtain ⟨b, hb⟩ := hline Y hTY
    have ha0 : a ≠ 0 := fun h => hv0 (mulVec_injective_iff_isUnit.2 hX
      (by simp [ha, h]))
    have hb0 : b ≠ 0 := fun h => hv0 (mulVec_injective_iff_isUnit.2 hY
      (by simp [hb, h]))
    have h := congrArg (· *ᵥ v) hXY
    simp only [← mulVec_mulVec, neg_mulVec, ha, hb, mulVec_smul, smul_smul] at h
    rw [← neg_smul, mul_comm b a] at h
    exact mul_ne_zero ha0 hb0 (self_eq_neg.1 (smul_left_injective ℂ hv0 h.symm).symm)
  have htop : K = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [hK2])
  refine ext_iff_mulVec.2 fun w => ?_
  rw [smul_mulVec, one_mulVec]
  exact (hmem w).1 (htop ▸ Submodule.mem_top)

end Matrix

namespace Manifold.SpincFour

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex matrices as bounded real linear operators of the Euclidean space over `ℂ`. -/
def matrixOp : Matrix n n ℂ →ₐ[ℝ] (EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) where
  toFun A := (toEuclideanCLM (𝕜 := ℂ) A).restrictScalars ℝ
  map_one' := by rw [map_one]; rfl
  map_mul' A B := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' A B := by rw [map_add]; rfl
  commutes' r := by
    ext v : 1
    simp [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]

/-- The action of the operator of a matrix on coordinates. -/
theorem ofLp_matrixOp_apply (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    WithLp.ofLp (matrixOp A v) = A *ᵥ WithLp.ofLp v :=
  Matrix.ofLp_toEuclideanCLM A v

/-- Matrices are determined by their operators. -/
theorem matrixOp_injective : Function.Injective (matrixOp (n := n)) := fun _ _ h =>
  (toEuclideanCLM (𝕜 := ℂ)).injective (ContinuousLinearMap.ext fun v =>
    congrArg (fun L : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n => L v) h)

/-- A matrix whose adjoint is its negative gives an operator skew for the real inner product. -/
theorem inner_matrixOp_of_skew {A : Matrix n n ℂ} (hA : Aᴴ = -A) (u v : EuclideanSpace ℂ n) :
    inner ℝ (matrixOp A u) v = -inner ℝ u (matrixOp A v) := by
  have h : inner ℂ (matrixOp A u) v = -inner ℂ u (matrixOp A v) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_matrixOp_apply, star_mulVec, hA]
    rw [dotProduct_comm, ← dotProduct_mulVec, neg_mulVec, dotProduct_neg,
      dotProduct_comm (A *ᵥ _)]
  have hre : ∀ x y : EuclideanSpace ℂ n, inner ℝ x y = (inner ℂ x y).re := fun x y => by
    simp [PiLp.inner_apply, RCLike.inner_apply, Complex.inner, Complex.re_sum]
  rw [hre, hre, h, Complex.neg_re]

/-- The operator of a matrix as a bounded linear function of its entries. -/
def entriesOp : (n → n → ℂ) →L[ℝ] (EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) :=
  LinearMap.toContinuousLinearMap
    ((matrixOp (n := n)).toLinearMap ∘ₗ ((Matrix.ofLinearEquiv ℝ).toLinearMap))

/-- The operator of the entries is the operator of the matrix. -/
theorem entriesOp_apply (A : n → n → ℂ) : entriesOp A = matrixOp (Matrix.of A) := rfl

end Manifold.SpincFour

variable {E V V' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']

/-- The solution `s` of `L z (s z) = r z` is smooth at a point where `L` is injective. -/
theorem ContDiffAt.of_apply_eq {L : E → V →L[ℝ] V'} {r : E → V'} {s : E → V} {z₀ : E}
    {m : WithTop ℕ∞} (hL : ContDiffAt ℝ m L z₀) (hr : ContDiffAt ℝ m r z₀)
    (hinj : Function.Injective (L z₀)) (h : ∀ᶠ z in 𝓝 z₀, L z (s z) = r z) :
    ContDiffAt ℝ m s z₀ := by
  obtain ⟨P₀, hP₀⟩ := (L z₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let P : V' →L[ℝ] V := LinearMap.toContinuousLinearMap P₀
  let A : E → (V →L[ℝ] V) := fun z => P.comp (L z)
  have hA : ContDiffAt ℝ m A z₀ := contDiffAt_const.clm_comp hL
  have hA0 : A z₀ = 1 := ContinuousLinearMap.ext fun v =>
    congrArg (fun f : V →ₗ[ℝ] V => f v) hP₀
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hunit : ∀ᶠ z in 𝓝 z₀, IsUnit (A z) := by
    have : IsOpen {x : V →L[ℝ] V | IsUnit x} := Units.isOpen
    exact hA.continuousAt.eventually_mem (this.mem_nhds (by simp [hA0]))
  have hinv : ContDiffAt ℝ m (fun z => Ring.inverse (A z)) z₀ := by
    have h1 : ContDiffAt ℝ m Ring.inverse (A z₀) := by
      rw [hA0, ← Units.val_one]
      exact contDiffAt_ringInverse ℝ 1
    exact h1.comp z₀ hA
  refine (hinv.clm_apply ((P.contDiff.contDiffAt).comp z₀ hr)).congr_of_eventuallyEq ?_
  filter_upwards [hunit, h] with z hu hz
  have e : Ring.inverse (A z) * A z = 1 := Ring.inverse_mul_cancel _ hu
  have := congrArg (fun L : V →L[ℝ] V => L (s z)) e
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, A, hz] at this
  exact this.symm
