import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Instances.Matrix

/-!
# Continuous families of linear maps between varying spaces

A family of linear maps between spaces that vary with a parameter, each with a basis, is
continuous at a parameter when its coordinates in these bases are. Such families are closed under
composition, tensor products and inversion.

## Main definitions

* `Canon.IsContinuousFamily`

## Main results

* `Canon.IsContinuousFamily.comp`, `Canon.IsContinuousFamily.map`,
  `Canon.IsContinuousFamily.inverse`
-/

noncomputable section

open scoped Topology TensorProduct

namespace Canon

variable {A : Type*} [TopologicalSpace A] {a₀ : A} {ι κ ρ σ : Type*}
  {X Y Z W : A → Type*} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
  [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)] [∀ a, AddCommGroup (Z a)] [∀ a, Module ℂ (Z a)]
  [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
  {bX : ∀ a, Module.Basis ι ℂ (X a)} {bY : ∀ a, Module.Basis κ ℂ (Y a)}
  {bZ : ∀ a, Module.Basis ρ ℂ (Z a)} {bW : ∀ a, Module.Basis σ ℂ (W a)}

/-- A family of linear maps between spaces with bases is continuous at `a₀` when all its
coordinates are. -/
def IsContinuousFamily (a₀ : A) (bX : ∀ a, Module.Basis ι ℂ (X a))
    (bY : ∀ a, Module.Basis κ ℂ (Y a)) (T : ∀ a, X a →ₗ[ℂ] Y a) : Prop :=
  ∀ i j, ContinuousAt (fun a => (bY a).repr (T a (bX a i)) j) a₀

theorem IsContinuousFamily.congr {T T' : ∀ a, X a →ₗ[ℂ] Y a}
    (h : IsContinuousFamily a₀ bX bY T) (e : ∀ a i, T a (bX a i) = T' a (bX a i)) :
    IsContinuousFamily a₀ bX bY T' := fun i j => by
  simpa only [← e] using h i j

/-- Identities are continuous in any bases. -/
theorem isContinuousFamily_id : IsContinuousFamily a₀ bX bX fun _ => LinearMap.id := fun i j => by
  classical
  simpa only [LinearMap.id_apply, Module.Basis.repr_self, Finsupp.single_apply] using
    (continuousAt_const : ContinuousAt (fun _ : A => if i = j then (1 : ℂ) else 0) a₀)

/-- A family that maps basis vectors to basis vectors is continuous. -/
theorem isContinuousFamily_of_map_basis {T : ∀ a, X a →ₗ[ℂ] Y a} (f : ι → κ)
    (h : ∀ a i, T a (bX a i) = bY a (f i)) : IsContinuousFamily a₀ bX bY T := fun i j => by
  classical
  simpa only [h, Module.Basis.repr_self, Finsupp.single_apply] using
    (continuousAt_const : ContinuousAt (fun _ : A => if f i = j then (1 : ℂ) else 0) a₀)

theorem isContinuousFamily_zero : IsContinuousFamily a₀ bX bY fun _ => 0 := fun i j => by
  simpa only [LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] using
    continuousAt_const

theorem IsContinuousFamily.comp [Fintype κ] {T : ∀ a, X a →ₗ[ℂ] Y a} {S : ∀ a, Y a →ₗ[ℂ] Z a}
    (hS : IsContinuousFamily a₀ bY bZ S) (hT : IsContinuousFamily a₀ bX bY T) :
    IsContinuousFamily a₀ bX bZ fun a => S a ∘ₗ T a := fun i j => by
  have e : (fun a => (bZ a).repr ((S a ∘ₗ T a) (bX a i)) j) =
      fun a => ∑ k, (bY a).repr (T a (bX a i)) k * (bZ a).repr (S a (bY a k)) j := by
    funext a
    conv_lhs => rw [LinearMap.comp_apply, ← (bY a).sum_repr (T a (bX a i))]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [e]
  exact tendsto_finsetSum _ fun k _ => (hT i k).mul (hS k j)

theorem IsContinuousFamily.smul {T : ∀ a, X a →ₗ[ℂ] Y a} (h : IsContinuousFamily a₀ bX bY T)
    {c : A → ℂ} (hc : ContinuousAt c a₀) : IsContinuousFamily a₀ bX bY fun a => c a • T a :=
  fun i j => by
    simpa only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] using
      hc.fun_mul (h i j)

theorem IsContinuousFamily.sum {μ : Type*} (s : Finset μ) {T : μ → ∀ a, X a →ₗ[ℂ] Y a}
    (h : ∀ m ∈ s, IsContinuousFamily a₀ bX bY (T m)) :
    IsContinuousFamily a₀ bX bY fun a => ∑ m ∈ s, T m a := fun i j => by
  simp only [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply]
  exact tendsto_finsetSum s fun m hm => h m hm i j

/-- Tensor products of continuous families are continuous. -/
theorem IsContinuousFamily.map {T : ∀ a, X a →ₗ[ℂ] Z a} {S : ∀ a, Y a →ₗ[ℂ] W a}
    (hT : IsContinuousFamily a₀ bX bZ T) (hS : IsContinuousFamily a₀ bY bW S) :
    IsContinuousFamily a₀ (fun a => (bX a).tensorProduct (bY a))
      (fun a => (bZ a).tensorProduct (bW a)) fun a => TensorProduct.map (T a) (S a) :=
  fun ⟨i, j⟩ ⟨k, l⟩ => by
    simp only [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
    exact (hS j l).mul (hT i k)

/-- A family of inverses of a continuous family is continuous. -/
theorem IsContinuousFamily.inverse [Fintype ι] [Fintype κ] {T : ∀ a, X a →ₗ[ℂ] Y a}
    {S : ∀ a, Y a →ₗ[ℂ] X a} (h : IsContinuousFamily a₀ bX bY T)
    (hTS : ∀ a, T a ∘ₗ S a = LinearMap.id) (hST : ∀ a, S a ∘ₗ T a = LinearMap.id) :
    IsContinuousFamily a₀ bY bX S := by
  classical
  intro j i
  obtain ⟨e⟩ : Nonempty (κ ≃ ι) :=
    ⟨(bY a₀).indexEquiv ((bX a₀).map (LinearEquiv.ofLinearMap (T a₀) (S a₀) (hTS a₀) (hST a₀)))⟩
  let M : A → Matrix ι ι ℂ := fun a =>
    (LinearMap.toMatrix (bX a) (bY a) (T a)).submatrix e.symm id
  let N : A → Matrix ι ι ℂ := fun a =>
    (LinearMap.toMatrix (bY a) (bX a) (S a)).submatrix id e.symm
  have hNM : ∀ a, N a * M a = 1 := fun a => by
    show (LinearMap.toMatrix _ _ (S a)).submatrix id ⇑e.symm *
      (LinearMap.toMatrix _ _ (T a)).submatrix e.symm id = 1
    rw [Matrix.submatrix_mul_equiv, ← LinearMap.toMatrix_comp, hST, LinearMap.toMatrix_id,
      Matrix.submatrix_id_id]
  have hN : ∀ a, N a = (M a).det⁻¹ • (M a).adjugate := fun a => by
    rw [← Matrix.inv_eq_left_inv (hNM a), Matrix.inv_def, Ring.inverse_eq_inv']
  have hM : ContinuousAt M a₀ := by
    refine continuousAt_pi.2 fun k => continuousAt_pi.2 fun l => ?_
    show ContinuousAt (fun a => LinearMap.toMatrix (bX a) (bY a) (T a) (e.symm k) l) a₀
    simpa only [LinearMap.toMatrix_apply] using h l (e.symm k)
  have hne : (M a₀).det ≠ 0 := fun h0 => by
    simpa [h0] using congrArg Matrix.det (hNM a₀)
  have key : ContinuousAt (fun a => (M a).det⁻¹ * (M a).adjugate i (e j)) a₀ :=
    (((continuous_id.matrix_det).continuousAt.comp hM).inv₀ hne).mul
      (((continuous_id.matrix_adjugate).matrix_elem i (e j)).continuousAt.comp hM)
  refine key.congr (Filter.Eventually.of_forall fun a => ?_)
  have := congrFun (congrFun (hN a) i) (e j)
  simpa [N, LinearMap.toMatrix_apply] using this.symm

end Canon
