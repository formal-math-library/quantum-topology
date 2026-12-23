import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-!
# Analytic families of linear maps

A family of linear maps between fixed spaces is analytic at a point when every coordinate of it
is. On finite-dimensional spaces such families are closed under composition and inversion and
have analytic traces.

## Main definitions

* `Canon.IsAnalyticFamily`

## Main results

* `Canon.IsAnalyticFamily.comp`
* `Canon.IsAnalyticFamily.inverse`
* `Canon.IsAnalyticFamily.analyticAt_trace`
-/

noncomputable section

open scoped Topology

namespace Canon

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {z : ℂ}

/-- A family of linear maps is analytic at `z` when all its coordinates are. -/
def IsAnalyticFamily (z : ℂ) (T : ℂ → A →ₗ[ℂ] B) : Prop :=
  ∀ (x : A) (ψ : B →ₗ[ℂ] ℂ), AnalyticAt ℂ (fun s => ψ (T s x)) z

theorem isAnalyticFamily_const (z : ℂ) (T : A →ₗ[ℂ] B) : IsAnalyticFamily z fun _ => T :=
  fun _ _ => analyticAt_const

/-- Any family is analytic at the zero vector. -/
theorem analyticAt_apply_zero (T : ℂ → A →ₗ[ℂ] B) (ψ : B →ₗ[ℂ] ℂ) :
    AnalyticAt ℂ (fun s => ψ (T s 0)) z := by
  simp only [map_zero]
  exact analyticAt_const

/-- The vectors at which a family is analytic are closed under sums. -/
theorem analyticAt_apply_add {T : ℂ → A →ₗ[ℂ] B} {ψ : B →ₗ[ℂ] ℂ} {x y : A}
    (hx : AnalyticAt ℂ (fun s => ψ (T s x)) z) (hy : AnalyticAt ℂ (fun s => ψ (T s y)) z) :
    AnalyticAt ℂ (fun s => ψ (T s (x + y))) z := by
  simp only [map_add]
  exact hx.add hy

theorem IsAnalyticFamily.congr {T T' : ℂ → A →ₗ[ℂ] B} (h : IsAnalyticFamily z T)
    (e : ∀ s, T s = T' s) : IsAnalyticFamily z T' := fun x ψ => by
  simpa only [← e] using h x ψ

theorem IsAnalyticFamily.smul {T : ℂ → A →ₗ[ℂ] B} (h : IsAnalyticFamily z T) {c : ℂ → ℂ}
    (hc : AnalyticAt ℂ c z) : IsAnalyticFamily z fun s => c s • T s := fun x ψ => by
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  exact hc.mul (h x ψ)

theorem IsAnalyticFamily.sum {ι : Type*} (S : Finset ι) {T : ι → ℂ → A →ₗ[ℂ] B}
    (h : ∀ i ∈ S, IsAnalyticFamily z (T i)) : IsAnalyticFamily z fun s => ∑ i ∈ S, T i s :=
  fun x ψ => by
    simp only [LinearMap.sum_apply, map_sum]
    exact S.analyticAt_fun_sum fun i hi => h i hi x ψ

/-- An analytic family may be checked on the vectors of a basis of the source. -/
theorem IsAnalyticFamily.of_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
    {T : ℂ → A →ₗ[ℂ] B} (h : ∀ i (ψ : B →ₗ[ℂ] ℂ), AnalyticAt ℂ (fun s => ψ (T s (b i))) z) :
    IsAnalyticFamily z T := fun x ψ => by
  have e : (fun s => ψ (T s x)) = fun s => ∑ i, b.repr x i * ψ (T s (b i)) := funext fun s =>
    (congrArg (fun v => ψ (T s v)) (b.sum_repr x).symm).trans
      (by simp only [map_sum, map_smul, smul_eq_mul])
  rw [e]
  exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (h i ψ)

theorem IsAnalyticFamily.comp [FiniteDimensional ℂ B] {S : ℂ → B →ₗ[ℂ] C} {T : ℂ → A →ₗ[ℂ] B}
    (hS : IsAnalyticFamily z S) (hT : IsAnalyticFamily z T) :
    IsAnalyticFamily z fun s => S s ∘ₗ T s := fun x ψ => by
  let b := Module.finBasis ℂ B
  have e : (fun s => ψ ((S s ∘ₗ T s) x)) = fun s => ∑ i, b.coord i (T s x) * ψ (S s (b i)) :=
    funext fun s => (congrArg (fun v => ψ (S s v)) (b.sum_repr (T s x)).symm).trans
      (by simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply])
  rw [e]
  exact Finset.univ.analyticAt_fun_sum fun i _ => (hT x _).mul (hS _ ψ)

/-- A family of inverses of an analytic family of bijections is analytic. -/
theorem IsAnalyticFamily.inverse [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {T : ℂ → A →ₗ[ℂ] B} {S : ℂ → B →ₗ[ℂ] A} (hT : IsAnalyticFamily z T)
    (hTS : ∀ s, T s ∘ₗ S s = LinearMap.id) (hST : ∀ s, S s ∘ₗ T s = LinearMap.id) :
    IsAnalyticFamily z S := by
  classical
  let b := Module.finBasis ℂ A
  let U : ℂ → A →ₗ[ℂ] A := fun s => S z ∘ₗ T s
  let U' : ℂ → A →ₗ[ℂ] A := fun s => S s ∘ₗ T z
  let M : ℂ → Matrix _ _ ℂ := fun s => LinearMap.toMatrix b b (U s)
  have hUU : ∀ s, LinearMap.toMatrix b b (U' s) * M s = 1 := fun s => by
    rw [← LinearMap.toMatrix_comp, show U' s ∘ₗ U s = LinearMap.id from LinearMap.ext fun x => by
      show S s (T z (S z (T s x))) = x
      rw [show T z (S z (T s x)) = T s x from LinearMap.congr_fun (hTS z) (T s x)]
      exact LinearMap.congr_fun (hST s) x, LinearMap.toMatrix_id]
  have hM : ∀ i j, AnalyticAt ℂ (fun s => M s i j) z := fun i j => by
    simp only [M, LinearMap.toMatrix_apply]
    exact (isAnalyticFamily_const z (S z)).comp hT (b j) (b.coord i)
  have hdet : ∀ N : ℂ → Matrix (Fin (Module.finrank ℂ A)) (Fin (Module.finrank ℂ A)) ℂ,
      (∀ i j, AnalyticAt ℂ (fun s => N s i j) z) → AnalyticAt ℂ (fun s => (N s).det) z :=
    fun N hN => by
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact Finset.univ.analyticAt_fun_sum fun p _ =>
        analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ => hN _ _)
  have hne : (M z).det ≠ 0 := fun h0 => by
    simpa [h0] using congrArg Matrix.det (hUU z)
  have hU' : IsAnalyticFamily z U' := IsAnalyticFamily.of_basis b fun j ψ => by
    have e : (fun s => ψ (U' s (b j))) =
        fun s => ∑ i, ((M s).det⁻¹ * (M s).adjugate i j) * ψ (b i) := funext fun s => by
      have hinv : LinearMap.toMatrix b b (U' s) = (M s).det⁻¹ • (M s).adjugate := by
        rw [← Matrix.inv_eq_left_inv (hUU s), Matrix.inv_def, Ring.inverse_eq_inv']
      conv_lhs => rw [← b.sum_repr (U' s (b j))]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show b.repr (U' s (b j)) i = LinearMap.toMatrix b b (U' s) i j from
        (LinearMap.toMatrix_apply b b _ i j).symm, hinv, Matrix.smul_apply, smul_eq_mul]
    rw [e]
    refine Finset.univ.analyticAt_fun_sum fun i _ => (((hdet M hM).inv hne).mul ?_).mul
      analyticAt_const
    simp only [Matrix.adjugate_apply]
    refine hdet _ fun k l => ?_
    by_cases h : k = j
    · simp only [h, Matrix.updateRow_self]
      exact analyticAt_const
    · simp only [Matrix.updateRow_ne h]
      exact hM k l
  exact (hU'.comp (isAnalyticFamily_const z (S z))).congr fun s => LinearMap.ext fun y => by
    show S s (T z (S z y)) = S s y
    rw [show T z (S z y) = y from LinearMap.congr_fun (hTS z) y]

theorem IsAnalyticFamily.analyticAt_trace [FiniteDimensional ℂ A] {T : ℂ → A →ₗ[ℂ] A}
    (hT : IsAnalyticFamily z T) : AnalyticAt ℂ (fun s => LinearMap.trace ℂ A (T s)) z := by
  classical
  let b := Module.finBasis ℂ A
  simp only [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  exact Finset.univ.analyticAt_fun_sum fun i _ => hT (b i) (b.coord i)

end Canon
