/-
Smoothness and `∂̄` of maps with values in spaces of covariant tensors.
-/
import Canon.Lemmas.RozanskyWitten.Bivector
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Maps into spaces of covariant tensors

* Covariant tensors on coordinate space form a finite dimensional space, and a map into it is
  smooth when its values on tuples of basis vectors are.
* `Manifold.dbarAt_clm`, `Manifold.dbarAt_param`: `∂̄` through linear maps and through maps
  holomorphic in a parameter and affine in the variable.
-/

open scoped ContDiff Topology
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {z : E} {f : E → V}

/-- `∂̄` commutes with complex linear maps. -/
theorem dbarAt_clm (L : V →L[ℂ] W) (hf : DifferentiableAt ℝ f z) (u : E) :
    dbarAt (fun y => L (f y)) z u = L (dbarAt f z u) := by
  rw [dbarAt_comp_left L.differentiableAt hf, L.fderiv]

/-- `∂` commutes with complex linear maps. -/
theorem dholAt_clm (L : V →L[ℂ] W) (hf : DifferentiableAt ℝ f z) (u : E) :
    dholAt (fun y => L (f y)) z u = L (dholAt f z u) := by
  rw [dholAt_comp_left L.differentiableAt hf, L.fderiv]

/-- `∂̄` of `y ↦ Ψ (y, f y)` for `Ψ` holomorphic and affine in the second variable. -/
theorem dbarAt_param {Ψ : E × V → W} (L : V →L[ℂ] W) (hΨ : DifferentiableAt ℂ Ψ (z, f z))
    (hL : ∀ c, Ψ (z, c) = Ψ (z, 0) + L c) (hf : DifferentiableAt ℝ f z) (u : E) :
    dbarAt (fun y => Ψ (y, f y)) z u = L (dbarAt f z u) := by
  have hid : DifferentiableAt ℂ (fun y : E => y) z := differentiableAt_fun_id
  have h1 := dbarAt_comp_left (f := fun y => (y, f y)) hΨ ((hid.restrictScalars ℝ).prodMk hf) u
  rw [dbarAt_prodMk (hid.restrictScalars ℝ) hf, dbarAt_eq_zero hid] at h1
  refine h1.trans ?_
  have h2 : HasFDerivAt (fun c => Ψ (z, c))
      ((fderiv ℂ Ψ (z, f z)).comp (ContinuousLinearMap.inr ℂ E V)) (f z) :=
    hΨ.hasFDerivAt.comp (f z) (hasFDerivAt_prodMk_right z (f z))
  have h3 : HasFDerivAt (fun c => Ψ (z, c)) L (f z) := by
    rw [show (fun c => Ψ (z, c)) = fun c => Ψ (z, 0) + L c from funext hL]
    exact L.hasFDerivAt.const_add _
  simpa using DFunLike.congr_fun (h2.unique h3) (dbarAt f z u)

/-- The conjugate linear derivative of a smooth map is smooth. -/
theorem contDiffOn_dbarAt {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun y => dbarAt f y) s := by
  have h := hf.fderiv_of_isOpen (m := ∞) hs (by simp)
  show ContDiffOn ℝ ∞ (fun y => (2 : ℂ)⁻¹ • (fderiv ℝ f y + Complex.I • (fderiv ℝ f y).comp
    ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ))) s
  exact (h.add ((h.clm_comp contDiffOn_const).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)

end Manifold

namespace RozanskyWitten

variable {m r : ℕ}

/-- The values of a tensor on the tuples of basis vectors. -/
def tensorValues (m r : ℕ) :
    CovariantTensor (EuclideanSpace ℂ (Fin m)) r →L[ℂ] ((Fin r → Fin m) → ℂ) :=
  ContinuousLinearMap.pi fun l =>
    ContinuousMultilinearMap.apply ℂ (fun _ : Fin r => EuclideanSpace ℂ (Fin m)) ℂ
      fun q => EuclideanSpace.single (l q) (1 : ℂ)

theorem tensor_ext {s t : CovariantTensor (EuclideanSpace ℂ (Fin m)) r}
    (h : ∀ l : Fin r → Fin m, s (fun q => EuclideanSpace.single (l q) 1) =
      t fun q => EuclideanSpace.single (l q) 1) : s = t := by
  refine ContinuousMultilinearMap.toMultilinearMap_injective ?_
  refine Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin m) ℂ).toBasis)
    fun l => ?_
  simpa using h l

theorem tensorValues_injective : Function.Injective (tensorValues m r) := fun _ _ h =>
  tensor_ext fun l => congrFun h l

instance finiteDimensional_covariantTensor :
    FiniteDimensional ℂ (CovariantTensor (EuclideanSpace ℂ (Fin m)) r) :=
  Module.Finite.of_injective (tensorValues m r).toLinearMap tensorValues_injective

theorem exists_tensorValues_leftInverse :
    ∃ L : ((Fin r → Fin m) → ℂ) →L[ℂ] CovariantTensor (EuclideanSpace ℂ (Fin m)) r,
      ∀ t, L (tensorValues m r t) = t := by
  obtain ⟨L, hL⟩ := (tensorValues m r).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 tensorValues_injective)
  exact ⟨LinearMap.toContinuousLinearMap L, fun t => DFunLike.congr_fun hL t⟩

/-- A map into tensors is smooth when its values on basis vectors are. -/
theorem contDiffOn_tensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {n : WithTop ℕ∞} {F : E → CovariantTensor (EuclideanSpace ℂ (Fin m)) r}
    (h : ∀ l : Fin r → Fin m,
      ContDiffOn ℝ n (fun y => F y fun q => EuclideanSpace.single (l q) 1) s) :
    ContDiffOn ℝ n F s := by
  obtain ⟨L, hL⟩ := exists_tensorValues_leftInverse (m := m) (r := r)
  refine ((L.restrictScalars ℝ).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun l => h l : ContDiffOn ℝ n (fun y => tensorValues m r (F y)) s)).congr
      fun y _ => ?_
  exact (hL (F y)).symm

end RozanskyWitten

end
