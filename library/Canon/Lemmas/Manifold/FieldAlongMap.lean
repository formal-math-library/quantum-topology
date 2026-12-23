/-
Smooth vector fields along maps.
-/
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Vector fields along maps

A vector field along a map `f` into a manifold is given by vectors `v x` in the tangent spaces at
the points `f x`.  Sums and multiples of smooth fields along `f` are smooth, and so are the images
of smooth vector fields under the derivative of `f`.

## Main results

* `Manifold.contMDiffAt_add_along`, `Manifold.contMDiffAt_smul_along`,
  `Manifold.contMDiffAt_sum_along`
* `Manifold.contMDiffOn_mfderiv_along`, `Manifold.contMDiffOn_mfderiv_apply`
-/

open Bundle
open scoped ContDiff Manifold

namespace Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X] {n : ℕ∞ω}
  {f : X → M} {v w : X → E} {a : X → ℝ} {x₀ : X}

theorem contMDiffAt_add_along
    (hv : ContMDiffAt I' I.tangent n (fun x => (⟨f x, v x⟩ : TangentBundle I M)) x₀)
    (hw : ContMDiffAt I' I.tangent n (fun x => (⟨f x, w x⟩ : TangentBundle I M)) x₀) :
    ContMDiffAt I' I.tangent n (fun x => (⟨f x, v x + w x⟩ : TangentBundle I M)) x₀ := by
  obtain ⟨hf, hv'⟩ := contMDiffAt_totalSpace.1 hv
  obtain ⟨-, hw'⟩ := contMDiffAt_totalSpace.1 hw
  exact contMDiffAt_totalSpace.2 ⟨hf, (ContMDiffAt.add hv' hw').congr_of_eventuallyEq
    (.of_forall fun x => map_add (tangentCoordChange I (f x) (f x₀) (f x)) (v x) (w x))⟩

theorem contMDiffAt_smul_along (ha : ContMDiffAt I' 𝓘(ℝ, ℝ) n a x₀)
    (hv : ContMDiffAt I' I.tangent n (fun x => (⟨f x, v x⟩ : TangentBundle I M)) x₀) :
    ContMDiffAt I' I.tangent n (fun x => (⟨f x, a x • v x⟩ : TangentBundle I M)) x₀ := by
  obtain ⟨hf, hv'⟩ := contMDiffAt_totalSpace.1 hv
  exact contMDiffAt_totalSpace.2 ⟨hf, (ContMDiffAt.smul ha hv').congr_of_eventuallyEq
    (.of_forall fun x => map_smul (tangentCoordChange I (f x) (f x₀) (f x)) (a x) (v x))⟩

theorem contMDiffAt_zero_along (hf : ContMDiffAt I' I n f x₀) :
    ContMDiffAt I' I.tangent n (fun x => (⟨f x, (0 : E)⟩ : TangentBundle I M)) x₀ :=
  contMDiffAt_totalSpace.2 ⟨hf, (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    (.of_forall fun x => map_zero (tangentCoordChange I (f x) (f x₀) (f x)))⟩

theorem contMDiffAt_sum_along {ι : Type*} (s : Finset ι) {v : ι → X → E}
    (hf : ContMDiffAt I' I n f x₀)
    (hv : ∀ i ∈ s, ContMDiffAt I' I.tangent n (fun x => (⟨f x, v i x⟩ : TangentBundle I M)) x₀) :
    ContMDiffAt I' I.tangent n (fun x => (⟨f x, ∑ i ∈ s, v i x⟩ : TangentBundle I M)) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact contMDiffAt_zero_along hf
  | insert i s hi ih =>
    exact (contMDiffAt_add_along (hv i (Finset.mem_insert_self i s))
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))).congr_of_eventuallyEq
        (.of_forall fun x => congrArg (TotalSpace.mk (f x)) (Finset.sum_insert hi))

section Derivative

variable [IsManifold I' ∞ X] {f : X → M} {ξ : X → E'} {U : Set X}

/-- The derivative of a smooth map along a smooth vector field is smooth. -/
theorem contMDiffOn_mfderiv_along (hU : IsOpen U) (hf : ContMDiffOn I' I ∞ f U)
    (hξ : ContMDiffOn I' I'.tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle I' X)) U) :
    ContMDiffOn I' I.tangent ∞
      (fun x => (⟨f x, mfderiv I' I f x (ξ x)⟩ : TangentBundle I M)) U := by
  refine ((hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hU.uniqueMDiffOn).comp hξ
    fun x hx => hx).congr fun x hx => ?_
  exact congrArg (fun L : E' →L[ℝ] E => (⟨f x, L (ξ x)⟩ : TangentBundle I M))
    (mfderivWithin_of_isOpen hU hx).symm

/-- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem contMDiffOn_mfderiv_apply {f : X → E} (hU : IsOpen U) (hf : ContMDiffOn I' 𝓘(ℝ, E) ∞ f U)
    (hξ : ContMDiffOn I' I'.tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle I' X)) U) :
    ContMDiffOn I' 𝓘(ℝ, E) ∞
      (fun x => (show E' →L[ℝ] E from mfderiv I' 𝓘(ℝ, E) f x) (ξ x)) U := fun x hx => by
  have h := (contMDiffWithinAt_totalSpace.1 (contMDiffOn_mfderiv_along hU hf hξ x hx)).2
  simp only [trivializationAt_model_space_apply] at h
  exact h

end Derivative

end Manifold
