/-
The coefficients of a smooth vector field in a smooth frame are smooth.
-/
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coefficients of a smooth vector field in a smooth frame

Let `e` be a smooth global frame of the tangent bundle of a manifold `M`.  The coefficients of a
smooth vector field `u` in the frame, `Mathlib`'s `IsLocalFrameOn.coeff`, are smooth functions
(`Manifold.contMDiff_frame_coeff`), and so are those of tangent vectors on the tangent bundle
(`Manifold.contMDiff_frame_coeff_totalSpace`): in a trivialization of the tangent bundle they
are the image of the field by the inverse of the linear map of the frame, and inversion of linear isomorphisms
is smooth.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The coefficients of tangent vectors in a smooth frame are smooth functions on the tangent
bundle. -/
theorem contMDiff_frame_coeff_totalSpace (he : IsLocalFrameOn I E ∞ e univ) :
    ContMDiff I.tangent 𝓘(ℝ, ι → ℝ) ∞
      fun p : TangentBundle I M => fun j => he.coeff j p.1 p.2 := by
  intro p₀
  set x₀ : M := p₀.1 with hx₀def
  set t := trivializationAt E (TangentSpace I) x₀ with ht
  have hx₀ : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  -- the frame and the vector read in the trivialization
  have hW : ∀ j, ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => (t ⟨y, e j y⟩).2) x₀ := fun j =>
    (Bundle.contMDiffAt_section x₀).1 (he.contMDiffAt isOpen_univ (mem_univ x₀) j)
  have hp : ContMDiffAt I.tangent I ∞ (fun p : TangentBundle I M => p.1) p₀ ∧
      ContMDiffAt I.tangent 𝓘(ℝ, E) ∞ (fun p : TangentBundle I M => (t p).2) p₀ :=
    Bundle.contMDiffAt_totalSpace.1 contMDiffAt_id
  -- the linear map of the frame
  let A : M → (ι → ℝ) →L[ℝ] E := fun y =>
    ∑ j : ι, (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight (t ⟨y, e j y⟩).2
  have hA : ContMDiffAt I 𝓘(ℝ, (ι → ℝ) →L[ℝ] E) ∞ A x₀ := by
    refine contMDiffAt_finsetSum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E
      (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)).contMDiff.contMDiffAt.comp x₀ (hW j)
  -- on the base set of the trivialization the linear map is an isomorphism
  let eqv : ∀ y (hy : y ∈ t.baseSet), (ι → ℝ) ≃L[ℝ] E := fun y hy =>
    (((he.toBasisAt (mem_univ y)).equivFun.symm).trans
      (t.continuousLinearEquivAt ℝ y hy).toLinearEquiv).toContinuousLinearEquiv
  have heqv : ∀ y (hy : y ∈ t.baseSet) (c : ι → ℝ),
      eqv y hy c = (t ⟨y, ∑ j, c j • e j y⟩).2 := by
    intro y hy c
    show (t.continuousLinearEquivAt ℝ y hy) ((he.toBasisAt (mem_univ y)).equivFun.symm c) = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [IsLocalFrameOn.toBasisAt_coe]
    rfl
  have hAeq : ∀ y (hy : y ∈ t.baseSet), A y = (eqv y hy : (ι → ℝ) →L[ℝ] E) := by
    intro y hy
    ext c
    rw [ContinuousLinearEquiv.coe_coe, heqv y hy c]
    show (∑ j : ι, (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight
      (t ⟨y, e j y⟩).2) c = (t.continuousLinearEquivAt ℝ y hy) (∑ j, c j • e j y)
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  have hcoeff : ∀ p : TangentBundle I M, p.1 ∈ t.baseSet → (fun j => he.coeff j p.1 p.2) =
      ContinuousLinearMap.inverse (A p.1) (t p).2 := by
    rintro ⟨y, w⟩ hy
    rw [hAeq y hy, ContinuousLinearMap.inverse_equiv]
    symm
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_eq, heqv y hy]
    exact congrArg (fun w' : TangentSpace I y => (t ⟨y, w'⟩).2)
      (he.coeff_sum_eq (fun _ => w) (mem_univ y))
  have hinv : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (ι → ℝ)) ∞
      (fun y => ContinuousLinearMap.inverse (A y)) x₀ := by
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A x₀) := by
      rw [hAeq x₀ hx₀]
      exact contDiffAt_map_inverse _
    exact h1.comp_contMDiffAt hA
  refine ((hinv.comp p₀ hp.1).clm_apply hp.2).congr_of_eventuallyEq ?_
  filter_upwards [hp.1.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hx₀)] with p hp
  exact hcoeff p hp

/-- The coefficients of a smooth vector field in a smooth frame are smooth. -/
theorem contMDiff_frame_coeff (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (fun x => fun j => he.coeff j x (u x)) :=
  ContMDiff.comp (g := fun p : TangentBundle I M => fun j => he.coeff j p.1 p.2)
    (f := fun x => (⟨x, u x⟩ : TangentBundle I M)) (contMDiff_frame_coeff_totalSpace he) hu

/-- Each coefficient of a smooth vector field in a smooth frame is a smooth function. -/
theorem contMDiff_frame_coeff_apply (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) (j : ι) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => he.coeff j x (u x)) :=
  (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).contMDiff.comp (contMDiff_frame_coeff he hu)

end Manifold
