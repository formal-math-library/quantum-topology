/-
Tangent vectors of zero sets of submersions.
-/
import Canon.Lemmas.Manifold.SubmersiveLevelSet

/-!
# Tangent vectors of zero sets of submersions

The tangent vectors of a submersive level set are the vectors of the ambient space which are killed
by the derivative of the equations.  A field of such vectors is smooth if it is so as a map to the
ambient space.

## Main results

* `Manifold.IsSubmersiveLevelSet.exists_mfderiv_val_eq`: tangent vectors.
* `Manifold.IsSubmersiveLevelSet.contMDiffAt_field`: smooth vector fields.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.IsSubmersiveLevelSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Set E} {G : E → F} {n : ℕ} (h : IsSubmersiveLevelSet S G)
  (hE : finrank ℝ E = n + finrank ℝ F)

/-- Tangent vectors are killed by the derivative of the equations. -/
theorem fderiv_mfderiv_val (x : S) :
    letI := h.chartedSpace hE
    ∀ X : TangentSpace (𝓡 n) x,
      fderiv ℝ G x (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x X) = 0 := by
  let _ := h.chartedSpace hE
  intro X
  have h1 : (fun y : S => G y) = fun _ => 0 := funext fun y => (h.mem_iff y).1 y.2
  have h2 := mfderiv_comp x
    ((h.contDiff.differentiable (by simp) (x : E)).mdifferentiableAt)
    ((h.contMDiff_val hE x).mdifferentiableAt (by simp))
  rw [show G ∘ (Subtype.val : S → E) = _ from h1, mfderiv_const, mfderiv_eq_fderiv] at h2
  exact (congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] F => L X) h2).symm

/-- **The tangent vectors** are all vectors which are killed by the derivative of the equations. -/
theorem exists_mfderiv_val_eq (x : S) {v : E} (hv : fderiv ℝ G x v = 0) :
    letI := h.chartedSpace hE
    ∃ X : TangentSpace (𝓡 n) x, mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x X = v := by
  let _ := h.chartedSpace hE
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] E := mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x
  have h1 : LinearMap.range (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E) ≤
      LinearMap.ker (fderiv ℝ G x : E →ₗ[ℝ] F) := by
    rintro _ ⟨X, rfl⟩
    exact h.fderiv_mfderiv_val hE x X
  have h2 : finrank ℝ (LinearMap.ker (fderiv ℝ G x : E →ₗ[ℝ] F)) = n := by
    have h3 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ G x : E →ₗ[ℝ] F)
    rw [LinearMap.range_eq_top.2 (h.surjective_fderiv x x.2), finrank_top, hE] at h3
    omega
  have hL : Function.Injective (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E) :=
    h.injective_mfderiv_val hE x
  have h3 : finrank ℝ (LinearMap.range (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E)) = n := by
    rw [LinearMap.finrank_range_of_inj hL, finrank_euclideanSpace_fin]
  have h4 := Submodule.eq_of_le_of_finrank_eq h1 (h3.trans h2.symm)
  have h5 : v ∈ LinearMap.range (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E) := h4 ▸ hv
  exact h5

/-- **A vector field is smooth** if it is so as a map to the ambient space. -/
theorem contMDiffAt_field {x : S} {v : S → E} :
    letI := h.chartedSpace hE
    letI := h.isManifold hE
    ∀ {X : (y : S) → TangentSpace (𝓡 n) y}, ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ v x →
      (∀ᶠ y in 𝓝 x, mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) y (X y) = v y) →
      ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) S)) x := by
  let _ := h.chartedSpace hE
  let _ := h.isManifold hE
  intro X hv hX
  have : IsManifold (𝓡 n) 1 S := .of_le (m := 1) (n := ∞) (by simp)
  set d := Classical.choice (h.nonempty_sliceData hE x) with hd
  rw [Bundle.contMDiffAt_section]
  refine (d.proj.contDiff.contMDiff.contMDiffAt.comp x hv).congr_of_eventuallyEq ?_
  filter_upwards [hX, (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds
    (mem_chart_source _ x)] with y hy hyc
  have h1 : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
      ⟨y, X y⟩).2 = mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) y (X y) := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hyc]
    exact (congrFun ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
      x).coe_linearMapAt_of_mem (R := ℝ) hyc) (X y)).symm
  have h2 : (extChartAt (𝓡 n) x : S → EuclideanSpace ℝ (Fin n)) = d.proj ∘ Subtype.val := rfl
  rw [h1, h2, mfderiv_comp y d.proj.hasMFDerivAt.mdifferentiableAt
    ((h.contMDiff_val hE y).mdifferentiableAt (by simp)), d.proj.hasMFDerivAt.mfderiv]
  exact congrArg d.proj hy

end Manifold.IsSubmersiveLevelSet
