import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Derivatives along smooth vector fields

On a smooth manifold the derivative `X f` of a smooth function `f` along a smooth vector field
`X` is a smooth function, and the Lie bracket of two smooth vector fields is a smooth vector
field.

## Main results

* `Manifold.contMDiffAt_mfderiv_apply`: the derivative of a function along a vector field is
  smooth at a point where both are smooth.
* `Manifold.contMDiff_mlieBracket`: the Lie bracket of two smooth vector fields is smooth.
-/

open Bundle Set VectorField
open scoped Manifold ContDiff Topology

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace TangentBundle

/-- In the tangent bundle chart at `x₀` the inverse of the trivialization undoes the
trivialization. -/
theorem symmL_trivializationAt_apply_snd (x₀ : M) {y : M} (hy : y ∈ (chartAt H x₀).source)
    (u : TangentSpace I y) :
    (trivializationAt E (TangentSpace I) x₀).symmL ℝ y
      (trivializationAt E (TangentSpace I) x₀ ⟨y, u⟩).2 = u := by
  have hb : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [Trivialization.symmL_apply _ hb]
  exact (trivializationAt E (TangentSpace I) x₀).symm_apply_apply_mk hb u

end TangentBundle

namespace Manifold

/-- The derivative of a function along a vector field is smooth at a point where both are
smooth. -/
theorem contMDiffAt_mfderiv_apply {f : M → ℝ} {X : Π x : M, TangentSpace I x} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x₀) (hX : CMDiffAt ∞ (T% X) x₀) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => mfderiv I 𝓘(ℝ) f y (X y)) x₀ := by
  have hf' : ContMDiffAt (I.prod I) 𝓘(ℝ) ∞ (Function.uncurry fun _ : M => f) (x₀, x₀) :=
    ContMDiffAt.comp (x₀, x₀) hf contMDiffAt_snd
  have h1 := ContMDiffAt.mfderiv_apply (I := I) (I' := 𝓘(ℝ)) (J := I) (J' := I) (m := ∞)
    (n := ∞) (fun _ : M => f) id id
    (fun y => (trivializationAt E (TangentSpace I) x₀ ⟨y, X y⟩).2) (x₀ := x₀) hf' contMDiffAt_id
    contMDiffAt_id ((contMDiffAt_section x₀).mp hX) le_rfl
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with y hy
  have h2 := inTangentCoordinates_eq_mfderiv_comp (I := I) (I' := 𝓘(ℝ)) (f := id) (g := f)
    (ϕ := fun x => mfderiv I 𝓘(ℝ) f x) (x₀ := x₀) (x := y) hy (mem_univ _)
  simp only [id] at h2
  have h3 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) (f x₀)) (f y) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (f y)) := by
    rw [extChartAt_model_space_eq_id]
    exact mfderiv_id
  have h4 : (inTangentCoordinates I 𝓘(ℝ) id f (fun x => mfderiv I 𝓘(ℝ) f x) x₀ y)
      (trivializationAt E (TangentSpace I) x₀ ⟨y, X y⟩).2 = mfderiv I 𝓘(ℝ) f y (X y) := by
    rw [h2, ← TangentBundle.symmL_trivializationAt (I := I) hy, h3]
    change mfderiv I 𝓘(ℝ) f y ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y _) = _
    rw [TangentBundle.symmL_trivializationAt_apply_snd x₀ hy]
  exact h4.symm

/-- The Lie bracket of two smooth vector fields is smooth. -/
theorem contMDiff_mlieBracket [CompleteSpace E] {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) : CMDiff ∞ (T% (mlieBracket I X Y)) := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have h3 : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = ∞ := rfl
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
    rw [h3]
    infer_instance
  exact ContDiff.mlieBracket_vectorField (I := I) (m := ⊤) (n := ⊤) hX hY (by simp)

end Manifold

end
