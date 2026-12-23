/-
The Leibniz rule for the exterior derivative of a form multiplied by a function.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# The Leibniz rule for the product of a function and a form

Let `η` be a differential form on a manifold with values in `V`, and let `L x : V → W` be a
continuous linear map depending differentiably on the point `x`.  The exterior derivative of the
form `L ∘ η` is `dL ∧ η + L ∘ dη`.  In particular, for a continuous bilinear map `T` and a
function `f`, the exterior derivative of `T f η` is `T (df ∧ η) + T f dη`.

## Main results

* `Manifold.extDeriv_clm_comp_apply`: the rule for a continuous linear map depending on the
  point.
* `Manifold.extDeriv_bilinear_comp_apply`: the rule for the product of a function and a form.
* `Manifold.IsSmoothForm.clm_comp`, `Manifold.IsSmoothForm.bilinear_comp`: the products are
  smooth forms.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {k : ℕ}

/-- A form read in the chart at `x`, at the coordinates of `x`, is the value of the form at
`x`. -/
theorem formInChart_self (x : M) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V)
    (v : Fin k → E) : formInChartB I x η (extChartAt I x x) v = η x v := by
  have key : ∀ y : M, y = x →
      (η y fun i => tangentCoordChange I x y y (v i)) = η x v := by
    rintro y rfl
    congr 1
    funext i
    exact tangentCoordChange_self (mem_extChartAt_source y)
  exact key _ ((extChartAt I x).left_inv (mem_extChartAt_source x))

/-- The form obtained from a form `η` with values in `V` by applying at each point `x` a
continuous linear map `L x`, read in a chart. -/
theorem formInChart_clm_comp (x₀ : M) (L : M → V →L[ℝ] W)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    formInChartB I x₀ (fun x => (L x).compContinuousAlternatingMap (η x)) = fun z =>
      ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W (Fin k)
        (L ((extChartAt I x₀).symm z)) (formInChartB I x₀ η z) := by
  funext z
  ext v
  rfl

/-- A continuous bilinear map of two differentiable functions is differentiable. -/
private theorem differentiableWithinAt_bilinear {A B C : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
    [NormedSpace ℝ C] (T : A →L[ℝ] B →L[ℝ] C) {f : E → A} {g : E → B} {s : Set E} {z : E}
    (hf : DifferentiableWithinAt ℝ f s z) (hg : DifferentiableWithinAt ℝ g s z) :
    DifferentiableWithinAt ℝ (fun y => T (f y) (g y)) s z :=
  (T.hasFDerivWithinAt_of_bilinear hf.hasFDerivWithinAt hg.hasFDerivWithinAt).differentiableWithinAt

/-- The Leibniz rule on a vector space: the exterior derivative of `z ↦ Λ z ∘ σ z`, for a form `σ`
and a continuous linear map `Λ z` depending on the point. -/
private theorem extDerivWithin_clm_comp_apply {Λ : E → V →L[ℝ] W} {σ : E → E [⋀^Fin k]→L[ℝ] V}
    {s : Set E} {z : E} (hs : UniqueDiffWithinAt ℝ s z) (hΛ : DifferentiableWithinAt ℝ Λ s z)
    (hσ : DifferentiableWithinAt ℝ σ s z) (v : Fin (k + 1) → E) :
    extDerivWithin (fun y => (Λ y).compContinuousAlternatingMap (σ y)) s z v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • fderivWithin ℝ Λ s z (v i) (σ z (Fin.removeNth i v)) +
        Λ z (extDerivWithin σ s z v) := by
  have hd : DifferentiableWithinAt ℝ (fun y => (Λ y).compContinuousAlternatingMap (σ y)) s z :=
    differentiableWithinAt_bilinear
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W (Fin k)) hΛ hσ
  rw [extDerivWithin_apply hd hs, extDerivWithin_apply hσ hs, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : DifferentiableWithinAt ℝ (fun y => σ y (i.removeNth v)) s z :=
    DifferentiableAt.comp_differentiableWithinAt z
      (ContinuousAlternatingMap.apply ℝ E V (i.removeNth v)).differentiableAt hσ
  have h := (hΛ.hasFDerivWithinAt.clm_apply hw.hasFDerivWithinAt).fderivWithin hs
  rw [map_zsmul, ← smul_add]
  refine congrArg _ ((DFunLike.congr_fun h (v i)).trans (add_comm _ _))

/-- The Leibniz rule for a form `η` with values in `V` to which a continuous linear map `L x`
depending on the point is applied: on tangent vectors `v₀, …, vₖ` at `x`, the exterior derivative
of `L ∘ η` is the sum over `i` of `(-1) ^ i • (dL vᵢ) (η (v₀, …, vₖ without vᵢ))` plus
`L (dη (v₀, …, vₖ))`. -/
theorem extDeriv_clm_comp_apply {L : M → V →L[ℝ] W} {x : M}
    (hL : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] W) L x)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x))
    (v : Fin (k + 1) → TangentSpace I x) :
    extDeriv I (fun y => (L y).compContinuousAlternatingMap (η y)) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
          (show V →L[ℝ] W from mfderiv I 𝓘(ℝ, V →L[ℝ] W) L x (v i))
            (η x (Fin.removeNth i v)) +
        L x (extDeriv I η x v) := by
  have h := extDerivWithin_clm_comp_apply (I.uniqueDiffOn _ (mem_range_self _))
    hL.differentiableWithinAt_writtenInExtChartAt hη v
  have hx : L ((extChartAt I x).symm (extChartAt I x x)) = L x :=
    congrArg L ((extChartAt I x).left_inv (mem_extChartAt_source x))
  refine h.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (congrArg (fun T : V →L[ℝ] W => T (extDeriv I η x v)) hx))
  rw [hL.mfderiv]
  exact congrArg _ (congrArg _ (formInChart_self x η _))

/-- Applying a continuous linear map depending smoothly on the point to a smooth form gives a
smooth form. -/
theorem IsSmoothForm.clm_comp {L : M → V →L[ℝ] W} (hL : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ L)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hη : IsSmoothForm I η) :
    IsSmoothForm I (fun x => (L x).compContinuousAlternatingMap (η x)) := by
  intro x₀
  rw [formInChart_clm_comp]
  have h1 := contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] W) ∞ (L ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀).target := hL.comp_contMDiffOn h1
  have h3 : ContDiffOn ℝ ∞ (L ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
    contMDiffOn_iff_contDiffOn.mp h2
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W
    (Fin k)).isBoundedBilinearMap.contDiff.comp_contDiffOn (h3.prodMk (hη x₀))

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The Leibniz rule for the product of a function `f` and a form `η`, the product being a
continuous bilinear map `T`: on tangent vectors `v₀, …, vₖ` at `x`, the exterior derivative of
`T f η` is the sum over `i` of `(-1) ^ i • T (df vᵢ) (η (v₀, …, vₖ without vᵢ))` plus
`T f (dη (v₀, …, vₖ))`. -/
theorem extDeriv_bilinear_comp_apply (T : U →L[ℝ] V →L[ℝ] W) {f : M → U} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, U) f x)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x))
    (v : Fin (k + 1) → TangentSpace I x) :
    extDeriv I (fun y => (T (f y)).compContinuousAlternatingMap (η y)) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
          T (NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, U) f x (v i)))
            (η x (Fin.removeNth i v)) +
        T (f x) (extDeriv I η x v) := by
  have hL : HasMFDerivAt I 𝓘(ℝ, V →L[ℝ] W) (T ∘ f) x (T.comp (mfderiv I 𝓘(ℝ, U) f x)) :=
    (T.hasMFDerivAt (x := f x)).comp x hf.hasMFDerivAt
  have h := extDeriv_clm_comp_apply hL.mdifferentiableAt hη v
  rw [hL.mfderiv] at h
  exact h

/-- Applying a continuous bilinear map to a smooth function and a smooth form gives a smooth
form. -/
theorem IsSmoothForm.bilinear_comp (T : U →L[ℝ] V →L[ℝ] W) {f : M → U}
    (hf : ContMDiff I 𝓘(ℝ, U) ∞ f) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm I η) :
    IsSmoothForm I (fun x => (T (f x)).compContinuousAlternatingMap (η x)) :=
  IsSmoothForm.clm_comp (T.contMDiff.comp hf) hη

end Manifold

end
