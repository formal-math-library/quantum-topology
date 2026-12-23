/-
Fields that depend on time, and their time derivatives.
-/
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.Manifold.LevelFamily

/-!
# Fields that depend on time

A vector field on a manifold that depends on time is given by the vectors `U (t, x)` tangent at `x`.
It is a field on the product with the line, and it has a time derivative.

## Main results

* `Manifold.contMDiff_timeField_of_snd`: the field on the product with the line.
* `Manifold.exists_hasDerivAt_timeField`: the time derivative is smooth.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {U : ℝ × X → E}

/-- A field that depends on time, with a constant first component, is a smooth field on the product
with the line. -/
theorem contMDiff_timeField_of_snd (hU : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      fun q => (⟨q.2, U q⟩ : TangentBundle I X)) (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun q : ℝ × X => (⟨q, (c, U q)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × X)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent ∞
      (fun q : ℝ × X => (⟨q.1, c⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_modelSpace_constField 𝓘(ℝ, ℝ) c).comp contMDiff_fst
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
    (M' := X)).comp (h1.prodMk hU)

/-- **The time derivative of a field that depends on time** is a smooth field that depends on
time. -/
theorem exists_hasDerivAt_timeField (hU : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      fun q => (⟨q.2, U q⟩ : TangentBundle I X)) :
    ∃ Y : ℝ × X → E, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q => (⟨q.2, Y q⟩ : TangentBundle I X)) ∧
        ∀ t x, HasDerivAt (fun t => U (t, x)) (Y (t, x)) t := by
  have key : ∀ x₀ : X, ∃ V : ℝ × X → E,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ V
        (univ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) ∧
      ∀ t, ∀ x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet,
        HasDerivAt (fun t => U (t, x))
          ((trivializationAt E (TangentSpace I) x₀).symm x (V (t, x))) t := by
    intro x₀
    set e := trivializationAt E (TangentSpace I) x₀
    have hO : IsOpen (univ ×ˢ e.baseSet : Set (ℝ × X)) := isOpen_univ.prod e.open_baseSet
    let u : ℝ × X → E := fun q => (e ⟨q.2, U q⟩).2
    have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ u (univ ×ˢ e.baseSet) :=
      contMDiff_snd.comp_contMDiffOn (e.contMDiffOn.comp hU.contMDiffOn
        fun q hq => e.mem_source.2 hq.2)
    refine ⟨_, contMDiffOn_mfderiv_apply hO hu contMDiff_timeField.contMDiffOn, fun t x hx => ?_⟩
    have h1 : HasFDerivAt (fun s => u (s, x))
        ((show ℝ × E →L[ℝ] E from mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) u (t, x)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod 0)) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (f := fun s : ℝ => (s, x)) t
        ((hu.contMDiffAt (hO.mem_nhds ⟨mem_univ t, hx⟩)).mdifferentiableAt (by simp)).hasMFDerivAt
        ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x t)))
    have h2 := (show E →L[ℝ] E from e.symmL ℝ x).hasFDerivAt.comp_hasDerivAt t h1.hasDerivAt
    refine (h2.congr_deriv (e.symmL_apply hx _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact ((e.symmL_apply hx _).trans (e.symm_apply_apply_mk hx (U (s, x)))).symm
  choose V hV hVU using key
  have hd : ∀ t x, HasDerivAt (fun t => U (t, x)) (deriv (fun t => U (t, x)) t) t := fun t x =>
    (hVU x t x (FiberBundle.mem_baseSet_trivializationAt' x)).differentiableAt.hasDerivAt
  refine ⟨fun q => deriv (fun t => U (t, q.2)) q.1, fun q => ?_, hd⟩
  set e := trivializationAt E (TangentSpace I) q.2
  have hq : q.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q.2
  refine (e.contMDiffAt_iff (e.mem_source.2 hq)).2 ⟨contMDiff_snd q, ?_⟩
  have hO : univ ×ˢ e.baseSet ∈ 𝓝 q := (isOpen_univ.prod e.open_baseSet).mem_nhds ⟨mem_univ _, hq⟩
  refine ((hV q.2).contMDiffAt hO).congr_of_eventuallyEq ?_
  filter_upwards [hO] with p hp
  rw [(hd p.1 p.2).unique (hVU q.2 p.1 p.2 hp.2), e.apply_mk_symm hp.2]

end Manifold
