import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Pull-backs of bilinear forms as smooth sections

The pull-back of a smooth field of bilinear forms on a normed space `F` under a smooth map
`f : M → F` is a smooth section on `M`.  Hence such a section, and likewise a differential form,
is smooth where its pull-back under a local diffeomorphism from `F` is smooth.

## Main results

* `Manifold.contMDiffAt_bilinearComp_mfderiv`: the pull-back of a field of forms is smooth.
* `Manifold.contMDiffAt_bilinearSection_of_pullback`,
  `Manifold.contDiffWithinAt_formInChart_of_pullback`: smoothness is seen in a local
  parametrisation.
-/

open Bundle Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bilinear form precomposed with a linear map in both slots depends smoothly on both. -/
theorem contDiff_bilinearComp_self {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (E →L[ℝ] F) => p.1.bilinearComp p.2 p.2 := by
  have hfl : ContDiff ℝ n fun L : E →L[ℝ] F →L[ℝ] ℝ => L.flip :=
    LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F →L[ℝ] ℝ)
      (F := F →L[ℝ] E →L[ℝ] ℝ) (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ)
  have hfl' : ContDiff ℝ n fun L : E →L[ℝ] E →L[ℝ] ℝ => L.flip :=
    LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ)
  exact hfl'.comp ((hfl.comp (contDiff_fst.clm_comp contDiff_snd)).clm_comp contDiff_snd)

set_option backward.isDefEq.respectTransparency false in
/-- The pull-back of a smooth field of bilinear forms under a smooth map is a smooth section. -/
theorem contMDiffAt_bilinearComp_mfderiv [IsManifold I ∞ M] {β : M → F →L[ℝ] F →L[ℝ] ℝ}
    {f : M → F} {x₀ : M} (hβ : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ β x₀)
    (hf : ContMDiffAt I 𝓘(ℝ, F) ∞ f x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x : M =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (show E →L[ℝ] E →L[ℝ] ℝ from (β x).bilinearComp (mfderiv I 𝓘(ℝ, F) f x : E →L[ℝ] F)
          (mfderiv I 𝓘(ℝ, F) f x : E →L[ℝ] F))) x₀ := by
  rw [contMDiffAt_section]
  have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
      (inTangentCoordinates I 𝓘(ℝ, F) id f (mfderiv I 𝓘(ℝ, F) f) x₀) x₀ :=
    hf.mfderiv_const le_rfl
  refine ((contDiff_bilinearComp_self (E := E) (F := F)).contMDiff.contMDiffAt.comp x₀
    (hβ.prodMk_space hD)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with y hy
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Function.comp_apply, inTangentCoordinates, id_eq]
  have hb : y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀).baseSet := by
    simp only [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
    exact ⟨hy, Set.mem_univ y⟩
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hb]
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-- A local inverse of a local parametrisation, with the differentials. -/
theorem exists_local_inverse {T : F → M} {p : F}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ T p) :
    ∃ S : M → F, S (T p) = p ∧ ContMDiffAt I 𝓘(ℝ, F) ∞ S (T p) ∧
      (∀ᶠ y in 𝓝 (T p), ContMDiffAt I 𝓘(ℝ, F) ∞ S y) ∧ ∀ᶠ y in 𝓝 (T p),
      T (S y) = y ∧ ∀ v : TangentSpace I y,
        (mfderiv 𝓘(ℝ, F) I T (S y) (mfderiv I 𝓘(ℝ, F) S y v) : E) = v := by
  obtain ⟨Φ, hmem, heq⟩ := hT
  have hnear : Φ.target ∈ 𝓝 (T p) := by
    rw [heq hmem]; exact Φ.open_target.mem_nhds (Φ.map_source hmem)
  refine ⟨Φ.symm, by rw [heq hmem]; exact Φ.toPartialEquiv.left_inv hmem,
    Φ.contMDiffOn_invFun.contMDiffAt hnear, ?_, ?_⟩
  · filter_upwards [eventually_mem_nhds_iff.2 hnear] with y hy
    exact Φ.contMDiffOn_invFun.contMDiffAt hy
  filter_upwards [eventually_mem_nhds_iff.2 hnear] with y hy
  have hsrc : ∀ {z}, z ∈ Φ.target → Φ.symm z ∈ Φ.source := fun h => Φ.toPartialEquiv.map_target h
  have hinv : ∀ {z}, z ∈ Φ.target → T (Φ.symm z) = z := fun h => by
    rw [heq (hsrc h)]; exact Φ.toPartialEquiv.right_inv h
  have hy' : y ∈ Φ.target := mem_of_mem_nhds hy
  refine ⟨hinv hy', fun v => ?_⟩
  have hTd : MDifferentiableAt 𝓘(ℝ, F) I T (Φ.symm y) :=
    ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hsrc hy'))).congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (Φ.open_source.mem_nhds (hsrc hy')))).mdifferentiableAt (by simp)
  have hSd : MDifferentiableAt I 𝓘(ℝ, F) Φ.symm y :=
    (Φ.contMDiffOn_invFun.contMDiffAt hy).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply y hTd hSd v
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := T ∘ Φ.symm) (f := id)
    (Filter.eventually_of_mem hy fun z hz => hinv hz), mfderiv_id] at h
  exact h.symm

/-- **A section of bilinear forms is smooth where its pull-back is.** -/
theorem contMDiffAt_bilinearSection_of_pullback [IsManifold I ∞ M]
    {σ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {T : F → M} {p : F}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ T p) {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hG : ContDiffAt ℝ ∞ G p)
    (h : ∀ᶠ q in 𝓝 p, ∀ u u' : F,
      σ (T q) (mfderiv 𝓘(ℝ, F) I T q u) (mfderiv 𝓘(ℝ, F) I T q u') = G q u u') :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x : M =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (σ x)) (T p) := by
  obtain ⟨S, hSp, hS, -, hev⟩ := exists_local_inverse hT
  refine (contMDiffAt_bilinearComp_mfderiv (β := G ∘ S)
    ((hG.contMDiffAt.comp_of_eq hS hSp)) hS).congr_of_eventuallyEq ?_
  have ht : Tendsto S (𝓝 (T p)) (𝓝 p) := by
    simpa [ContinuousAt, hSp] using hS.continuousAt
  filter_upwards [hev, ht.eventually h] with y ⟨hy, hd⟩ hq
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have key : ∀ (z : M), z = y → ∀ a b : E,
      (σ z : E →L[ℝ] E →L[ℝ] ℝ) a b = (σ y : E →L[ℝ] E →L[ℝ] ℝ) a b := by
    rintro z rfl a b
    rfl
  have h2 := hq (mfderiv I 𝓘(ℝ, F) S y v) (mfderiv I 𝓘(ℝ, F) S y w)
  rw [hd, hd] at h2
  exact (key _ hy v w).symm.trans h2

/-- **A form is smooth where its pull-back is.** -/
theorem contDiffWithinAt_formInChart_of_pullback [IsManifold I ∞ M] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} {T : F → M} {p : F}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ T p) {G : F → F [⋀^Fin k]→L[ℝ] V}
    (hG : ContDiffAt ℝ ∞ G p)
    (h : ∀ᶠ q in 𝓝 p, pullback 𝓘(ℝ, F) I T η q = G q) :
    ContDiffWithinAt ℝ ∞ (formInChartB I (T p) η) (Set.range I) (extChartAt I (T p) (T p)) := by
  obtain ⟨S, hSp, hS, hS', hev⟩ := exists_local_inverse hT
  have ht : Tendsto S (𝓝 (T p)) (𝓝 p) := by
    simpa [ContinuousAt, hSp] using hS.continuousAt
  have key : ∀ (z y : M), z = y → ∀ w : Fin k → E,
      (η z : E [⋀^Fin k]→L[ℝ] V) w = (η y : E [⋀^Fin k]→L[ℝ] V) w := by
    rintro z _ rfl w
    rfl
  have hη : ∀ᶠ y in 𝓝 (T p), η y = pullback I 𝓘(ℝ, F) S G y := by
    filter_upwards [hev, ht.eventually h] with y ⟨hy, hd⟩ hq
    refine ContinuousAlternatingMap.ext fun v : Fin k → E => ?_
    have h2 := congrArg (fun L : F [⋀^Fin k]→L[ℝ] V => L fun j => mfderiv I 𝓘(ℝ, F) S y (v j)) hq
    refine (key _ _ hy v).symm.trans (Eq.trans ?_ h2)
    exact congrArg (fun w : Fin k → E => (η (T (S y)) : E [⋀^Fin k]→L[ℝ] V) w)
      (funext fun j => (hd (v j)).symm)
  have hm : ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, F) (S (T p)) G) (Set.range 𝓘(ℝ, F))
      (extChartAt 𝓘(ℝ, F) (S (T p)) (S (T p))) := by
    have he : formInChartB 𝓘(ℝ, F) (S (T p)) G = G :=
      formInChart_modelSpace (I := 𝓘(ℝ, F)) (S (T p)) G
    rw [he, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hSp]
    exact hG.contDiffWithinAt
  have hz : extChartAt I (T p) (T p) ∈ (extChartAt I (T p)).target := mem_extChartAt_target (T p)
  have heq := formInChart_eventuallyEq_of_eventuallyEq (η := η) (η' := pullback I 𝓘(ℝ, F) S G)
    (T p) hz (by rw [extChartAt_to_inv]; exact hη)
  exact (contDiffWithinAt_formInChart_pullback hS' hm).congr_of_eventuallyEq heq
    (heq.self_of_nhdsWithin (Set.mem_range_self _))

end Manifold
