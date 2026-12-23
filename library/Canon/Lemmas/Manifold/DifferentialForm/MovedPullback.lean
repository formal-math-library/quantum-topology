/-
The derivatives of one-forms that are pulled back by moving maps.
-/
import Canon.Lemmas.Manifold.DifferentialForm.PullbackAt
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.FormAlongMap
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Manifold.FrameCalculus

/-!
# One-forms and moving maps

We pull back a one-form by a family of maps. Its derivative with respect to the parameter is, up to
the differential of a function, the derivative of the one-form on the velocity of the maps.

## Main results

* `Manifold.extDeriv_apply_surface`: the derivative of a one-form on the vectors of a surface.
* `Manifold.deriv_pullback_sub_frameDeriv`: the derivative of the pull-backs.
-/

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The derivative of a one-form on the tangent vectors of a surface. -/
theorem extDeriv_apply_surface {φ : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hφ : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ φ q)
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm I η) :
    extDeriv I η (φ p) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p ((0, 1) : ℝ × ℝ)] =
      deriv (fun s => η (φ (s, p.2)) fun _ => mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (s, p.2) ((0, 1) : ℝ × ℝ))
          p.1 -
        deriv (fun r => η (φ (p.1, r)) fun _ => mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (p.1, r) ((1, 0) : ℝ × ℝ))
          p.2 := by
  have h1 := extDeriv_pullback_apply hφ (hη.differentiableWithinAt (φ p))
  let ζ (q : ℝ × ℝ) : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℝ × ℝ) I φ η q
  have h2 : DifferentiableAt ℝ ζ p := by
    have h3 := contDiffWithinAt_formInChart_pullback hφ (hη.contDiffWithinAt (φ p))
    rw [formInChart_modelSpace] at h3
    simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe_symm] at h3
    exact (contDiffWithinAt_univ.1 h3).differentiableAt (by simp)
  have h3 (v q : ℝ × ℝ) : ζ q ![v] = η (φ q) fun _ => mfderiv 𝓘(ℝ, ℝ × ℝ) I φ q v := by
    refine congrArg (η (φ q)) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    rfl
  have h4 (v : ℝ × ℝ) : HasFDerivAt (fun q => ζ q ![v]) (fderiv ℝ (fun q => ζ q ![v]) p) p := by
    let L := ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (![v] : Fin 1 → ℝ × ℝ)
    exact (L.differentiableAt.comp p h2).hasFDerivAt
  have h5 := extDeriv_oneForm_apply h2 (1, 0) (0, 1)
  have h8 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h9 : HasDerivAt (fun r : ℝ => (p.1, r)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h6 := ((h4 (0, 1)).comp_hasDerivAt_of_eq p.1 h8 rfl).deriv
  have h7 := ((h4 (1, 0)).comp_hasDerivAt_of_eq p.2 h9 rfl).deriv
  rw [← h6, ← h7] at h5
  simp only [h3] at h5
  refine Eq.trans ?_ h5
  refine Eq.trans ?_ (congrArg (fun ζ : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => ζ ![(1, 0), (0, 1)]) h1).symm
  exact congrArg (extDeriv I η (φ p)) (funext fun i => by fin_cases i <;> rfl)

/-- Through every point there is a smooth curve with a given velocity. -/
theorem exists_smooth_curve [I.Boundaryless] (y : M) (v : E) : ∃ c : ℝ → M, c 0 = y ∧
    (∀ᶠ r in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c r) ∧ mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) = v := by
  set ψ := extChartAt I y with hψ
  let l (r : ℝ) : E := ψ y + r • v
  have hl : ContDiff ℝ ∞ l := by fun_prop
  have h0 : ψ.symm (l 0) = y := by simp [l, hψ]
  have hT : ∀ᶠ r in 𝓝 (0 : ℝ), l r ∈ ψ.target :=
    (hl.continuous.tendsto' 0 (ψ y) (by simp [l])).eventually
      ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  have hc : ∀ᶠ r in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun r => ψ.symm (l r)) r :=
    hT.mono fun r hr => ((contMDiffOn_extChartAt_symm y).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds hr)).comp r hl.contMDiff.contMDiffAt
  refine ⟨fun r => ψ.symm (l r), h0, hc, ?_⟩
  rw [(hc.self_of_nhds.mdifferentiableAt (by simp)).mfderiv]
  have h1 : writtenInExtChartAt 𝓘(ℝ, ℝ) I 0 (fun r => ψ.symm (l r)) =ᶠ[𝓝 0] l := by
    filter_upwards [hT] with r hr
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq, Function.comp_def, h0]
    exact ψ.right_inv hr
  have h2 : HasDerivAt l v 0 := by
    have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (ψ y)
    rwa [one_smul] at h3
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, h1.fderiv_eq]
  exact h2.deriv

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

section Family

variable [I.Boundaryless] {Ψ : ℝ → M → N}
  (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ fun p : ℝ × M => Ψ p.1 p.2)
  {η : (x : N) → TangentSpace I' x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm I' η)
include hΨ hη

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I' ∞ N] hη in
private theorem mfderiv_time (p : ℝ × M) :
    mfderiv (𝓘(ℝ, ℝ).prod I) I' (fun p : ℝ × M => Ψ p.1 p.2) p ((1 : ℝ), (0 : E)) =
      mfderiv 𝓘(ℝ, ℝ) I' (fun s => Ψ s p.2) p.1 (1 : ℝ) :=
  (mfderiv_prod_eq_add_apply ((hΨ p).mdifferentiableAt (by simp))).trans
    ((congrArg (_ + ·) (map_zero _)).trans (add_zero _))

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I' ∞ N] hη in
private theorem mfderiv_space (p : ℝ × M) (v : E) :
    mfderiv (𝓘(ℝ, ℝ).prod I) I' (fun p : ℝ × M => Ψ p.1 p.2) p ((0 : ℝ), v) =
      mfderiv I I' (Ψ p.1) p.2 v :=
  (mfderiv_prod_eq_add_apply ((hΨ p).mdifferentiableAt (by simp))).trans
    ((congrArg (· + _) (map_zero _)).trans (zero_add _))

/-- The value of a one-form on the velocity of a moving map is smooth. -/
theorem contMDiff_form_velocity : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M =>
    η (Ψ p.1 p.2) fun _ => mfderiv 𝓘(ℝ, ℝ) I' (fun s => Ψ s p.2) p.1 (1 : ℝ) := by
  have h1 := hη.pullback hΨ
  intro p
  have h2 := h1.contMDiffAt_along (f := id) (v := fun _ _ => ((1 : ℝ), (0 : E))) (x₀ := p)
    contMDiffAt_id fun _ => contMDiff_timeField p
  refine h2.congr_of_eventuallyEq (.of_forall fun q => ?_)
  exact congrArg (η (Ψ q.1 q.2)) (funext fun _ => (mfderiv_time hΨ q).symm)

/-- The value of a one-form on the image of a field under a moving map is smooth. -/
theorem contMDiff_form_mfderiv {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiff I I.tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle I M)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M =>
      η (Ψ p.1 p.2) fun _ => mfderiv I I' (Ψ p.1) p.2 (Z p.2) := by
  have h1 := hη.pullback hΨ
  have h3 := contMDiffOn_verticalField (hZ.contMDiffOn (s := univ))
  rw [univ_prod_univ, contMDiffOn_univ] at h3
  intro p
  have h2 := h1.contMDiffAt_along (f := id) (x₀ := p)
    (v := fun (q : ℝ × M) (_ : Fin 1) => (((0 : ℝ), Z q.2) : ℝ × E))
    contMDiffAt_id fun _ => h3 p
  refine h2.congr_of_eventuallyEq (.of_forall fun q => ?_)
  exact congrArg (η (Ψ q.1 q.2)) (funext fun _ => (mfderiv_space hΨ q (Z q.2)).symm)

/-- **The derivative of a one-form that is pulled back by a moving map.** -/
theorem deriv_pullback_sub_frameDeriv {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (t : ℝ)
    (y : M) (k : ι) :
    deriv (fun s => η (Ψ s y) fun _ => mfderiv I I' (Ψ s) y (e k y)) t -
        frameDeriv e k (fun y => η (Ψ t y) fun _ =>
          mfderiv 𝓘(ℝ, ℝ) I' (fun s => Ψ s y) t (1 : ℝ)) y =
      extDeriv I' η (Ψ t y) ![mfderiv 𝓘(ℝ, ℝ) I' (fun s => Ψ s y) t (1 : ℝ),
        mfderiv I I' (Ψ t) y (e k y)] := by
  obtain ⟨c, rfl, hc, hc1⟩ := exists_smooth_curve (I := I) y (e k y)
  let φ (q : ℝ × ℝ) : N := Ψ q.1 (c q.2)
  have hφr {r : ℝ} (hr : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c r) (s : ℝ) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I' ∞ φ (s, r) :=
    (hΨ (s, c r)).comp (s, r) (contDiff_fst.contMDiff.contMDiffAt.prodMk
      (ContMDiffAt.comp (s, r) hr contDiff_snd.contMDiff.contMDiffAt))
  have hφ : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I' ∞ φ q := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c q.2 :=
      (continuous_snd.tendsto (t, (0 : ℝ))).eventually hc
    exact h1.mono fun q hq => hφr hq q.1
  have h1 := extDeriv_apply_surface hφ hη
  have h2 (s : ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I' φ (s, 0) ((0, 1) : ℝ × ℝ) =
      mfderiv I I' (Ψ s) (c 0) (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)) := by
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ => (s, r)) 0
        (ContinuousLinearMap.inr ℝ ℝ ℝ) := (hasFDerivAt_prodMk_right s 0).hasMFDerivAt
    have h4 := HasMFDerivAt.comp (0 : ℝ) ((hφr hc.self_of_nhds s).mdifferentiableAt
      (by simp)).hasMFDerivAt h3
    have h5 : MDifferentiableAt I I' (Ψ s) (c 0) :=
      ((hΨ.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt (x := c 0)).mdifferentiableAt
        (by simp)
    have h6 := HasMFDerivAt.comp (0 : ℝ) h5.hasMFDerivAt
      (hc.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    exact congrArg (fun L : ℝ →L[ℝ] E' => L 1) (hasMFDerivAt_unique h4 h6)
  have h3 {r : ℝ} (hr : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c r) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) I' φ (t, r) ((1, 0) : ℝ × ℝ) =
        mfderiv 𝓘(ℝ, ℝ) I' (fun s => Ψ s (c r)) t (1 : ℝ) := by
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, r)) t
        (ContinuousLinearMap.inl ℝ ℝ ℝ) := (hasFDerivAt_prodMk_left t r).hasMFDerivAt
    have h4 := HasMFDerivAt.comp t ((hφr hr t).mdifferentiableAt (by simp)).hasMFDerivAt h3
    exact congrArg (fun L : ℝ →L[ℝ] E' => L 1) h4.mfderiv.symm
  have h4 : deriv (fun r => η (φ (t, r)) fun _ => mfderiv 𝓘(ℝ, ℝ × ℝ) I' φ (t, r) ((1, 0) : ℝ × ℝ))
      0 = frameDeriv e k (fun y => η (Ψ t y) fun _ =>
        mfderiv 𝓘(ℝ, ℝ) I' (fun s => Ψ s y) t (1 : ℝ)) (c 0) := by
    let F (y : M) : ℝ := η (Ψ t y) fun _ => mfderiv 𝓘(ℝ, ℝ) I' (fun s => Ψ s y) t (1 : ℝ)
    have h5 : (fun r => η (φ (t, r)) fun _ => mfderiv 𝓘(ℝ, ℝ × ℝ) I' φ (t, r) ((1, 0) : ℝ × ℝ))
        =ᶠ[𝓝 0] fun r => F (c r) := by
      filter_upwards [hc] with r hr
      exact congrArg (η (φ (t, r))) (funext fun _ => h3 hr)
    have h6 : MDifferentiableAt I 𝓘(ℝ, ℝ) F (c 0) :=
      (((contMDiff_form_velocity hΨ hη).comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt
        (x := c 0)).mdifferentiableAt (by simp)
    have h7 := HasMFDerivAt.comp (0 : ℝ) h6.hasMFDerivAt
      (hc.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    have h8 : deriv (fun r => F (c r)) 0 = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (F ∘ c) 0 : ℝ →L[ℝ] ℝ) 1 := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [h5.deriv_eq, h8, h7.mfderiv]
    exact congrArg (mfderiv I 𝓘(ℝ, ℝ) F (c 0)) hc1
  rw [← h4]
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · refine congrArg₂ (· - ·) (congrArg (fun f => deriv f t) (funext fun s => ?_)) rfl
    exact congrArg (η (Ψ s (c 0))) (funext fun _ => by rw [h2 s, hc1])
  · refine congrArg (extDeriv I' η (Ψ t (c 0))) ?_
    rw [h2 t, hc1, h3 hc.self_of_nhds]

end Family

end Manifold
