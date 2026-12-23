import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Topology.Plane.LogBranch
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Regular curves in the plane and their defining functions

A set of the plane is a regular curve at a point when it is there the zero set of a smooth function
with a differential that is not zero. Along an arc of such points one smooth function on the plane
defines the set: the directions of the tangent lines have a continuous square root along the arc,
and this orients the local defining functions, which are then added up with a partition.

## Main definitions

* `Canon.PlaneCurves.IsRegularCurveAt`
* `Canon.PlaneCurves.CrossesAt`: two sets are regular curves that cross transversally.

## Main results

* `Canon.PlaneCurves.IsRegularCurveAt.exists_curveChart`
* `Canon.PlaneCurves.CrossesAt.exists_crossChart`
* `Canon.PlaneCurves.exists_arc_definingFunction`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon.PlaneCurves

/-- Near `x` the set is the zero set of a smooth function with non-zero differential at `x`. -/
def IsRegularCurveAt (A : Set ℂ) (x : ℂ) : Prop :=
  ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ q U ∧ A ∩ U = U ∩ q ⁻¹' {0} ∧
    fderiv ℝ q x ≠ 0

/-- Near `x` the two sets are the zero sets of two smooth functions whose differentials at `x`
are independent. -/
def CrossesAt (A B : Set ℂ) (x : ℂ) : Prop :=
  ∃ (q p : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ q U ∧ ContDiffOn ℝ ∞ p U ∧
    A ∩ U = U ∩ q ⁻¹' {0} ∧ B ∩ U = U ∩ p ⁻¹' {0} ∧
    Surjective (fderiv ℝ (fun z => (q z, p z)) x)

variable {A B : Set ℂ} {x : ℂ}

/-- Where two sets cross the first is a regular curve. -/
theorem CrossesAt.left (h : CrossesAt A B x) : IsRegularCurveAt A x := by
  obtain ⟨q, p, U, hU, hx, hq, hp, hA, -, hd⟩ := h
  refine ⟨q, U, hU, hx, hq, hA, fun h0 => ?_⟩
  rw [((hq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).fderiv_prodMk
    ((hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)), h0] at hd
  obtain ⟨v, hv⟩ := hd (1, 0)
  simpa using congrArg Prod.fst hv

/-- Crossing is symmetric. -/
theorem CrossesAt.symm (h : CrossesAt A B x) : CrossesAt B A x := by
  obtain ⟨q, p, U, hU, hx, hq, hp, hA, hB, hd⟩ := h
  refine ⟨p, q, U, hU, hx, hp, hq, hB, hA, fun v => ?_⟩
  rw [((hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).fderiv_prodMk
    ((hq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  rw [((hq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).fderiv_prodMk
    ((hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))] at hd
  obtain ⟨w, hw⟩ := hd v.swap
  exact ⟨w, Prod.ext (congrArg Prod.snd hw) (congrArg Prod.fst hw)⟩

/-- Where two sets cross the second is a regular curve. -/
theorem CrossesAt.right (h : CrossesAt A B x) : IsRegularCurveAt B x := h.symm.left

/-- Smooth coordinates in which crossing curves are the two axes. -/
theorem CrossesAt.exists_crossChart (h : CrossesAt A B x) :
    ∃ ψ : OpenPartialHomeomorph ℂ (ℝ × ℝ), x ∈ ψ.source ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ (∀ z ∈ ψ.source, z ∈ A ↔ (ψ z).1 = 0) ∧
      ∀ z ∈ ψ.source, z ∈ B ↔ (ψ z).2 = 0 := by
  obtain ⟨q, p, U, hU, hx, hq, hp, hA, hB, hd⟩ := h
  obtain ⟨ψ, hxψ, hψU, hψ, hψs, hsymm⟩ :=
    exists_smoothChart hU (hq.prodMk hp) hx
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ (fun z => (q z, p z)) x : ℂ →ₗ[ℝ] ℝ × ℝ))
        (by simp [Complex.finrank_real_complex])).2 hd, hd⟩
  refine ⟨ψ, hxψ, hψs, hsymm, fun z hz => ?_, fun z hz => ?_⟩ <;> rw [hψ hz]
  · exact ⟨fun h => (hA.subset ⟨h, hψU hz⟩).2, fun h => (hA.superset ⟨hψU hz, h⟩).1⟩
  · exact ⟨fun h => (hB.subset ⟨h, hψU hz⟩).2, fun h => (hB.superset ⟨hψU hz, h⟩).1⟩

/-- A local diffeomorphism pulls regular curves back to regular curves. -/
theorem IsRegularCurveAt.preimage {φ : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ φ O) (hx : x ∈ O) (hd : Surjective (fderiv ℝ φ x))
    (h : IsRegularCurveAt A (φ x)) : IsRegularCurveAt (φ ⁻¹' A) x := by
  obtain ⟨q, U, hU, hxU, hq, hA, hq'⟩ := h
  refine ⟨q ∘ φ, O ∩ φ ⁻¹' U, hφ.continuousOn.isOpen_inter_preimage hO hU, ⟨hx, hxU⟩,
    hq.comp (hφ.mono inter_subset_left) fun z hz => hz.2, ?_, fun h0 => hq' ?_⟩
  · ext z
    exact ⟨fun hz => ⟨hz.2, (hA.subset ⟨hz.1, hz.2.2⟩).2⟩,
      fun hz => ⟨(hA.superset ⟨hz.1.2, hz.2⟩).1, hz.1⟩⟩
  · rw [fderiv_comp x ((hq.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
      ((hφ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))] at h0
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := hd v
    exact DFunLike.congr_fun h0 w

/-- A local diffeomorphism pulls crossings back to crossings. -/
theorem CrossesAt.preimage {φ : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ ∞ φ O) (hx : x ∈ O) (hd : Surjective (fderiv ℝ φ x))
    (h : CrossesAt A B (φ x)) : CrossesAt (φ ⁻¹' A) (φ ⁻¹' B) x := by
  obtain ⟨q, p, U, hU, hxU, hq, hp, hA, hB, hqp⟩ := h
  refine ⟨q ∘ φ, p ∘ φ, O ∩ φ ⁻¹' U, hφ.continuousOn.isOpen_inter_preimage hO hU, ⟨hx, hxU⟩,
    hq.comp (hφ.mono inter_subset_left) fun z hz => hz.2,
    hp.comp (hφ.mono inter_subset_left) fun z hz => hz.2, ?_, ?_, ?_⟩
  · ext z
    exact ⟨fun hz => ⟨hz.2, (hA.subset ⟨hz.1, hz.2.2⟩).2⟩,
      fun hz => ⟨(hA.superset ⟨hz.1.2, hz.2⟩).1, hz.1⟩⟩
  · ext z
    exact ⟨fun hz => ⟨hz.2, (hB.subset ⟨hz.1, hz.2.2⟩).2⟩,
      fun hz => ⟨(hB.superset ⟨hz.1.2, hz.2⟩).1, hz.1⟩⟩
  · rw [show (fun z => ((q ∘ φ) z, (p ∘ φ) z)) = (fun z => (q z, p z)) ∘ φ from rfl, fderiv_comp x
      (((hq.prodMk hp).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
      ((hφ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))]
    exact hqp.comp hd

/-- Smooth coordinates in which a regular curve is an axis. -/
theorem IsRegularCurveAt.exists_curveChart (h : IsRegularCurveAt A x) :
    ∃ ψ : OpenPartialHomeomorph ℂ (ℝ × ℝ), x ∈ ψ.source ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ ∀ z ∈ ψ.source, z ∈ A ↔ (ψ z).1 = 0 := by
  obtain ⟨q, U, hU, hx, hq, hA, hd⟩ := h
  set L := fderiv ℝ q x
  let ℓ : ℂ →L[ℝ] ℝ := L 1 • imCLM - L I • reCLM
  have hF : HasFDerivAt (fun z => (q z, ℓ z)) (L.prod ℓ) x :=
    ((hq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.prodMk
      ℓ.hasFDerivAt
  have hinj : Injective (L.prod ℓ) := (injective_iff_map_eq_zero _).2 fun v h => by
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    rw [show v = v.re • (1 : ℂ) + v.im • I by simp, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul] at h1
    simp only [ℓ, sub_apply, smul_apply, imCLM_apply, reCLM_apply, smul_eq_mul] at h2
    have hne : 0 < L 1 ^ 2 + L I ^ 2 := by
      by_contra! hle
      refine hd (ContinuousLinearMap.ext fun w => ?_)
      have e1 : L 1 = 0 := by nlinarith [sq_nonneg (L 1), sq_nonneg (L I)]
      have e2 : L I = 0 := by nlinarith [sq_nonneg (L 1), sq_nonneg (L I)]
      rw [show w = w.re • (1 : ℂ) + w.im • I by simp, map_add, map_smul, map_smul, e1, e2]
      simp
    have e1 : v.re * (L 1 ^ 2 + L I ^ 2) = 0 := by linear_combination L 1 * h1 - L I * h2
    have e2 : v.im * (L 1 ^ 2 + L I ^ 2) = 0 := by linear_combination L I * h1 + L 1 * h2
    exact Complex.ext ((mul_eq_zero.1 e1).resolve_right hne.ne')
      ((mul_eq_zero.1 e2).resolve_right hne.ne')
  obtain ⟨ψ, hxψ, hψU, hψ, hψs, hsymm⟩ :=
    exists_smoothChart hU (hq.prodMk ℓ.contDiff.contDiffOn) hx (by
      rw [hF.fderiv]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (L.prod ℓ : ℂ →ₗ[ℝ] ℝ × ℝ)) (by simp [Complex.finrank_real_complex])).1 hinj⟩)
  refine ⟨ψ, hxψ, hψs, hsymm, fun z hz => ?_⟩
  rw [hψ hz]
  exact ⟨fun hzA => (hA.subset ⟨hzA, hψU hz⟩).2, fun hz0 => (hA.superset ⟨hψU hz, hz0⟩).1⟩

/-- The tangent vector of the axis of a chart. -/
private def tangentOf (ψ : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (z : ℂ) : ℂ :=
  fderiv ℝ ψ.symm (ψ z) (0, 1)

private lemma fderiv_comp_tangentOf {ψ : OpenPartialHomeomorph ℂ (ℝ × ℝ)}
    (hψ : ContDiffOn ℝ ∞ ψ ψ.source) (hψ' : ContDiffOn ℝ ∞ ψ.symm ψ.target) {z : ℂ}
    (hz : z ∈ ψ.source) (v : ℝ × ℝ) :
    fderiv ℝ ψ z (fderiv ℝ ψ.symm (ψ z) v) = v := by
  have h2 := ((hψ'.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hz))).differentiableAt
    (by simp)).hasFDerivAt
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ z) (ψ.symm (ψ z)) := by
    rw [ψ.left_inv hz]
    exact ((hψ.contDiffAt (ψ.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun ((h1.comp (ψ z) h2).unique ((hasFDerivAt_id (ψ z)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (ψ.open_target.mem_nhds (ψ.map_source hz)) fun p hp =>
      ψ.right_inv hp))) v

/-- A function that vanishes on the axis of a chart kills its tangent vector. -/
private lemma fderiv_tangentOf_eq_zero {ψ : OpenPartialHomeomorph ℂ (ℝ × ℝ)}
    (hψ' : ContDiffOn ℝ ∞ ψ.symm ψ.target) {g : ℂ → ℝ} {z : ℂ} (hz : z ∈ ψ.source)
    (h0 : (ψ z).1 = 0) (hg : DifferentiableAt ℝ g z)
    (hgA : ∀ᶠ w in 𝓝 z, (ψ w).1 = 0 → g w = 0) :
    fderiv ℝ g z (tangentOf ψ z) = 0 := by
  set s₀ := (ψ z).2
  have hp : ψ z = (0, s₀) := Prod.ext h0 rfl
  have hmem : ((0 : ℝ), s₀) ∈ ψ.target := hp ▸ ψ.map_source hz
  have h2 := ((hψ'.contDiffAt (ψ.open_target.mem_nhds hmem)).differentiableAt
    (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0, 1) : ℝ × ℝ) s₀ :=
    (hasDerivAt_const s₀ (0 : ℝ)).prodMk (hasDerivAt_id s₀)
  have hz' : ψ.symm (0, s₀) = z := hp ▸ ψ.left_inv hz
  have hg' : HasFDerivAt g (fderiv ℝ g z) (ψ.symm (0, s₀)) := by
    rw [hz']
    exact hg.hasFDerivAt
  have h := (hg'.comp_hasDerivAt s₀ (h2.comp_hasDerivAt s₀ hline))
  have he : (g ∘ fun s : ℝ => ψ.symm (0, s)) =ᶠ[𝓝 s₀] fun _ => 0 := by
    have hc : ContinuousAt (fun s : ℝ => ψ.symm (0, s)) s₀ :=
      (ψ.continuousAt_symm hmem).comp (Continuous.prodMk_right (0 : ℝ)).continuousAt
    have hev : ∀ᶠ w in 𝓝 (ψ.symm (0, s₀)), (ψ w).1 = 0 → g w = 0 := by rwa [hz']
    filter_upwards [hc.eventually hev,
      (Continuous.prodMk_right (0 : ℝ)).continuousAt.preimage_mem_nhds
      (ψ.open_target.mem_nhds hmem)] with s hs hst
    exact hs (by rw [ψ.right_inv hst])
  simpa [tangentOf, hp, comp_def] using
    h.unique ((hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq he)

/-- A function that vanishes on a regular curve and has non-zero differential at a point of it
vanishes near the point on the curve only. -/
theorem eventually_mem_of_eq_zero (h : IsRegularCurveAt A x) {f : ℂ → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hfA : ∀ z ∈ A, f z = 0) (hx : x ∈ A) (hd : fderiv ℝ f x ≠ 0) :
    ∀ᶠ z in 𝓝 x, f z = 0 → z ∈ A := by
  obtain ⟨ψ, hxψ, hψ, hψ', hψA⟩ := h.exists_curveChart
  have hp₀ : ψ x = (0, (ψ x).2) := Prod.ext ((hψA x hxψ).1 hx) rfl
  set g : ℝ × ℝ → ℝ := f ∘ ψ.symm
  have hg : ContDiffAt ℝ ∞ g (ψ x) :=
    ContDiffAt.comp (ψ x) (by rwa [ψ.left_inv hxψ])
      (hψ'.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hxψ)))
  have hd' : fderiv ℝ g (ψ x) (1, 0) ≠ 0 := fun h0 => hd <| by
    have hc : HasFDerivAt g ((fderiv ℝ f x).comp (fderiv ℝ ψ.symm (ψ x))) (ψ x) := by
      refine HasFDerivAt.comp (g := f) (ψ x) ?_ ((hψ'.contDiffAt (ψ.open_target.mem_nhds
        (ψ.map_source hxψ))).differentiableAt (by simp)).hasFDerivAt
      rw [ψ.left_inv hxψ]
      exact (hf.differentiableAt (by simp)).hasFDerivAt
    rw [hc.fderiv] at h0
    have h1 : fderiv ℝ f x (fderiv ℝ ψ.symm (ψ x) (0, 1)) = 0 :=
      fderiv_tangentOf_eq_zero hψ' hxψ ((hψA x hxψ).1 hx) (hf.differentiableAt (by simp))
        (Filter.eventually_of_mem (ψ.open_source.mem_nhds hxψ) fun w hw h' =>
          hfA w ((hψA w hw).2 h'))
    have hinj : Injective (fderiv ℝ ψ.symm (ψ x)) :=
      Function.LeftInverse.injective (fderiv_comp_tangentOf hψ hψ' hxψ)
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ ψ.symm (ψ x) : ℝ × ℝ →ₗ[ℝ] ℂ))
      (by simp [Complex.finrank_real_complex])).1 hinj w
    show fderiv ℝ f x (fderiv ℝ ψ.symm (ψ x) v) = 0
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      map_smul, map_add, map_smul, map_smul]
    simp only [ContinuousLinearMap.coe_comp, comp_apply] at h0
    simp [h0, h1]
  have hev : ∀ᶠ p in 𝓝 (ψ x), p ∈ ψ.target ∧ DifferentiableAt ℝ g p ∧
      fderiv ℝ g p (1, 0) ≠ 0 := by
    refine (ψ.open_target.eventually_mem (ψ.map_source hxψ)).and
      (((((hg.of_le (m := 1) (by simp)).eventually (by simp)).mono
        fun p hp => hp.differentiableAt (by simp))).and ?_)
    exact ((hg.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).eventually_ne hd'
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [ψ.open_source.mem_nhds hxψ,
    (ψ.continuousAt hxψ).preimage_mem_nhds (ball_mem_nhds _ hr)] with z hz hzr hfz
  rw [hψA z hz]
  by_contra hne
  have hzr' : ψ z ∈ ball (ψ x) r := hzr
  have hseg : ∀ a ∈ uIcc (0 : ℝ) (ψ z).1, (a, (ψ z).2) ∈ ball (ψ x) r := fun a ha => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hzr' ⊢
    refine ⟨lt_of_le_of_lt ?_ hzr'.1, hzr'.2⟩
    rw [hp₀]
    simpa [Real.dist_eq] using abs_sub_left_of_mem_uIcc ha
  have h0 : g (0, (ψ z).2) = 0 := by
    have ht := (hball _ (hseg 0 left_mem_uIcc)).1
    exact hfA _ ((hψA _ (ψ.map_target ht)).2 (by rw [ψ.right_inv ht]))
  have h1 : g ((ψ z).1, (ψ z).2) = 0 := by simp [g, ψ.left_inv hz, hfz]
  have hder : ∀ a ∈ uIcc (0 : ℝ) (ψ z).1,
      HasDerivAt (fun a => g (a, (ψ z).2)) (fderiv ℝ g (a, (ψ z).2) (1, 0)) a := fun a ha =>
    (hball _ (hseg a ha)).2.1.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a (ψ z).2))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [uIcc_of_ge hlt.le] at hder hseg
    obtain ⟨a, ha, he⟩ := exists_hasDerivAt_eq_zero hlt
      (fun a ha => (hder a ha).continuousAt.continuousWithinAt) (h1.trans h0.symm)
      fun a ha => hder a (Ioo_subset_Icc_self ha)
    exact (hball _ (hseg a (Ioo_subset_Icc_self ha))).2.2 he
  · rw [uIcc_of_le hlt.le] at hder hseg
    obtain ⟨a, ha, he⟩ := exists_hasDerivAt_eq_zero hlt
      (fun a ha => (hder a ha).continuousAt.continuousWithinAt) (h0.trans h1.symm)
      fun a ha => hder a (Ioo_subset_Icc_self ha)
    exact (hball _ (hseg a (Ioo_subset_Icc_self ha))).2.2 he

/-- **Defining functions along arcs**: along an arc of regular points of a set, one smooth function
on the plane with non-zero differential on the arc defines the set nearby, and it vanishes on the
whole set. -/
theorem exists_arc_definingFunction {e : ℝ → ℂ} (he : ContinuousOn e (Icc 0 1))
    (hei : InjOn e (Icc 0 1)) (heA : MapsTo e (Icc 0 1) A)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt A (e t)) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z ∈ A, f z = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ f (e t) ≠ 0 ∧ ∀ᶠ z in 𝓝 (e t), f z = 0 → z ∈ A := by
  classical
  choose ψ hmem hψ hψ' hψA using fun t : Icc (0 : ℝ) 1 => (hreg t t.2).exists_curveChart
  set τ : Icc (0 : ℝ) 1 → ℂ → ℂ := fun t z => tangentOf (ψ t) z
  have hτne : ∀ t, ∀ z ∈ (ψ t).source, τ t z ≠ 0 := fun t z hz h => by
    have := fderiv_comp_tangentOf (hψ t) (hψ' t) hz ((0, 1) : ℝ × ℝ)
    rw [show fderiv ℝ (ψ t).symm (ψ t z) (0, 1) = 0 from h, map_zero] at this
    exact zero_ne_one (congrArg Prod.snd this)
  have hτc : ∀ t, ContinuousOn (τ t) (ψ t).source := fun t =>
    (((hψ' t).continuousOn_fderiv_of_isOpen (ψ t).open_target (by simp)).comp
      (ψ t).continuousOn fun z hz => (ψ t).map_source hz).clm_apply continuousOn_const
  -- the tangent lines agree
  have hpar : ∀ t t', ∀ z ∈ A, z ∈ (ψ t).source → z ∈ (ψ t').source →
      ∃ k : ℝ, τ t' z = k • τ t z := fun t t' z hzA hz hz' => by
    have hd := ((hψ t).contDiffAt ((ψ t).open_source.mem_nhds hz)).differentiableAt (by simp)
    have h0 : fderiv ℝ (fun w => (ψ t w).1) z (τ t' z) = 0 := by
      refine fderiv_tangentOf_eq_zero (hψ' t') hz' ((hψA t' z hz').1 hzA) hd.fst ?_
      filter_upwards [(ψ t).open_source.mem_nhds hz, (ψ t').open_source.mem_nhds hz'] with w hw hw'
      exact fun h => (hψA t w hw).1 ((hψA t' w hw').2 h)
    rw [hd.hasFDerivAt.fst.fderiv] at h0
    refine ⟨(fderiv ℝ (ψ t) z (τ t' z)).2, ?_⟩
    have hinj : Injective (fderiv ℝ (ψ t) z) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ (ψ t) z : ℂ →ₗ[ℝ] ℝ × ℝ))
        (by simp [Complex.finrank_real_complex])).2 fun v =>
          ⟨_, fderiv_comp_tangentOf (hψ t) (hψ' t) hz v⟩
    refine hinj ?_
    rw [map_smul, show fderiv ℝ (ψ t) z (τ t z) = (0, 1) from
      fderiv_comp_tangentOf (hψ t) (hψ' t) hz _]
    exact Prod.ext (by simpa using h0) (by simp)
  -- the squared direction
  set D : ℝ → ℂ := fun s => if h : s ∈ Icc (0 : ℝ) 1 then
    (τ ⟨s, h⟩ (e s) / ‖τ ⟨s, h⟩ (e s)‖) ^ 2 else 1
  have hDloc : ∀ t : Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ (ψ t).source →
      D s = (τ t (e s) / ‖τ t (e s)‖) ^ 2 := fun t s hs hst => by
    simp only [D, dif_pos hs]
    obtain ⟨k, hk⟩ := hpar t ⟨s, hs⟩ _ (heA hs) hst (hmem ⟨s, hs⟩)
    have hk0 : k ≠ 0 := fun h => hτne ⟨s, hs⟩ _ (hmem ⟨s, hs⟩) (by rw [hk, h, zero_smul])
    rw [hk, norm_smul, real_smul, Real.norm_eq_abs, ofReal_mul, div_pow, div_pow, mul_pow, mul_pow,
      ← ofReal_pow |k|, sq_abs, ofReal_pow, mul_div_mul_left]
    exact pow_ne_zero 2 (ofReal_ne_zero.2 hk0)
  have hD : ContinuousOn D (Icc 0 1) := fun s hs => by
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun r =>
      (τ ⟨s, hs⟩ (e r) / ‖τ ⟨s, hs⟩ (e r)‖) ^ 2) ?_ ?_ (hDloc _ s hs (hmem ⟨s, hs⟩))
    · have hc : ContinuousWithinAt (fun r => τ ⟨s, hs⟩ (e r)) (Icc 0 1) s :=
        ((hτc ⟨s, hs⟩).continuousAt ((ψ _).open_source.mem_nhds (hmem ⟨s, hs⟩)))
          |>.comp_continuousWithinAt (he s hs)
      refine (hc.div (continuous_ofReal.continuousAt.comp_continuousWithinAt hc.norm) ?_).pow 2
      simpa using hτne _ _ (hmem ⟨s, hs⟩)
    · filter_upwards [(he s hs).preimage_mem_nhdsWithin
        ((ψ ⟨s, hs⟩).open_source.mem_nhds (hmem ⟨s, hs⟩)), self_mem_nhdsWithin] with r hr hr'
      exact hDloc _ r hr' hr
  have hDne : ∀ s ∈ Icc (0 : ℝ) 1, D s ≠ 0 := fun s hs => by
    simp only [D, dif_pos hs]
    simpa using hτne _ _ (hmem ⟨s, hs⟩)
  obtain ⟨θ, hθ, hθe⟩ := hasLogOn_of_convex (convex_Icc (0 : ℝ) 1) hD hDne
  set σ : ℝ → ℂ := fun s => exp (θ s / 2)
  have hσc : ContinuousOn σ (Icc 0 1) := (hθ.div_const 2).cexp
  have hσne : ∀ s, σ s ≠ 0 := fun s => exp_ne_zero _
  have hσ : ∀ t : Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ (ψ t).source →
      ∃ k : ℝ, σ s = k • τ t (e s) := fun t s hs hst => by
    have hsq : σ s ^ 2 = (τ t (e s) / ‖τ t (e s)‖) ^ 2 := by
      rw [sq, ← exp_add, add_halves, hθe s hs, hDloc t s hs hst]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact ⟨‖τ t (e s)‖⁻¹, by rw [h, real_smul, ofReal_inv]; ring⟩
    · exact ⟨-‖τ t (e s)‖⁻¹, by rw [h, real_smul, ofReal_neg, ofReal_inv]; ring⟩
  -- a signed function about each point
  set lin : Icc (0 : ℝ) 1 → ℂ → ℂ →L[ℝ] ℝ := fun t z => fderiv ℝ (fun w => (ψ t w).1) z
  have hlinσ : ∀ t : Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ (ψ t).source →
      lin t (e s) (σ s) = 0 := fun t s hs hst => by
    obtain ⟨k, hk⟩ := hσ t s hs hst
    rw [hk, map_smul, fderiv_tangentOf_eq_zero (hψ' t) hst ((hψA t _ hst).1 (heA hs))
      (((hψ t).contDiffAt ((ψ t).open_source.mem_nhds hst)).differentiableAt (by simp)).fst
      (Eventually.of_forall fun _ h => h), smul_zero]
  have hlinI : ∀ t : Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ (ψ t).source → ∀ w : ℂ,
      lin t (e s) w = (w / σ s).im * lin t (e s) (I * σ s) := fun t s hs hst w => by
    have : w = (w / σ s).re • σ s + (w / σ s).im • (I * σ s) := by
      rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im,
        div_mul_cancel₀ _ (hσne s)]
    conv_lhs => rw [this, map_add, map_smul, map_smul, hlinσ t s hs hst]
    simp
  have hpos : ∀ t : Icc (0 : ℝ) 1, lin t (e t) (I * σ t) ≠ 0 := fun t h => by
    have hd := ((hψ t).contDiffAt ((ψ t).open_source.mem_nhds (hmem t))).differentiableAt
      (by simp)
    have h1 : lin t (e t) (fderiv ℝ (ψ t).symm (ψ t (e t)) (1, 0)) = 0 := by
      rw [hlinI t t t.2 (hmem t), h, mul_zero]
    rw [show lin t (e t) = _ from hd.hasFDerivAt.fst.fderiv] at h1
    simp [fderiv_comp_tangentOf (hψ t) (hψ' t) (hmem t)] at h1
  set ε : Icc (0 : ℝ) 1 → ℝ := fun t => lin t (e t) (I * σ t)
  have hlinc : ∀ t, ContinuousOn (fun z => lin t z (I * σ t)) (ψ t).source := fun t =>
    (((hψ t).fst).continuousOn_fderiv_of_isOpen (ψ t).open_source (by simp)).clm_apply
      continuousOn_const
  set bad : Icc (0 : ℝ) 1 → Set ℂ := fun t =>
    e '' (Icc 0 1 ∩ {s | ((I * σ t) / σ s).im ≤ 0})
  have hbad : ∀ t, IsClosed (bad t) := fun t => by
    have hc : ContinuousOn (fun s => ((I * σ t) / σ s).im) (Icc 0 1) :=
      continuous_im.comp_continuousOn (continuousOn_const.div hσc fun s _ => hσne s)
    exact ((isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left)
        |>.image_of_continuousOn
        (he.mono inter_subset_left)).isClosed
  set V : Icc (0 : ℝ) 1 → Set ℂ := fun t =>
    ((ψ t).source ∩ (fun z => ε t * lin t z (I * σ t)) ⁻¹' Ioi 0) \ bad t
  have hVo : ∀ t, IsOpen (V t) := fun t =>
    ((continuousOn_const.mul (hlinc t)).isOpen_inter_preimage (ψ t).open_source isOpen_Ioi).sdiff
      (hbad t)
  have hgood : ∀ t : Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ V t →
      0 < ε t * lin t (e s) (I * σ s) := fun t s hs ⟨⟨hst, hp⟩, hb⟩ => by
    have him : 0 < ((I * σ t) / σ s).im := not_le.1 fun h => hb ⟨s, ⟨hs, h⟩, rfl⟩
    have hp' : 0 < ε t * lin t (e s) (I * σ t) := hp
    rw [hlinI t s hs hst, mul_left_comm] at hp'
    exact (pos_iff_pos_of_mul_pos hp').1 him
  have hemem : ∀ t : Icc (0 : ℝ) 1, e t ∈ V t := fun t => by
    refine ⟨⟨hmem t, mul_self_pos.2 (hpos t)⟩, ?_⟩
    rintro ⟨s, ⟨hs, hle⟩, hse⟩
    obtain rfl := hei hs t.2 hse
    exact (show ¬((I * σ t) / σ t).im ≤ 0 by simp [hσne]) hle
  -- finitely many bumps
  choose χ hχ hχ1 hχc hχV using fun t => exists_contDiff_bump (E := ℂ) isCompact_singleton (hVo t)
    (singleton_subset_iff.2 (hemem t))
  have hone : ∀ t : Icc (0 : ℝ) 1, {z | χ t z = 1} ∈ 𝓝 (e t) := fun t => by
    simpa [nhdsSet_singleton, Filter.Eventually] using hχ1 t
  obtain ⟨F, hF⟩ := (isCompact_Icc.image_of_continuousOn he).elim_finite_subcover
    (fun t : Icc (0 : ℝ) 1 => interior {z | χ t z = 1}) (fun t => isOpen_interior)
    fun z ⟨s, hs, hz⟩ =>
      mem_iUnion.2 ⟨⟨s, hs⟩, hz ▸ mem_interior_iff_mem_nhds.2 (hone ⟨s, hs⟩)⟩
  set g : Icc (0 : ℝ) 1 → ℂ → ℝ := fun t z => χ t z ^ 2 * ε t * (ψ t z).1
  have hsub : ∀ t, tsupport (χ t) ⊆ (ψ t).source := fun t z hz => ((hχV t) hz).1.1
  have hg : ∀ t, ContDiff ℝ ∞ (g t) := fun t => contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport (χ t)
    · exact (((hχ t).pow 2).mul contDiff_const).contDiffAt.mul
        ((hψ t).fst.contDiffAt ((ψ t).open_source.mem_nhds (hsub t hz)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
      simp [g, image_eq_zero_of_notMem_tsupport hw]
  have hgA : ∀ t, ∀ z ∈ A, g t z = 0 := fun t z hz => by
    by_cases h : z ∈ tsupport (χ t)
    · simp [g, (hψA t z (hsub t h)).1 hz]
    · simp [g, image_eq_zero_of_notMem_tsupport h]
  set f : ℂ → ℝ := fun z => ∑ t ∈ F, g t z
  have hf : ContDiff ℝ ∞ f := ContDiff.sum fun t _ => hg t
  have hfA : ∀ z ∈ A, f z = 0 := fun z hz => Finset.sum_eq_zero fun t _ => hgA t z hz
  have hfd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ f (e s) (I * σ s) := fun s hs => by
    rw [show f = ∑ t ∈ F, g t from funext fun z => (Finset.sum_apply z F g).symm,
      fderiv_sum fun t _ => ((hg t).differentiable (by simp)).differentiableAt]
    rw [sum_apply]
    have hterm : ∀ t ∈ F, fderiv ℝ (g t) (e s) (I * σ s) =
        χ t (e s) ^ 2 * (ε t * lin t (e s) (I * σ s)) := fun t _ => by
      by_cases h : e s ∈ tsupport (χ t)
      · have hd := ((((hχ t).pow 2).mul contDiff_const).differentiable (by simp)
          (e s)).hasFDerivAt.mul (((hψ t).fst.contDiffAt ((ψ t).open_source.mem_nhds
            (hsub t h))).differentiableAt (by simp)).hasFDerivAt (c := fun z => χ t z ^ 2 * ε t)
        rw [show g t = (fun z => χ t z ^ 2 * ε t) * fun z => (ψ t z).1 from rfl, hd.fderiv]
        simp [(hψA t _ (hsub t h)).1 (heA hs), lin, mul_assoc]
      · have : g t =ᶠ[𝓝 (e s)] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with w hw
          simp [g, image_eq_zero_of_notMem_tsupport hw]
        simp [this.fderiv_eq, image_eq_zero_of_notMem_tsupport h]
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨t, htF, ht⟩ := mem_iUnion₂.1 (hF (mem_image_of_mem e hs))
    have h1 : χ t (e s) = 1 := interior_subset (s := {z | χ t z = 1}) ht
    refine Finset.sum_pos' (fun u _ => ?_) ⟨t, htF, ?_⟩
    · by_cases h : e s ∈ tsupport (χ u)
      · exact mul_nonneg (sq_nonneg _) (hgood u s hs (hχV u h)).le
      · simp [image_eq_zero_of_notMem_tsupport h]
    · rw [h1, one_pow, one_mul]
      exact hgood t s hs (hχV t (subset_tsupport _ (by simp [h1])))
  refine ⟨f, hf, hfA, fun s hs => ⟨fun h => (hfd s hs).ne' (by simp [h]), ?_⟩⟩
  exact eventually_mem_of_eq_zero (hreg s hs) hf.contDiffAt hfA (heA hs)
    fun h => (hfd s hs).ne' (by simp [h])

end Canon.PlaneCurves

end
