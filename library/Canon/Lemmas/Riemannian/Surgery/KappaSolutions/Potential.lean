/-
Potentials of parallel unit fields and their continuation over a simply connected manifold.
-/
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.ProductBoxes
import Canon.Lemmas.Riemannian.ThreeDim.Curvature
import Canon.Lemmas.Topology.GermContinuation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Potentials of parallel unit fields

A potential of a family of metrics is a function that has, for each of them, vanishing Hessian and
gradient of length one.  In dimension three the gradient spans the null line of the curvature where
the scalar curvature is not zero, so two potentials differ near each point by a sign and a
constant; on a simply connected manifold local potentials therefore continue to a global one.

* `Riemannian.IsPotentialIn`, `Riemannian.IsPotentialAt`: potentials in coordinates and near a
  point.
* `Riemannian.isPotentialAt_of_chart`: one chart suffices.
* `Riemannian.IsPotentialAt.eventually_eq_add`: uniqueness up to a sign and a constant.
* `Riemannian.exists_forall_isPotentialAt`: the global potential.
* `Riemannian.isParallelPotential_of_forall_isPotentialAt`: it is a parallel potential of the flow.
-/

open Bundle Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

/-- At `y` the function `f` has vanishing Hessian and gradient of length one for `G`. -/
def IsPotentialIn {n : ℕ} (G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (f : Space n → ℝ)
    (y : Space n) : Prop :=
  (∀ u v, fderiv ℝ (fderiv ℝ f) y u v = fderiv ℝ f y (christoffel G y u v)) ∧
    ∃ T, G y T T = 1 ∧ ∀ v, G y T v = fderiv ℝ f y v

/-- Potentials pull back along isometries of coordinates. -/
theorem IsPotentialIn.pullback {n : ℕ} {G G' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {U U' : Set (Space n)} {τ : Space n → Space n} {f : Space n → ℝ} {y : Space n}
    (hm : IsMetricOn G U) (hm' : IsMetricOn G' U') (hy : y ∈ U) (hy' : τ y ∈ U')
    (hτ : ContDiffAt ℝ ∞ τ y) (hp : PullsBackNear G G' τ y) (hf : ContDiffAt ℝ ∞ f (τ y))
    (h : IsPotentialIn G' f (τ y)) : IsPotentialIn G (f ∘ τ) y := by
  obtain ⟨hh, T, hTT, hT⟩ := h
  have hτd : HasFDerivAt τ (fderiv ℝ τ y) y := (hτ.differentiableAt (by simp)).hasFDerivAt
  have hd : fderiv ℝ (f ∘ τ) y = (fderiv ℝ f (τ y)).comp (fderiv ℝ τ y) :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp y hτd).fderiv
  refine ⟨fun u v => ?_, ?_⟩
  · have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
      ((hτ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (τ y)) (τ y) :=
      ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have hev : fderiv ℝ (f ∘ τ) =ᶠ[𝓝 y] fun z => (fderiv ℝ f (τ z)).comp (fderiv ℝ τ z) := by
      filter_upwards [(hτ.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp),
        hτd.continuousAt.eventually ((hf.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually
          (by simp))] with z hz hz'
      exact fderiv_comp z (hz'.differentiableAt (by simp)) (hz.differentiableAt (by simp))
    rw [(((h3.comp y hτd).clm_comp h2).congr_of_eventuallyEq hev).fderiv, hd]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, comp_apply]
    rw [hh, fderiv_christoffel hm hm' hy hy' (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp, map_add]
  · obtain ⟨S, hS⟩ := surjective_fderiv_of_pullsBack hm hy hp T
    refine ⟨S, ?_, fun v => ?_⟩
    · rw [hp.self_of_nhds, hS, hTT]
    · rw [hp.self_of_nhds, hS, hT, hd]
      rfl

/-- Where the curvature is annihilated by a vector and the scalar curvature is not zero, every
vector that annihilates it is a multiple of the first. -/
theorem IsMetricOn.eq_smul_of_curvature_null
    {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y T S : Space 3}
    (h : IsMetricOn g U) (hy : y ∈ U) (hR : Coord.scal g y ≠ 0) (hT : T ≠ 0)
    (hTR : ∀ u v w, g y (curvature g y u v w) T = 0)
    (hSR : ∀ u v w, g y (curvature g y u v w) S = 0) :
    S = (g y T S / g y T T) • T := by
  set c := g y T S / g y T T
  by_contra hne
  set S' := S - c • T
  have hS' : S' ≠ 0 := sub_ne_zero.2 hne
  have hTT : 0 < g y T T := h.pos y hy T hT
  have hSS : 0 < g y S' S' := h.pos y hy S' hS'
  have hTS : g y T S' = 0 := by
    simp only [S', c, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have hS'R : ∀ u v w, g y (curvature g y u v w) S' = 0 := fun u v w => by
    simp [S', map_sub, map_smul, hTR, hSR]
  obtain ⟨b, hb⟩ := h.exists_orthogonal_basis y
  have hric : ∀ X, (∀ u v w, g y (curvature g y u v w) X = 0) → ricci g y X X = 0 := fun X hX => by
    rw [h.ricci_eq_sum hy b hb]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h.apply_curvature_swap hy, hX, neg_zero, zero_div]
  have key := ThreeDim.curvature_eq_ricci h hy b hb T S' S' T
  rw [hTR, hric T hTR, hric S' hS'R, h.symm y S' T, hTS, ← h.scal_eq_sum hy b hb] at key
  refine hR ?_
  have hne' : g y S' S' * g y T T ≠ 0 := mul_ne_zero hSS.ne' hTT.ne'
  by_contra hR'
  exact mul_ne_zero (div_ne_zero hR' two_ne_zero) hne' (by linarith)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {ι : Type*}
  {g : ι → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {φ ψ : M → ℝ} {x : M}

/-- Near `x` the function is a potential of every metric of the family. -/
def IsPotentialAt (g : ι → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (φ : M → ℝ) (x : M) : Prop :=
  ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ z ∧ ∀ i,
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, z ∈ e.source →
      IsPotentialIn (chartMetric (g i).inner e) (φ ∘ e.symm) (e z)

/-- The property depends only on the germ. -/
theorem IsPotentialAt.congr (h : IsPotentialAt g φ x) (he : φ =ᶠ[𝓝 x] ψ) :
    IsPotentialAt g ψ x := by
  filter_upwards [h, he.eventually_nhds] with z ⟨hd, hz⟩ hez
  refine ⟨hd.congr_of_eventuallyEq (EventuallyEq.symm hez), fun i e he' hze => ?_⟩
  obtain ⟨hh, T, hTT, hT⟩ := hz i e he' hze
  have hev : φ ∘ e.symm =ᶠ[𝓝 (e z)] ψ ∘ e.symm := by
    have := (e.symm.continuousAt (e.map_source hze)).tendsto
    rw [e.left_inv hze] at this
    exact this.eventually hez
  refine ⟨fun u v => ?_, T, hTT, fun v => ?_⟩
  · rw [← hev.fderiv.fderiv_eq, ← hev.fderiv_eq]
    exact hh u v
  · rw [← hev.fderiv_eq]
    exact hT v

/-- A potential up to a sign and a constant is a potential. -/
theorem IsPotentialAt.sign_mul_add (h : IsPotentialAt g φ x) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (c : ℝ) : IsPotentialAt g (fun z => s * φ z + c) x := by
  filter_upwards [h] with z ⟨hd, hz⟩
  refine ⟨(contMDiffAt_const.mul hd).add contMDiffAt_const, fun i e he hze => ?_⟩
  obtain ⟨hh, T, hTT, hT⟩ := hz i e he hze
  have hfun : (fun z => s * φ z + c) ∘ e.symm = fun y => s • (φ ∘ e.symm) y + c := rfl
  have hd1 : fderiv ℝ ((fun z => s * φ z + c) ∘ e.symm) = s • fderiv ℝ (φ ∘ e.symm) := by
    rw [hfun]
    funext y
    rw [fderiv_add_const]
    exact congrFun (fderiv_const_smul_field s) y
  have hd2 : fderiv ℝ (s • fderiv ℝ (φ ∘ e.symm)) (e z) =
      s • fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e z) := congrFun (fderiv_const_smul_field s) _
  refine ⟨fun u v => ?_, s • T, ?_, fun v => ?_⟩
  · rw [hd1, hd2]
    simp only [smul_apply, Pi.smul_apply, hh]
  · simp only [map_smul, smul_apply, smul_eq_mul, hTT]
    rcases hs with rfl | rfl <;> norm_num
  · rw [hd1]
    simp only [map_smul, smul_apply, Pi.smul_apply, hT]

/-- **One chart suffices**: a function that is a potential in one chart on an open set gives a
potential at the points there. -/
theorem isPotentialAt_of_chart {e₀ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he₀ : e₀ ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {V : Set (Space n)} (hV : IsOpen V)
    (hVt : V ⊆ e₀.target) {f : Space n → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (h : ∀ i, ∀ y ∈ V, IsPotentialIn (chartMetric (g i).inner e₀) f y) {y : Space n} (hy : y ∈ V) :
    IsPotentialAt g (f ∘ e₀) (e₀.symm y) := by
  have hmem : e₀.source ∩ e₀ ⁻¹' V ∈ 𝓝 (e₀.symm y) :=
    (e₀.isOpen_inter_preimage hV).mem_nhds ⟨e₀.map_target (hVt hy), by
      rwa [mem_preimage, e₀.right_inv (hVt hy)]⟩
  filter_upwards [hmem] with z ⟨hze₀, hzV⟩
  refine ⟨(hf.contDiffAt (hV.mem_nhds hzV)).contMDiffAt.comp z
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he₀) hze₀),
    fun i e he hze => ?_⟩
  have hl : e.symm (e z) = z := e.left_inv hze
  have hp := pullsBackNear_chartMetric (g i) he he₀ (e.map_source hze) (by rwa [hl])
  have hτ := contDiffAt_transition he he₀ (e.map_source hze) (by rwa [hl])
  have hτz : (e₀ ∘ e.symm) (e z) = e₀ z := congrArg e₀ hl
  have := IsPotentialIn.pullback (isMetricOn_chartMetric (g i) he)
    (isMetricOn_chartMetric (g i) he₀) (e.map_source hze) (hτz ▸ hVt hzV) hτ hp
    (f := f) (hτz ▸ hf.contDiffAt (hV.mem_nhds hzV)) (hτz ▸ h i _ hzV)
  exact this

section Three

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*}
  {g : ι → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {φ ψ : M → ℝ} {x : M}

/-- **Uniqueness**: where the scalar curvature of one metric of the family is not zero, two
potentials differ near a point by a sign and a constant. -/
theorem IsPotentialAt.eventually_eq_add (hφ : IsPotentialAt g φ x) (hψ : IsPotentialAt g ψ x)
    {i : ι} (hR : Global.scal (g i) x ≠ 0) :
    ∃ s c : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ z in 𝓝 x, φ z = s * ψ z + c := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ x
  have hxe : x ∈ e.source := mem_chart_source _ x
  set G := chartMetric (g i).inner e
  have hG := isMetricOn_chartMetric (g i) he
  have hev : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∧
      ((ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ (e.symm y) ∧ IsPotentialIn G (φ ∘ e.symm) y) ∧
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ (e.symm y) ∧ IsPotentialIn G (ψ ∘ e.symm) y) ∧
      Coord.scal G y ≠ 0 := by
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have := (e.symm.continuousAt (e.map_source hxe)).tendsto
      rwa [e.left_inv hxe] at this
    have hsc : ∀ᶠ z in 𝓝 x, Global.scal (g i) z ≠ 0 :=
      (Global.contMDiff_scal (g := g i)).continuous.continuousAt.eventually_ne hR
    filter_upwards [e.open_target.eventually_mem (e.map_source hxe),
      ht.eventually ((hφ.and hψ).and hsc)] with y hy ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, h3⟩
    have hr := e.right_inv hy
    refine ⟨hy, ⟨⟨h1, hr ▸ h1' i e he (e.map_target hy)⟩, h2, hr ▸ h2' i e he (e.map_target hy)⟩,
      ?_⟩
    rwa [Global.scal_eq (g i) he (e.map_target hy), hr] at h3
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set B := ball (e x) r
  have hBt : B ⊆ e.target := fun y hy => (hball y hy).1
  set f := φ ∘ e.symm
  set h := ψ ∘ e.symm
  have hsmooth : ∀ (χ : M → ℝ), (∀ y ∈ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ (e.symm y)) →
      ContDiffOn ℝ ∞ (χ ∘ e.symm) B := fun χ hχ y hy =>
    (contMDiffAt_iff_contDiffAt.1 ((hχ y hy).comp y
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
        (e.open_target.mem_nhds (hBt hy))))).contDiffWithinAt
  have hfs : ContDiffOn ℝ ∞ f B := hsmooth φ fun y hy => (hball y hy).2.1.1.1
  have hhs : ContDiffOn ℝ ∞ h B := hsmooth ψ fun y hy => (hball y hy).2.1.2.1
  have hGB : IsMetricOn G B :=
    { hG with isOpen := isOpen_ball, contDiffOn := hG.contDiffOn.mono hBt
              pos := fun z hz => hG.pos z (hBt hz) }
  have hprop : ∀ y ∈ B, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ fderiv ℝ f y = s • fderiv ℝ h y := by
    intro y hy
    obtain ⟨-, T, hTT, hT⟩ := (hball y hy).2.1.2.2
    obtain ⟨-, S, hSS, hS⟩ := (hball y hy).2.1.1.2
    have hnull : ∀ {χ : Space 3 → ℝ}, ContDiffOn ℝ ∞ χ B →
        (∀ z ∈ B, ∀ u v, fderiv ℝ (fderiv ℝ χ) z u v = fderiv ℝ χ z (christoffel G z u v)) →
        ∀ A, (∀ v, G y A v = fderiv ℝ χ y v) → ∀ u v w, G y (curvature G y u v w) A = 0 :=
      fun hχ hh A hA u v w => by
        rw [hGB.symm y, hA]
        exact fderiv_curvature_eq_zero hGB hχ (κ := 0)
          (fun z hz u v => by rw [hh z hz]; ring) hy u v w
    have hTR := hnull hhs (fun z hz => (hball z hz).2.1.2.2.1) T hT
    have hSR := hnull hfs (fun z hz => (hball z hz).2.1.1.2.1) S hS
    have hT0 : T ≠ 0 := fun h0 => by simp [h0] at hTT
    have hST := hGB.eq_smul_of_curvature_null hy (hball y hy).2.2 hT0 hTR hSR
    set s := G y T S / G y T T
    refine ⟨s, ?_, ContinuousLinearMap.ext fun v => ?_⟩
    · rw [hST] at hSS
      simp only [map_smul, smul_apply, smul_eq_mul, hTT, mul_one] at hSS
      exact mul_self_eq_one_iff.1 hSS
    · rw [smul_apply, ← hS, ← hT, hST, map_smul, smul_apply]
  have hxB : e x ∈ B := mem_ball_self hr
  obtain ⟨s, hs, hsx⟩ := hprop _ hxB
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ h (e x) v ≠ 0 := by
    obtain ⟨-, T, hTT, hT⟩ := (hball _ hxB).2.1.2.2
    exact ⟨T, by rw [← hT, hTT]; exact one_ne_zero⟩
  -- the sign is constant near the point
  have hcont : ∀ χ : Space 3 → ℝ, ContDiffOn ℝ ∞ χ B →
      ContinuousAt (fun y => fderiv ℝ χ y v) (e x) :=
    fun χ hχ => (((hχ.contDiffAt (isOpen_ball.mem_nhds hxB)).fderiv_right (m := 0)
      (by simp)).continuousAt.clm_apply continuousAt_const)
  have hc : ∀ᶠ y in 𝓝 (e x), y ∈ B ∧ fderiv ℝ f y = s • fderiv ℝ h y := by
    have hev' : ∀ᶠ y in 𝓝 (e x), 0 < s * fderiv ℝ f y v * fderiv ℝ h y v := by
      refine ((continuousAt_const.mul (hcont f hfs)).mul (hcont h hhs)).eventually
        (lt_mem_nhds ?_)
      show 0 < s * fderiv ℝ f (e x) v * fderiv ℝ h (e x) v
      rw [hsx, smul_apply, smul_eq_mul]
      rcases hs with rfl | rfl <;> nlinarith [mul_self_pos.2 hv]
    filter_upwards [isOpen_ball.eventually_mem hxB, hev'] with y hy hy'
    obtain ⟨s', hs', hsy⟩ := hprop y hy
    refine ⟨hy, ?_⟩
    obtain rfl : s' = s := by
      rw [hsy, smul_apply, smul_eq_mul] at hy'
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
        first
          | rfl
          | nlinarith [mul_self_nonneg (fderiv ℝ h y v)]
    exact hsy
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.1 hc
  have hd : ∀ y ∈ ball (e x) r', HasFDerivAt (fun y => f y - s * h y) (0 : Space 3 →L[ℝ] ℝ) y :=
    fun y hy => by
      obtain ⟨hyB, hsy⟩ := hball' y hy
      refine (((hfs.contDiffAt (isOpen_ball.mem_nhds hyB)).differentiableAt
        (by simp)).hasFDerivAt.sub
        (((hhs.contDiffAt (isOpen_ball.mem_nhds hyB)).differentiableAt
          (by simp)).hasFDerivAt.const_mul s)).congr_fderiv ?_
      rw [hsy, sub_self]
  refine ⟨s, f (e x) - s * h (e x), hs, ?_⟩
  filter_upwards [e.open_source.eventually_mem hxe,
    (e.continuousAt hxe).eventually (isOpen_ball.eventually_mem (mem_ball_self hr'))] with z hz hz'
  have hk := (convex_ball (e x) r').is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hw))
    hz' (mem_ball_self hr')
  simp only [f, h, comp_apply, e.left_inv hz, e.left_inv hxe] at hk ⊢
  linarith

/-- Two potentials with one germ at a point of a preconnected set agree on it. -/
theorem eqOn_of_isPotentialAt {i : ι} (hR : ∀ x, Global.scal (g i) x ≠ 0) {U : Set M}
    (hU : IsPreconnected U) (hφ : ∀ y ∈ U, IsPotentialAt g φ y) (hψ : ∀ y ∈ U, IsPotentialAt g ψ y)
    (hx : x ∈ U) (h : φ =ᶠ[𝓝 x] ψ) : EqOn φ ψ U := by
  suffices hs : U ⊆ {y | φ =ᶠ[𝓝 y] ψ} from fun y hy => (hs hy).self_of_nhds
  refine hU.subset_of_closure_inter_subset ?_ ⟨x, hx, h⟩ ?_
  · exact isOpen_iff_mem_nhds.2 fun y hy => (eventually_eventually_nhds.2 hy :)
  rintro w ⟨hwc, hwU⟩
  obtain ⟨s, c, hs, hsc⟩ := (hφ w hwU).eventually_eq_add (hψ w hwU) (hR w)
  obtain ⟨N, hN, hNo, hwN⟩ := _root_.eventually_nhds_iff.1 (hsc.and (hψ w hwU))
  obtain ⟨a, haN, ha⟩ := mem_closure_iff_nhds.1 hwc N (hNo.mem_nhds hwN)
  -- near `a` both `ψ` and `s ψ + c` are `φ`, and `dψ` is not zero
  have hid : ∀ᶠ z in 𝓝 a, (1 - s) * ψ z = c := by
    filter_upwards [hNo.mem_nhds haN, (ha : φ =ᶠ[𝓝 a] ψ)] with z hz hz'
    have := (hN z hz).1
    linarith [hz']
  obtain rfl : s = 1 := hs.resolve_right fun hs' => by
    set e := chartAt (EuclideanSpace ℝ (Fin 3)) a
    have hae : a ∈ e.source := mem_chart_source _ a
    obtain ⟨-, T, hTT, hT⟩ := (hN a haN).2.2 i e (chart_mem_atlas _ a) hae
    have hev : ψ ∘ e.symm =ᶠ[𝓝 (e a)] fun _ => c / 2 := by
      have ht := (e.symm.continuousAt (e.map_source hae)).tendsto
      rw [e.left_inv hae] at ht
      filter_upwards [ht.eventually hid] with y hy
      rw [hs'] at hy
      simp only [comp_apply]
      linarith
    rw [hT, hev.fderiv_eq] at hTT
    simp at hTT
  obtain rfl : c = 0 := by
    have := hid.self_of_nhds
    simp at this
    linarith
  show φ =ᶠ[𝓝 w] ψ
  exact hsc.mono fun z hz => by linarith

/-- **The global potential.** On a simply connected manifold with local potentials there is a
global one. -/
theorem exists_forall_isPotentialAt [T2Space M] [SimplyConnectedSpace M] {i : ι}
    (hR : ∀ x, Global.scal (g i) x ≠ 0) (hloc : ∀ x, ∃ φ, IsPotentialAt g φ x) :
    ∃ φ : M → ℝ, ∀ x, IsPotentialAt g φ x := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨φ₀, hφ₀⟩ := hloc x₀
  obtain ⟨F, hF, -⟩ := GermContinuation.exists_continuation (X := M)
    (P := fun x φ => IsPotentialAt g φ x) (fun _ _ _ he h => h.congr he)
    (fun x => by
      obtain ⟨χ, hχ⟩ := hloc x
      obtain ⟨N, hN, hNo, hxN⟩ := _root_.eventually_nhds_iff.1 (eventually_eventually_nhds.2 hχ)
      refine ⟨connectedComponentIn N x, hNo.connectedComponentIn,
        mem_connectedComponentIn hxN, fun y hy f hf => ?_, fun f h hf hh y hy he => ?_⟩
      · have hyN := connectedComponentIn_subset N x hy
        obtain ⟨s, c, hs, hsc⟩ := hf.eventually_eq_add (hN y hyN) (hR y)
        refine ⟨fun z => s * χ z + c, hsc.mono fun z hz => hz.symm, fun z hz => ?_⟩
        exact IsPotentialAt.sign_mul_add (hN z (connectedComponentIn_subset N x hz)) hs c
      · exact eqOn_of_isPotentialAt hR isPreconnected_connectedComponentIn hf hh hy he)
    (x₀ := x₀) (f₀ := φ₀) hφ₀
  exact ⟨F, hF⟩

/-- A global potential of the metrics of nonpositive times is a parallel potential. -/
theorem isParallelPotential_of_forall_isPotentialAt
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    (h : ∀ x, IsPotentialAt (fun t : Iic (0 : ℝ) => g t) φ x) : IsParallelPotential g φ where
  smooth x := (h x).self_of_nhds.1
  unit t ht e he y hy := by
    have := ((h (e.symm y)).self_of_nhds.2 ⟨t, ht⟩ e he (e.map_target hy)).2
    rwa [e.right_inv hy] at this
  hess t ht e he y hy := by
    have := ((h (e.symm y)).self_of_nhds.2 ⟨t, ht⟩ e he (e.map_target hy)).1
    rwa [e.right_inv hy] at this

end Three

end Riemannian
