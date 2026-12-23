import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Parameters of curves and germs seen in moving charts

A curve that follows an arc near a point has a smooth parameter on the arc there, and a moving germ
of a curve is seen in a moving chart as a moving germ.

## Main results

* `Canon.exists_contDiff_parameter_germ`, `Canon.exists_contDiff_parameter`
* `Canon.exists_chart_preimage_germ`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A curve that follows an injective regular arc near a time has a smooth parameter there. -/
theorem exists_contDiff_parameter_germ {C c : ℝ → V} {r z₀ : ℝ} (hC : ContDiff ℝ ∞ C)
    (hc : ContDiff ℝ ∞ c) (hinj : InjOn C (Icc 0 1)) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hCr : deriv C r ≠ 0) (hrc : C r = c z₀)
    (hstr : ∃ ε > (0 : ℝ), ∀ z, |z - z₀| < ε → ∃ t ∈ Ioo (0 : ℝ) 1, C t = c z) :
    ∃ t : ℝ → ℝ, ContDiff ℝ ∞ t ∧ t z₀ = r ∧
      ∃ ε > (0 : ℝ), ∀ z, |z - z₀| < ε → t z ∈ Ioo (0 : ℝ) 1 ∧ C (t z) = c z := by
  obtain ⟨ε₀, hε₀, hstr⟩ := hstr
  set w := deriv C r
  -- the height along the velocity, a coordinate on the arc near the point
  set φ : ℝ → ℝ := fun t => ⟪w, C t - C r⟫ / ‖w‖ ^ 2 with hφdef
  set u : ℝ → ℝ := fun z => ⟪w, c z - C r⟫ / ‖w‖ ^ 2
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.inner ℝ (hC.sub contDiff_const)).div_const _
  have hu : ContDiff ℝ ∞ u := (contDiff_const.inner ℝ (hc.sub contDiff_const)).div_const _
  have hφ1 : deriv φ r = 1 := by
    have h := (((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt r
      (((hC.differentiable (by simp) r).hasDerivAt).sub_const (C r))).div_const (‖w‖ ^ 2)).deriv
    simp only [innerSL_apply_apply, comp_def] at h
    rw [h, real_inner_self_eq_norm_sq, div_self]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hCr)
  have hev : ∀ᶠ t in 𝓝 r, 0 < deriv φ t ∧ t ∈ Ioo (0 : ℝ) 1 :=
    (((hφ.continuous_deriv (by simp)).tendsto r).eventually_const_lt (by rw [hφ1]; norm_num)).and
      (isOpen_Ioo.mem_nhds hr)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set U := ball r η
  have hmono : StrictMonoOn φ U := strictMonoOn_of_deriv_pos (convex_ball r η)
    hφ.continuous.continuousOn fun t ht => (hball t (interior_subset ht)).1
  have hbij : ∀ t ∈ U, Bijective (fderiv ℝ φ t) := fun t ht => by
    refine ⟨fun a b hab => ?_, fun b => ⟨b / deriv φ t, ?_⟩⟩
    · rw [fderiv_eq_deriv_mul, fderiv_eq_deriv_mul] at hab
      exact mul_left_cancel₀ (hball t ht).1.ne' hab
    · rw [fderiv_eq_deriv_mul, mul_div_cancel₀ _ (hball t ht).1.ne']
  have hinv : ∀ t ∈ U, map φ (𝓝 t) = 𝓝 (φ t) ∧ ContDiffAt ℝ ∞ (invFunOn φ U) (φ t) := by
    intro t ht
    obtain ⟨hm, hs⟩ := map_nhds_and_contMDiffAt_invFunOn isOpen_ball hφ.contMDiff.contMDiffOn
      hmono.injOn ht (by rw [mfderiv_eq_fderiv]; exact hbij t ht)
    exact ⟨hm, contMDiffAt_iff_contDiffAt.1 hs⟩
  have hO : IsOpen (φ '' U) := isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun t ht => by
    rw [← (hinv t ht).1]
    exact image_mem_map (isOpen_ball.mem_nhds ht))
  have hu0 : u z₀ ∈ φ '' U := ⟨r, mem_ball_self hη, by simp [φ, u, hrc]⟩
  -- near the time the curve stays in the part of the arc with that coordinate
  have hK : IsClosed (C '' (Icc 0 1 \ U)) :=
    ((isCompact_Icc.diff isOpen_ball).image hC.continuous).isClosed
  have hKc : c z₀ ∉ C '' (Icc 0 1 \ U) := fun ⟨t, ⟨ht, htU⟩, h⟩ =>
    htU ((hinj ht (Ioo_subset_Icc_self hr) (h.trans hrc.symm)).symm ▸ mem_ball_self hη)
  have hgood : ∀ᶠ z in 𝓝 z₀, c z ∉ C '' (Icc 0 1 \ U) ∧ u z ∈ φ '' U ∧ |z - z₀| < ε₀ :=
    (hc.continuous.continuousAt.eventually (hK.isOpen_compl.eventually_mem hKc)).and
      ((hu.continuous.continuousAt.eventually (hO.eventually_mem hu0)).and
        ((isOpen_ball.eventually_mem (mem_ball_self hε₀)).mono fun z hz => by
          rwa [mem_ball, Real.dist_eq] at hz))
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  let χ : ContDiffBump z₀ := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  have hsub : tsupport χ ⊆ ball z₀ δ := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (show δ / 2 < δ by linarith)
  set t : ℝ → ℝ := fun z => r + χ z * (invFunOn φ U (u z) - r)
  have ht : ContDiff ℝ ∞ t := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · obtain ⟨x, hx, hxe⟩ := (hgood z (hsub hz)).2.1
      exact contDiffAt_const.add (χ.contDiffAt.mul
        (((hxe ▸ (hinv x hx).2).comp z hu.contDiffAt).sub contDiffAt_const))
    · refine (contDiffAt_const (c := r)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
      simp [t, image_eq_zero_of_notMem_tsupport hy]
  have hgerm : ∀ z, |z - z₀| < δ / 3 → t z ∈ Ioo (0 : ℝ) 1 ∧ C (t z) = c z := fun z hz => by
    obtain ⟨hK', -, hzε⟩ := hgood z (mem_ball.2 (by rw [Real.dist_eq]; linarith))
    obtain ⟨x, hx, hxc⟩ := hstr z hzε
    have hxU : x ∈ U := by_contra fun h => hK' ⟨x, ⟨Ioo_subset_Icc_self hx, h⟩, hxc⟩
    have hχ : χ z = 1 :=
      χ.one_of_mem_closedBall (mem_closedBall.2 (by rw [Real.dist_eq]; exact hz.le))
    have : t z = x := by
      simp only [t, hχ, one_mul, add_sub_cancel]
      rw [show u z = φ x by simp [u, φ, hxc]]
      exact hmono.injOn.leftInvOn_invFunOn hxU
    rw [this]
    exact ⟨hx, hxc⟩
  have htr : t z₀ = r := by
    obtain ⟨h1, h2⟩ := hgerm z₀ (by simpa using div_pos hδ three_pos)
    exact hinj (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self hr) (h2.trans hrc.symm)
  exact ⟨t, ht, htr, δ / 3, by positivity, hgerm⟩

/-- A curve that follows an injective regular arc near a time has a smooth parameter there, with
the speed of the curve. -/
theorem exists_contDiff_parameter {C c : ℝ → V} {r z₀ l : ℝ} (hC : ContDiff ℝ ∞ C)
    (hc : ContDiff ℝ ∞ c) (hinj : InjOn C (Icc 0 1)) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hCr : deriv C r ≠ 0) (hrc : C r = c z₀) (hl : HasDerivAt c (l • deriv C r) z₀)
    (hstr : ∃ ε > (0 : ℝ), ∀ z, |z - z₀| < ε → ∃ t ∈ Ioo (0 : ℝ) 1, C t = c z) :
    ∃ t : ℝ → ℝ, ContDiff ℝ ∞ t ∧ t z₀ = r ∧ HasDerivAt t l z₀ ∧
      ∃ ε > (0 : ℝ), ∀ z, |z - z₀| < ε → t z ∈ Ioo (0 : ℝ) 1 ∧ C (t z) = c z := by
  obtain ⟨t, ht, htr, δ, hδ, hgerm⟩ :=
    exists_contDiff_parameter_germ hC hc hinj hr hCr hrc hstr
  refine ⟨t, ht, htr, ?_, δ, hδ, hgerm⟩
  have hd := (ht.differentiable (by simp) z₀).hasDerivAt
  have h1 := ((hC.differentiable (by simp) r).hasDerivAt).scomp_of_eq z₀ hd htr.symm
  have h2 := hl.congr_of_eventuallyEq (f₁ := C ∘ t) (by
    filter_upwards [ball_mem_nhds z₀ hδ] with z hz
    exact (hgerm z (by rwa [mem_ball, Real.dist_eq] at hz)).2)
  rwa [smul_left_injective ℝ hCr (h1.unique h2)] at hd

/-- A moving germ of a curve through the image of a fixed point is seen in a moving chart as a
moving germ through the point, the germ of the line through it where the curve is the image of
that. -/
theorem exists_chart_preimage_germ {e : ℝ → V → V} (he : ContDiff ℝ ∞ fun q : ℝ × V => e q.1 q.2)
    (hinj : ∀ s, Injective (e s)) (hd : ∀ s x, Injective (fderiv ℝ (e s) x))
    {y : ℝ × ℝ → V} (hy : ContDiff ℝ ∞ y) {m v : V} {z₀ : ℝ} (hy0 : ∀ s, y (s, z₀) = e s m)
    (hy1 : ∀ s, partialParam y (s, z₀) ≠ 0)
    (hout : ∃ ε > (0 : ℝ), ∀ s ∉ Ioo (0 : ℝ) 1, ∀ z, |z - z₀| < ε →
      y (s, z) = e s (m + (z - z₀) • v)) :
    ∃ c : ℝ × ℝ → V, ContDiff ℝ ∞ c ∧ (∀ s, c (s, z₀) = m) ∧
      (∀ s, partialParam c (s, z₀) ≠ 0) ∧
      ∃ ε > (0 : ℝ), ∀ s z, |z - z₀| < ε →
        e s (c (s, z)) = y (s, z) ∧ (s ∉ Ioo (0 : ℝ) 1 → c (s, z) = m + (z - z₀) • v) := by
  obtain ⟨ε₀, hε₀, hout⟩ := hout
  set G : ℝ × V → ℝ × V := fun q => (q.1, e q.1 q.2)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk he
  have hGi : Injective G := fun a b h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    change a.1 = b.1 at h₁
    refine Prod.ext h₁ (hinj a.1 ?_)
    simpa [G, ← h₁] using h₂
  have hGd : ∀ p, Bijective (fderiv ℝ G p) := fun p => by
    have hdp := (he.differentiable (by simp) p).hasFDerivAt
    have hGp : HasFDerivAt G _ p := hasFDerivAt_fst.prodMk hdp
    have hsl := (hdp.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
    have hi : Injective (fderiv ℝ G p) := by
      rw [hGp.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.fst_zero,
        Prod.snd_zero] at h₁ h₂
      refine Prod.ext h₁ ((injective_iff_map_eq_zero _).1 (hd p.1 p.2) _ ?_)
      rw [show fderiv ℝ (e p.1) p.2 = _ from hsl, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ← h₁]
      exact h₂
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ G p).toLinearMap) hi⟩
  have hinv : ∀ p, map G (𝓝 p) = 𝓝 (G p) ∧ ContDiffAt ℝ ∞ (invFunOn G univ) (G p) := fun p => by
    obtain ⟨hm, hs⟩ := map_nhds_and_contMDiffAt_invFunOn isOpen_univ hG.contMDiff.contMDiffOn
      hGi.injOn (mem_univ p) (by rw [mfderiv_eq_fderiv]; exact hGd p)
    exact ⟨hm, contMDiffAt_iff_contDiffAt.1 hs⟩
  have hO : IsOpen (range G) := isOpen_iff_mem_nhds.2 (forall_mem_range.2 fun p => by
    rw [← (hinv p).1]
    exact range_mem_map)
  have hyc : Continuous fun q : ℝ × ℝ => ((q.2, y (q.2, q.1)) : ℝ × V) :=
    continuous_snd.prodMk (hy.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ Icc (0 : ℝ) 1, (s, y (s, z)) ∈ range G :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
      hyc.continuousAt.preimage_mem_nhds (hO.mem_nhds ⟨(s, m), by simp [G, hy0]⟩)
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and (ball_mem_nhds z₀ hε₀))
  have hrange : ∀ s, ∀ z ∈ ball z₀ δ, (s, y (s, z)) ∈ range G := fun s z hz => by
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · exact (hδO z hz).1 s (Ioo_subset_Icc_self hs)
    · exact ⟨(s, m + (z - z₀) • v), by simp [G, hout s hs z (hδO z hz).2]⟩
  let χ : ContDiffBump z₀ := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  have hsub : tsupport χ ⊆ ball z₀ δ := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (show δ / 2 < δ by linarith)
  set c : ℝ × ℝ → V := fun q => m + (q.2 - z₀) • v +
    χ q.2 • ((invFunOn G univ (q.1, y q)).2 - (m + (q.2 - z₀) • v))
  have hlin : ContDiff ℝ ∞ fun q : ℝ × ℝ => m + (q.2 - z₀) • v :=
    contDiff_const.add ((contDiff_snd.sub contDiff_const).smul contDiff_const)
  have hc : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hz : q.2 ∈ tsupport χ
    · obtain ⟨p, hp⟩ := hrange q.1 q.2 (hsub hz)
      have hp' : ContDiffAt ℝ ∞ (invFunOn G univ) (q.1, y q) := hp ▸ (hinv p).2
      exact hlin.contDiffAt.add ((χ.contDiffAt.comp q contDiffAt_snd).smul
        ((ContDiffAt.comp (f := fun x : ℝ × ℝ => (x.1, y x)) q hp'
          (contDiffAt_fst.prodMk hy.contDiffAt)).snd.sub hlin.contDiffAt))
    · refine hlin.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz)] with p hp
      simp [c, image_eq_zero_of_notMem_tsupport hp]
  have hgerm : ∀ s z, |z - z₀| < δ / 3 → e s (c (s, z)) = y (s, z) := fun s z hz => by
    obtain ⟨p, hp⟩ := hrange s z (mem_ball.2 (by rw [Real.dist_eq]; linarith))
    have hχ : χ z = 1 :=
      χ.one_of_mem_closedBall (mem_closedBall.2 (by rw [Real.dist_eq]; exact hz.le))
    have hp' : invFunOn G univ (s, y (s, z)) = p := by
      rw [← hp]
      exact hGi.injOn.leftInvOn_invFunOn (mem_univ p)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hp
    simp only [c, hχ, one_smul, add_sub_cancel, hp']
    change p.1 = s at h₁
    simpa [G, h₁] using h₂
  have hc0 : ∀ s, c (s, z₀) = m := fun s =>
    hinj s ((hgerm s z₀ (by simpa using div_pos hδ three_pos)).trans (hy0 s))
  refine ⟨c, hc, hc0, fun s h => hy1 s ?_, δ / 3, by positivity, fun s z hz =>
    ⟨hgerm s z hz, fun hs => hinj s ((hgerm s z hz).trans (hout s hs z ?_))⟩⟩
  · have hes : DifferentiableAt ℝ (e s) (c (s, z₀)) :=
      ((he.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
    have h1 := hes.hasFDerivAt.comp_hasDerivAt z₀
      (hasDerivAt_param (hc.differentiable (by simp) (s, z₀)))
    rw [h, map_zero] at h1
    refine (hasDerivAt_param (hy.differentiable (by simp) (s, z₀))).unique
      (h1.congr_of_eventuallyEq ?_)
    filter_upwards [ball_mem_nhds z₀ (show 0 < δ / 3 by positivity)] with z hz
    exact (hgerm s z (by rwa [mem_ball, Real.dist_eq] at hz)).symm
  · exact (hδO z (mem_ball.2 (by rw [Real.dist_eq]; linarith))).2

end Canon
