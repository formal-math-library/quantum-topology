import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AnnulusMotion
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LoopImage
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RadialMotion
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Regular circles around the hole of an annulus

A connected compact regular zero set in an annulus about the origin that cannot be filled by a
disc missing the origin is carried from the unit circle by a motion of the plane supported in the
annulus which, at its end, makes the defining function a multiple of the radial coordinate.

## Main results

* `Canon.Smoothing.exists_rim_motion`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Real ContDiff Manifold

namespace Canon.Smoothing

/-- The derivative along the radius of a function vanishing on the unit circle, with nonzero
differential there, is not zero. -/
private theorem fderiv_radial_ne_zero {f : ℂ → ℝ} {θ : ℂ} (hθ : ‖θ‖ = 1)
    (hf : DifferentiableAt ℝ f θ) (hzero : ∀ z : ℂ, ‖z‖ = 1 → f z = 0)
    (hne : fderiv ℝ f θ ≠ 0) : fderiv ℝ f θ θ ≠ 0 := by
  have harg : circleMap 0 1 (θ.arg + 0) = θ := by
    have h1 := Complex.norm_mul_exp_arg_mul_I θ
    rw [hθ, Complex.ofReal_one, one_mul] at h1
    simpa [circleMap] using h1
  have hd : HasDerivAt (fun t : ℝ => circleMap 0 1 (θ.arg + t)) (θ * Complex.I) 0 := by
    have h := (hasDerivAt_circleMap 0 1 (θ.arg + 0)).comp_const_add θ.arg 0
    rwa [harg] at h
  have hrot : fderiv ℝ f θ (θ * Complex.I) = 0 := by
    have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd harg.symm
    exact h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hzero _ (by rw [norm_circleMap_zero, abs_one])))
  intro h0
  refine hne (ContinuousLinearMap.ext fun v => ?_)
  have hθ0 : θ ≠ 0 := fun h => by simp [h] at hθ
  obtain ⟨u, rfl⟩ : ∃ u, v = θ * u := ⟨v / θ, by rw [mul_div_cancel₀ _ hθ0]⟩
  rw [show θ * u = u.re • θ + u.im • (θ * Complex.I) by
    rw [Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im u]
    ring, map_add, map_smul, map_smul, h0, hrot]
  simp

/-- A connected compact regular zero set of `g` in an annulus about the origin that does not bound
a disc missing the origin: a motion supported in the annulus carries the unit circle onto it and,
at time one, turns `g` into a multiple of the radial coordinate nearby. -/
theorem exists_rim_motion {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) {U κ : Set ℂ}
    (hU : IsOpen U) {g : ℂ → ℝ} (hg : ContDiffOn ℝ ∞ g U) (hκ : IsCompact κ)
    (hκc : IsConnected κ) (hκA : ∀ z ∈ κ, ‖z‖ ∈ Ioo a b) (hκU : κ ⊆ U)
    (hmem : ∀ z ∈ U, z ∈ κ ↔ g z = 0) (hreg : ∀ z ∈ κ, fderiv ℝ g z ≠ 0)
    (hess : ∀ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) → (∀ z ∈ closedBall 0 1, F z ≠ 0) →
      InjOn F (sphere 0 1) → F '' sphere 0 1 ≠ κ) :
    ∃ (T : ℝ → ℂ ≃ₜ ℂ) (K : Set ℂ) (c δ : ℝ), c ≠ 0 ∧ 0 < δ ∧ δ < 1 ∧
      Continuous (fun p : ℝ × ℂ => T p.1 p.2) ∧
      Continuous (fun p : ℝ × ℂ => (T p.1).symm p.2) ∧
      IsCompact K ∧ (∀ z ∈ K, ‖z‖ ∈ Ioo a b) ∧ (∀ τ, ∀ z ∉ K, T τ z = z) ∧ (∀ z, T 0 z = z) ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ∀ s : ℝ, |s| ≤ δ →
        T 1 ((1 + s) • θ) ∈ U ∧ g (T 1 ((1 + s) • θ)) = c * s := by
  obtain ⟨n, ψ, hdisj, hcov⟩ := Alexander.exists_circles hU hκ hκU hg hmem hreg
  obtain ⟨i, hi⟩ : ∃ i, ψ i '' sphere 0 1 = κ := by
    obtain ⟨x, hx⟩ := hκc.nonempty
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov.symm ▸ hx)
    refine ⟨i, (hcov ▸ subset_iUnion (fun j => ψ j '' sphere (0 : ℂ) 1) i).antisymm ?_⟩
    have hcl : ∀ j, IsClosed (ψ j '' sphere (0 : ℂ) 1) := fun j =>
      ((isCompact_sphere _ _).image (ψ j).continuous).isClosed
    set R := ⋃ j ∈ {j | j ≠ i}, ψ j '' sphere (0 : ℂ) 1
    have hR : IsClosed R := (Set.toFinite _).isClosed_biUnion fun j _ => hcl j
    by_contra hnot
    obtain ⟨y, hy, hyi⟩ := not_subset.1 hnot
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hκc.isPreconnected _ _ (hcl i) hR
      (fun z hz => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm ▸ hz)
        by_cases hji : j = i
        · exact .inl (hji ▸ hj)
        · exact .inr (mem_biUnion hji hj))
      ⟨x, hx, hxi⟩ ⟨y, hy, by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm ▸ hy)
        exact mem_biUnion (show j ≠ i from fun h => hyi (h ▸ hj)) hj⟩
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz2
    exact disjoint_left.1 (hdisj hj) hzj hz1
  -- the circle as a loop
  have hψinj : ∀ z, Injective (fderiv ℝ (ψ i) z) := fun z => by
    have h1 : DifferentiableAt ℝ (ψ i) z := (ψ i).contDiff.differentiable (by simp) z
    have h2 : DifferentiableAt ℝ (ψ i).symm (ψ i z) :=
      (ψ i).symm.contDiff.differentiable (by simp) _
    have h3 := fderiv_comp z h2 h1
    rw [show (ψ i).symm ∘ ψ i = id from funext (ψ i).symm_apply_apply, fderiv_id] at h3
    exact LeftInverse.injective (g := fderiv ℝ (ψ i).symm (ψ i z)) fun v => by
      simpa using (DFunLike.congr_fun h3 v).symm
  set γ : ℝ → ℂ := (ψ i) ∘ fun t => circleMap 0 1 (2 * π * t)
  have hγ : PlaneCurves.IsLoop γ :=
    PlaneCurves.isLoop_circle.comp_immersion (ψ i).contDiff (ψ i).injective hψinj
  have hrange : range (fun t => circleMap 0 1 (2 * π * t)) = sphere (0 : ℂ) 1 := by
    have h2 : Surjective fun t : ℝ => 2 * π * t := fun x => ⟨x / (2 * π), by field_simp⟩
    exact (h2.range_comp (circleMap 0 1)).trans (by rw [range_circleMap, abs_one])
  have hγr : range γ = κ := by rw [range_comp, hrange, hi]
  obtain ⟨M, ⟨KM, hKM, hKMA, hfix⟩, hM⟩ := hγ.exists_motion_annulus ha ha1 hb
    (fun t => hκA _ (hγr ▸ mem_range_self t)) fun ⟨F, hF, hF0, hFc⟩ => by
      have himg : F '' sphere 0 1 = κ := by
        rw [← hrange, ← range_comp, ← hγr]
        exact congrArg range (funext hFc)
      refine hess F hF hF0 (fun x hx y hy hxy => ?_) himg
      obtain ⟨s, rfl⟩ := hrange.symm ▸ hx
      obtain ⟨t, rfl⟩ := hrange.symm ▸ hy
      rw [hFc, hFc] at hxy
      exact (ψ i).injective hxy
  rw [hγr] at hM
  -- the function in the coordinates of the end of the motion
  have hMd : ContDiff ℝ ∞ (M.toFun 1) := (M.contMDiff_toFun_apply 1).contDiff
  set V := M.toFun 1 ⁻¹' U
  set f : ℂ → ℝ := g ∘ M.toFun 1
  have hV : IsOpen V := hU.preimage hMd.continuous
  have hfd : ContDiffOn ℝ ∞ f V := hg.comp hMd.contDiffOn fun _ hz => hz
  have hSκ : ∀ z : ℂ, ‖z‖ = 1 → M.toFun 1 z ∈ κ := fun z hz =>
    hM ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)
  have hSV : sphere (0 : ℂ) 1 ⊆ V := fun z hz => hκU (hSκ z (mem_sphere_zero_iff_norm.1 hz))
  have hf0 : ∀ z : ℂ, ‖z‖ = 1 → f z = 0 := fun z hz =>
    (hmem _ (hκU (hSκ z hz))).1 (hSκ z hz)
  set D : ℂ × ℝ → ℝ := fun p => fderiv ℝ f ((1 + p.2) • p.1) p.1
  have hD0 : ∀ θ ∈ sphere (0 : ℂ) 1, D (θ, 0) ≠ 0 := fun θ hθ => by
    have hθ1 := mem_sphere_zero_iff_norm.1 hθ
    simp only [D, add_zero, one_smul]
    refine fderiv_radial_ne_zero hθ1 ((hfd.contDiffAt (hV.mem_nhds (hSV hθ))).differentiableAt
      (by simp)) hf0 fun h0 => ?_
    rw [show f = g ∘ M.toFun 1 from rfl, fderiv_comp θ
      ((hg.contDiffAt (hU.mem_nhds (hSV hθ))).differentiableAt (by simp))
      (hMd.differentiable (by simp) θ)] at h0
    refine hreg _ (hSκ θ hθ1) (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (M.toFun 1) θ).toLinearMap)).1 (PlaneCurves.injective_fderiv_motion M 1 θ) v
    exact DFunLike.congr_fun h0 w
  set O := (fun p : ℂ × ℝ => (1 + p.2) • p.1) ⁻¹' V
  have hO : IsOpen O := hV.preimage (by fun_prop)
  have hDc : ContinuousOn D O := ((hfd.continuousOn_fderiv_of_isOpen hV (by simp)).comp
    (f := fun p : ℂ × ℝ => (1 + p.2) • p.1) (by fun_prop) fun p hp => hp).clm_apply
    continuousOn_fst
  have hsub : sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ O := by
    rintro ⟨θ, t⟩ ⟨hθ, rfl : t = 0⟩
    simpa [O] using hSV hθ
  obtain ⟨σ, hσ, hσD⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ θ ∈ sphere (0 : ℂ) 1, 0 < σ * D (θ, 0) := by
    have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
      (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one).isPreconnected
    have hcont : ContinuousOn (fun θ => D (θ, 0)) (sphere (0 : ℂ) 1) :=
      hDc.comp (by fun_prop) fun θ hθ => hsub ⟨hθ, rfl⟩
    by_cases hpos : ∃ θ ∈ sphere (0 : ℂ) 1, 0 < D (θ, 0)
    · refine ⟨1, abs_one, fun θ hθ => ?_⟩
      by_contra hle
      obtain ⟨θ', hθ', hp⟩ := hpos
      obtain ⟨z, hz, hz0⟩ := hconn.intermediate_value hθ hθ' hcont
        (show (0 : ℝ) ∈ Icc (D (θ, 0)) (D (θ', 0)) from ⟨by linarith, hp.le⟩)
      exact hD0 z hz hz0
    · refine ⟨-1, by simp, fun θ hθ => ?_⟩
      have := not_exists.1 hpos θ
      have h1 : D (θ, 0) ≤ 0 := le_of_not_gt fun h => this ⟨hθ, h⟩
      have := h1.lt_of_ne (hD0 θ hθ)
      linarith
  -- a band in which it increases along the radii
  obtain ⟨V₁, J, hV₁, hJ, hSV₁, hJ0, hVJ⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
    (isCompact_singleton (x := (0 : ℝ)))
    (((continuousOn_const (c := σ)).mul hDc).isOpen_inter_preimage hO isOpen_Ioi) (by
      rintro ⟨θ, t⟩ ⟨hθ, rfl : t = 0⟩
      exact ⟨hsub ⟨hθ, rfl⟩, hσD θ hθ⟩)
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ _ (hJ0 rfl)
  set s₀ := min (ε / 3) (min ((1 - a) / 3) (min ((b - 1) / 3) (1 / 3)))
  have hs : 0 < s₀ := by
    simp only [s₀, lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith, by norm_num⟩
  have hs' : s₀ ≤ ε / 3 ∧ s₀ ≤ (1 - a) / 3 ∧ s₀ ≤ (b - 1) / 3 ∧ s₀ ≤ 1 / 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s₀]
  obtain ⟨hsε, hsa, hsb, hs3⟩ := hs'
  set B := sphere (0 : ℂ) 1 ×ˢ Icc (-(2 * s₀)) (2 * s₀)
  have hB : ∀ p ∈ B, p ∈ O ∧ 0 < σ * D p := fun p hp =>
    hVJ ⟨hSV₁ hp.1, hεJ (mem_ball_zero_iff.2 (by
      rw [Real.norm_eq_abs]
      exact (abs_le.2 hp.2).trans_lt (by linarith)))⟩
  have hBc : IsCompact B := (isCompact_sphere _ _).prod isCompact_Icc
  obtain ⟨m, hm⟩ := (hBc.image_of_continuousOn (hDc.mono fun p hp => (hB p hp).1)).isBounded
    |>.exists_norm_le
  set L := σ / (2 * (|m| + 1))
  have hL : L ≠ 0 := div_ne_zero (fun h => by simp [h] at hσ) (by positivity)
  set h : ℂ → ℝ → ℝ := fun θ t => L * f ((1 + t) • θ)
  have hhd : ∀ θ t, (θ, t) ∈ B → HasDerivAt (h θ) (L * D (θ, t)) t := fun θ t hp => by
    have hline : HasDerivAt (fun u : ℝ => (1 + u) • θ) θ t := by
      simpa using ((hasDerivAt_id t).const_add 1).smul_const θ
    exact (((hfd.contDiffAt (hV.mem_nhds (hB _ hp).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hline).const_mul L
  have hLD : ∀ p ∈ B, 0 < L * D p ∧ |L * D p| ≤ 1 / 2 := fun p hp => by
    have hpos := (hB p hp).2
    refine ⟨by rw [show L * D p = σ * D p / (2 * (|m| + 1)) by simp only [L]; ring]; positivity, ?_⟩
    have h1 : |D p| ≤ m := by simpa using hm _ (mem_image_of_mem D hp)
    rw [abs_mul, abs_div, hσ, abs_of_pos (show (0 : ℝ) < 2 * (|m| + 1) by positivity),
      div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [le_abs_self m]
  have hz : (0 : ℝ) ∈ Icc (-(2 * s₀)) (2 * s₀) := ⟨by linarith, by linarith⟩
  have hh0 : ∀ θ : ℂ, ‖θ‖ = 1 → h θ 0 = 0 := fun θ hθ => by simp [h, hf0 θ hθ]
  have hmono : ∀ θ : ℂ, ‖θ‖ = 1 → StrictMonoOn (h θ) (Icc (-(2 * s₀)) (2 * s₀)) := fun θ hθ =>
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t ht => (hhd θ t ⟨mem_sphere_zero_iff_norm.2 hθ, ht⟩).continuousAt.continuousWithinAt)
      (fun t ht => (hhd θ t ⟨mem_sphere_zero_iff_norm.2 hθ, interior_subset ht⟩).hasDerivWithinAt)
      fun t ht => (hLD (θ, t) ⟨mem_sphere_zero_iff_norm.2 hθ, interior_subset ht⟩).1
  have hhle : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ t ∈ Icc (-(2 * s₀)) (2 * s₀), |h θ t| ≤ |t| / 2 :=
    fun θ hθ t ht => by
    have := (convex_Icc (-(2 * s₀)) (2 * s₀)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hhd θ u ⟨mem_sphere_zero_iff_norm.2 hθ, hu⟩).hasDerivWithinAt)
      (fun u hu => (hLD (θ, u) ⟨mem_sphere_zero_iff_norm.2 hθ, hu⟩).2) hz ht
    simp only [hh0 θ hθ, sub_zero, Real.norm_eq_abs] at this
    linarith
  have hhc : ContinuousOn (fun p : ℂ × ℝ => h p.1 p.2) B :=
    continuousOn_const.mul (hfd.continuousOn.comp (by fun_prop) fun p hp => (hB p hp).1)
  obtain ⟨P, hP, hPi, hP0, hPfix, hP1⟩ := exists_radial_motion hs (by linarith) hhc hmono hh0 hhle
  -- how far the function reaches on the band
  obtain ⟨δ, hδ, hδs, hδh⟩ : ∃ δ > (0 : ℝ), δ ≤ s₀ ∧
      ∀ θ ∈ sphere (0 : ℂ) 1, h θ (-s₀) ≤ -δ ∧ δ ≤ h θ s₀ := by
    obtain ⟨d, hd, hdle⟩ := (isCompact_sphere (0 : ℂ) 1).exists_forall_le' (a := (0 : ℝ))
      (f := fun θ => min (h θ s₀) (-(h θ (-s₀))))
      (fun x hx => ((hhc.comp (f := fun θ => (θ, s₀)) (by fun_prop)
        fun θ hθ => ⟨hθ, by linarith, by linarith⟩) x hx).min ((hhc.comp (f := fun θ => (θ, -s₀))
        (by fun_prop) fun θ hθ => ⟨hθ, by linarith, by linarith⟩) x hx).neg) fun θ hθ => by
          have h1 := hh0 θ (mem_sphere_zero_iff_norm.1 hθ)
          have h2 := hmono θ (mem_sphere_zero_iff_norm.1 hθ)
          exact lt_min (h1 ▸ h2 hz ⟨by linarith, by linarith⟩ hs)
            (neg_pos.2 (h1 ▸ h2 ⟨by linarith, by linarith⟩ hz (by linarith)))
    refine ⟨min d s₀, lt_min hd hs, min_le_right _ _, fun θ hθ => ?_⟩
    obtain ⟨h1, h2⟩ := le_min_iff.1 (hdle θ hθ)
    exact ⟨by linarith [min_le_left d s₀], by linarith [min_le_left d s₀]⟩
  let Mh : ℝ → ℂ ≃ₜ ℂ := fun τ =>
    ⟨⟨M.toFun τ, M.invFun τ, M.left_inv τ, M.right_inv τ⟩,
      (M.contMDiff_toFun_apply τ).continuous, (M.contMDiff_invFun_apply τ).continuous⟩
  have hMc : Continuous fun p : ℝ × ℂ => M.toFun p.1 p.2 := M.contMDiff_toFun.continuous
  have hMic : Continuous fun p : ℝ × ℂ => M.invFun p.1 p.2 := M.contMDiff_invFun.continuous
  refine ⟨fun τ => (P τ).symm.trans (Mh τ),
    KM ∪ {z : ℂ | ‖z‖ ∈ Icc (1 - 2 * s₀) (1 + 2 * s₀)}, L⁻¹, δ, inv_ne_zero hL, hδ, by linarith,
    hMc.comp (continuous_fst.prodMk hPi), hP.comp (continuous_fst.prodMk hMic),
    hKM.union ((isCompact_closedBall (0 : ℂ) (1 + 2 * s₀)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2),
    ?_, fun τ z hzK => ?_, fun z => ?_, fun θ hθ s hsd => ?_⟩
  · rintro z (hz | hz)
    · exact hKMA hz
    · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · have hz2 : 2 * s₀ ≤ |‖z‖ - 1| := le_of_not_gt fun hlt => hzK (.inr
      ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩)
    show M.toFun τ ((P τ).symm z) = z
    rw [(P τ).symm_apply_eq.2 (hPfix τ z hz2).symm]
    exact hfix τ z fun hz => hzK (.inl hz)
  · show M.toFun 0 ((P 0).symm z) = z
    rw [(P 0).symm_apply_eq.2 (hP0 z).symm, M.zero]
  · have hθS := mem_sphere_zero_iff_norm.2 hθ
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (show -s₀ ≤ s₀ by linarith)
      (fun u hu =>
        (hhd θ u ⟨hθS, by linarith [hu.1], by linarith [hu.2]⟩).continuousAt.continuousWithinAt)
      (show s ∈ Icc (h θ (-s₀)) (h θ s₀) from
        ⟨(hδh θ hθS).1.trans (abs_le.1 hsd).1, (abs_le.1 hsd).2.trans (hδh θ hθS).2⟩)
    have heq : (P 1).symm ((1 + s) • θ) = (1 + t) • θ :=
      (P 1).symm_apply_eq.2 (by rw [hP1 θ hθ t (abs_le.2 ht), hts])
    show M.toFun 1 ((P 1).symm ((1 + s) • θ)) ∈ U ∧ g (M.toFun 1 ((P 1).symm ((1 + s) • θ))) = _
    rw [heq]
    refine ⟨(hB (θ, t) ⟨hθS, by linarith [ht.1], by linarith [ht.2]⟩).1, ?_⟩
    rw [← hts]
    simp only [h, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]
    rfl

end Canon.Smoothing

end
