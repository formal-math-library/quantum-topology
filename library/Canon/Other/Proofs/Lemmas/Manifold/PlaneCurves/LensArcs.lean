import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArc
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneInterleave
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LensCoord
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.RegularCurve

/-!
# Arcs across the half disc

A curve that crosses the axis or the semicircle transversally is near the crossing a graph over the
relative height. An immersed arc across the half disc becomes an arc of the half plane, and disjoint
arcs across it have their ends in the same order on both sides.
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Real

namespace Canon.PlaneCurves

variable {C : Set ℂ}

/-- Where a side is crossed transversally so is the level line of the relative height. -/
theorem surjective_fderiv_prod_lensCoord {x : ℂ} {q h : ℂ → ℝ} {c : ℝ} (hx : |x.re| < 1)
    (hq : DifferentiableAt ℝ q x) (hh : DifferentiableAt ℝ h x) (hc : c ≠ 0)
    (he : fderiv ℝ (fun z => (lensCoord z).im) x = c • fderiv ℝ h x)
    (hs : Surjective (fderiv ℝ (fun z => (q z, h z)) x)) :
    Surjective (fderiv ℝ (fun z => (q z, (lensCoord z).im)) x) := by
  have hη : DifferentiableAt ℝ (fun z => (lensCoord z).im) x :=
    (imCLM.contDiff.contDiffAt.comp x (contDiffAt_lensCoord hx)).differentiableAt (n := ∞) (by simp)
  rw [hq.fderiv_prodMk hh] at hs
  rw [hq.fderiv_prodMk hη, he]
  rintro ⟨a, b⟩
  obtain ⟨v, hv⟩ := hs (a, b / c)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  refine ⟨v, Prod.ext h1 ?_⟩
  show c * fderiv ℝ h x v = b
  rw [show fderiv ℝ h x v = b / c from h2, mul_div_cancel₀ _ hc]

/-- A curve crossing a level line of the relative height is near it a graph over that height. -/
theorem exists_graph_lensCoord {x : ℂ} (hx : |x.re| < 1) (hxC : x ∈ C)
    (h : ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ q U ∧
      C ∩ U = U ∩ q ⁻¹' {0} ∧ Surjective (fderiv ℝ (fun z => (q z, (lensCoord z).im)) x)) :
    ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ (lensCoord x).im ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
      g (lensCoord x).im = x.re ∧
      ∀ᶠ z in 𝓝 x, z ∈ C ↔ z.re = g (lensCoord z).im := by
  obtain ⟨q, U, hU, hxU, hq, hqC, hd⟩ := h
  set S : Set ℂ := {z | |z.re| < 1}
  have hS : IsOpen S := isOpen_lt continuous_re.abs continuous_const
  have hbij : Bijective (fderiv ℝ (fun z => (q z, (lensCoord z).im)) x) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun z => (q z, (lensCoord z).im)) x : ℂ →ₗ[ℝ] ℝ × ℝ))
      (by simp [Complex.finrank_real_complex])).2 hd, hd⟩
  obtain ⟨ψ, hxψ, hψU, hψ, -, hψs⟩ := exists_smoothChart (hU.inter hS)
    ((hq.mono inter_subset_left).prodMk fun z hz =>
      (imCLM.contDiff.contDiffAt.comp z (contDiffAt_lensCoord hz.2)).contDiffWithinAt)
    ⟨hxU, hx⟩ hbij
  have hψC : ∀ z ∈ ψ.source, z ∈ C ↔ (ψ z).1 = 0 := fun z hz => by
    rw [hψ hz]
    exact ⟨fun h' => (hqC.subset ⟨h', (hψU hz).1⟩).2,
      fun h' => (hqC.superset ⟨(hψU hz).1, h'⟩).1⟩
  have hψ2 : ∀ z ∈ ψ.source, (ψ z).2 = (lensCoord z).im := fun z hz => by
    rw [hψ hz]
    rfl
  set W : Set ℝ := (fun b => ((0 : ℝ), b)) ⁻¹' ψ.target
  set g : ℝ → ℝ := fun b => (ψ.symm (0, b)).re
  have hpt : ψ x = ((0 : ℝ), (lensCoord x).im) :=
    Prod.ext ((hψC x hxψ).1 hxC) (hψ2 x hxψ)
  have hW : IsOpen W := ψ.open_target.preimage (by fun_prop)
  have hxW : (lensCoord x).im ∈ W := by
    show ((0 : ℝ), (lensCoord x).im) ∈ ψ.target
    rw [← hpt]
    exact ψ.map_source hxψ
  refine ⟨g, W, hW, hxW, reCLM.contDiff.comp_contDiffOn
    (hψs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun b hb => hb),
    by simp only [g]; rw [← hpt, ψ.left_inv hxψ], ?_⟩
  have hη : ContinuousAt (fun z => (lensCoord z).im) x :=
    continuous_im.continuousAt.comp (contDiffAt_lensCoord hx).continuousAt
  filter_upwards [ψ.open_source.mem_nhds hxψ, hη.eventually_mem (hW.mem_nhds hxW)] with z hz hzW
  refine ⟨fun hzC => ?_, fun he => ?_⟩
  · simp only [g]
    rw [show ((0 : ℝ), (lensCoord z).im) = ψ z from
      Prod.ext ((hψC z hz).1 hzC).symm (hψ2 z hz).symm, ψ.left_inv hz]
  · set z' := ψ.symm (0, (lensCoord z).im)
    have hz' : z' ∈ ψ.source := ψ.map_target hzW
    have h1 : (lensCoord z').im = (lensCoord z).im := by
      rw [← hψ2 z' hz', ψ.right_inv hzW]
    have h2 : lensCoord z' = lensCoord z :=
      Complex.ext (by rw [lensCoord_re, lensCoord_re, he]) h1
    have h3 : z' = z := by
      rw [← lensPoint_lensCoord (hψU hz').2, h2, lensPoint_lensCoord (hψU hz).2]
    rw [← h3, hψC z' hz', ψ.right_inv hzW]

/-- A path stands still where its coordinates do. -/
theorem deriv_eq_zero_of_lensCoord {γ : ℝ → ℂ} {t : ℝ} (hγ : ContinuousAt γ t)
    (hre : |(γ t).re| < 1) (h : HasDerivAt (fun t => lensCoord (γ t)) 0 t) : deriv γ t = 0 := by
  have hp : HasFDerivAt lensPoint (fderiv ℝ lensPoint (lensCoord (γ t))) (lensCoord (γ t)) :=
    ((contDiffAt_lensPoint (by rwa [lensCoord_re])).differentiableAt (n := ∞)
      (by simp)).hasFDerivAt
  have hcomp := hp.comp_hasDerivAt t h
  rw [map_zero] at hcomp
  refine (hcomp.congr_of_eventuallyEq ?_).deriv
  filter_upwards [(continuous_re.abs.continuousAt.comp hγ).eventually_lt_const hre] with s hs
  exact (lensPoint_lensCoord hs).symm

/-- An immersed path across the half disc, transversal at both ends to the level lines of the
relative height, is an arc of the half plane. -/
theorem isHalfPlaneArc_lensPlane {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) (hi : InjOn γ (Icc 0 1))
    (hre : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).re| < 1) (hmid : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ openLens)
    (h0 : (lensCoord (γ 0)).im = 0) (h1 : (lensCoord (γ 1)).im = 1)
    (ht0 : deriv (fun t => (lensCoord (γ t)).im) 0 ≠ 0)
    (ht1 : deriv (fun t => (lensCoord (γ t)).im) 1 ≠ 0) :
    IsHalfPlaneArc (lensPlane ∘ γ) := by
  set S : Set ℂ := {z | |z.re| < 1}
  have hS : IsOpen (γ ⁻¹' S) :=
    (isOpen_lt continuous_re.abs continuous_const).preimage hγ.continuous
  have hρ : ∀ t ∈ γ ⁻¹' S, ∃ d : ℂ, HasDerivAt (fun t => lensCoord (γ t)) d t ∧
      (d = 0 → deriv γ t = 0) ∧ ∃ k : ℝ, 0 < k ∧
      HasDerivAt (lensPlane ∘ γ) (lensPlane (γ t) * ((k * d.re : ℝ) + (π * d.im : ℝ) * I)) t := by
    intro t ht
    have hρt : HasDerivAt (fun t => lensCoord (γ t)) (deriv (fun t => lensCoord (γ t)) t) t :=
      (((contDiffAt_lensCoord ht).comp t hγ.contDiffAt).differentiableAt (n := ∞)
        (by simp)).hasDerivAt
    refine ⟨_, hρt, fun h => deriv_eq_zero_of_lensCoord hγ.continuous.continuousAt ht (h ▸ hρt),
      1 / (1 + (γ t).re) + 1 / (1 - (γ t).re), ?_, ?_⟩
    · have h := abs_lt.1 (show |(γ t).re| < 1 from ht)
      exact add_pos (one_div_pos.2 (by linarith)) (one_div_pos.2 (by linarith))
    · have h := abs_lt.1 (show |(γ t).re| < 1 from ht)
      have hr := reCLM.hasFDerivAt.comp_hasDerivAt t hρt
      have hI := imCLM.hasFDerivAt.comp_hasDerivAt t hρt
      have hl := (((hr.const_add 1).log (by simp; linarith)).sub
        ((hr.const_sub 1).log (by simp; linarith))).ofReal_comp.add
          (((hI.const_mul π)).ofReal_comp.mul_const I)
      refine hl.cexp.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun s => rfl)
      simp only [lensPlane, lensLog, comp_apply, reCLM_apply, imCLM_apply, Pi.sub_apply,
        lensCoord_re, Pi.add_apply]
      congr 1
      push_cast
      ring
  have hmemS : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ γ ⁻¹' S := hre
  have hη : ∀ t ∈ Icc (0 : ℝ) 1, (lensCoord (γ t)).im ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, h0]; simp
    rcases ht.2.eq_or_lt with e' | e'
    · rw [e', h1]; simp
    exact Ioo_subset_Icc_self ((mem_openLens_iff (hre t ht)).1 (hmid t ⟨e, e'⟩))
  have hIoc : ∀ t ∈ Icc (0 : ℝ) 1, (lensCoord (γ t)).im ∈ Ioc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [(hη t ht).1], (hη t ht).2⟩
  have htrans : ∀ t ∈ Icc (0 : ℝ) 1, (lensCoord (γ t)).im = 0 ∨ (lensCoord (γ t)).im = 1 →
      deriv (fun t => (lensCoord (γ t)).im) t ≠ 0 → (deriv (lensPlane ∘ γ) t).im ≠ 0 := by
    intro t ht hend hne
    obtain ⟨d, hd', -, k, -, hu⟩ := hρ t (hmemS t ht)
    have hdi : d.im ≠ 0 := by
      rwa [show deriv (fun t => (lensCoord (γ t)).im) t = d.im from
        (imCLM.hasFDerivAt.comp_hasDerivAt t hd').deriv] at hne
    have hP : (lensPlane (γ t)).re ≠ 0 := fun e => exp_ne_zero (lensLog (lensCoord (γ t)))
      (Complex.ext e (im_lensPlane_eq_zero hend))
    rw [hu.deriv, mul_im, im_lensPlane_eq_zero hend]
    simp [Real.pi_ne_zero, hdi, hP]
  refine ⟨⟨γ ⁻¹' S, hS, hre, fun t ht => ((contDiffAt_lensPlane ht).comp t
    hγ.contDiffAt).contDiffWithinAt⟩, fun t ht => ?_, fun s hs t ht e => ?_, fun t ht =>
    im_lensPlane_pos (hmid t ht), im_lensPlane_eq_zero (.inl h0), im_lensPlane_eq_zero (.inr h1),
    htrans 0 (by simp) (.inl h0) ht0, htrans 1 (by simp) (.inr h1) ht1⟩
  · obtain ⟨d, -, hz, k, hk, hu⟩ := hρ t (hmemS t ht)
    rw [hu.deriv]
    refine mul_ne_zero (exp_ne_zero _) fun e => hd t ht (hz ?_)
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [hk.ne', Real.pi_ne_zero] at e1 e2
    exact Complex.ext e1 e2
  · exact hi hs ht (by
      rw [← lensPlaneInv_lensPlane (hre s hs) (hIoc s hs),
        show lensPlane (γ s) = lensPlane (γ t) from e,
        lensPlaneInv_lensPlane (hre t ht) (hIoc t ht)])

/-- Disjoint paths across the half disc have their upper ends in the order of the lower ones. -/
theorem re_lt_re_of_disjoint {c c' : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hc' : ContinuousOn c' (Icc 0 1))
    (hη : ∀ t ∈ Icc (0 : ℝ) 1, |(c t).re| < 1 ∧ c t ∈ upperHalfBall)
    (hη' : ∀ t ∈ Icc (0 : ℝ) 1, |(c' t).re| < 1 ∧ c' t ∈ upperHalfBall)
    (h0 : (lensCoord (c 0)).im = 0) (h0' : (lensCoord (c' 0)).im = 0)
    (h1 : (lensCoord (c 1)).im = 1) (h1' : (lensCoord (c' 1)).im = 1)
    (hdisj : Disjoint (c '' Icc 0 1) (c' '' Icc 0 1)) (hlt : (c 0).re < (c' 0).re) :
    (c 1).re < (c' 1).re := by
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c s ≠ c' t := fun s hs t ht e =>
    disjoint_left.1 hdisj (mem_image_of_mem c hs) (e ▸ mem_image_of_mem c' ht)
  have hle : (c' 1).re ≠ (c 1).re := fun e => hne 1 (by simp) 1 (by simp) <| by
    have h2 : lensCoord (c 1) = lensCoord (c' 1) :=
      Complex.ext (by rw [lensCoord_re, lensCoord_re, e]) (by rw [h1, h1'])
    rw [← lensPoint_lensCoord (hη 1 (by simp)).1, h2, lensPoint_lensCoord (hη' 1 (by simp)).1]
  by_contra hgt
  replace hgt : (c' 1).re < (c 1).re := (not_lt.1 hgt).lt_of_ne hle
  set R : ℝ → ℝ := fun x => (1 + x) / (1 - x)
  have hR : ∀ {x y : ℝ}, |x| < 1 → |y| < 1 → x < y → R x < R y := fun {x y} hx hy hxy => by
    have := abs_lt.1 hx
    have := abs_lt.1 hy
    simp only [R]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hR0 : ∀ {x : ℝ}, |x| < 1 → 0 < R x := fun {x} hx => by
    have := abs_lt.1 hx
    exact div_pos (by linarith) (by linarith)
  have hP0 : ∀ z, |z.re| < 1 → (lensCoord z).im = 0 → lensPlane z = (R z.re : ℝ) := fun z hz h => by
    have := abs_lt.1 hz
    rw [lensPlane, lensLog, h, lensCoord_re, mul_zero, ofReal_zero, zero_mul, add_zero,
      ← ofReal_exp, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
  have hP1 : ∀ z, |z.re| < 1 → (lensCoord z).im = 1 → lensPlane z = (-R z.re : ℝ) :=
    fun z hz h => by
    have := abs_lt.1 hz
    rw [lensPlane, lensLog, h, lensCoord_re, mul_one, exp_add, exp_pi_mul_I, ← ofReal_exp,
      Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
    push_cast [R]
    ring
  have hcont : ∀ d : ℝ → ℂ, ContinuousOn d (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, |(d t).re| < 1) →
      ContinuousOn (fun t => -I * lensPlane (d t)) (Icc 0 1) := fun d hd hd1 =>
    continuousOn_const.mul fun t ht =>
      (contDiffAt_lensPlane (hd1 t ht)).continuousAt.comp_continuousWithinAt (hd t ht)
  have hpos : ∀ z, |z.re| < 1 → z ∈ upperHalfBall → 0 ≤ (-I * lensPlane z).re := fun z hz hzH => by
    have h := (mem_upperHalfBall_iff hz).1 hzH
    simp only [mul_re, neg_re, I_re, neg_zero, zero_mul, neg_im, I_im, zero_sub]
    rw [neg_mul, one_mul, neg_neg, lensPlane, exp_im]
    refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;>
      simp [lensLog, -lensCoord_im] <;> nlinarith [Real.pi_pos, h.1, h.2]
  obtain ⟨s, hs, t, ht, e⟩ := exists_eq_of_interleaved (u := fun t => -I * lensPlane (c' t))
    (v := fun t => -I * lensPlane (c t)) (hcont c' hc' fun t ht => (hη' t ht).1)
    (hcont c hc fun t ht => (hη t ht).1) (fun t ht => hpos _ (hη' t ht).1 (hη' t ht).2)
    (fun t ht => hpos _ (hη t ht).1 (hη t ht).2)
    (by simp [hP0 _ (hη' 0 (by simp)).1 h0']) (by simp [hP1 _ (hη' 1 (by simp)).1 h1'])
    (by simp [hP0 _ (hη 0 (by simp)).1 h0]) (by simp [hP1 _ (hη 1 (by simp)).1 h1])
    (by
      simp [hP0 _ (hη' 0 (by simp)).1 h0', hP0 _ (hη 0 (by simp)).1 h0]
      linarith [hR (hη 0 (by simp)).1 (hη' 0 (by simp)).1 hlt])
    (by
      simp [hP1 _ (hη' 1 (by simp)).1 h1', hP0 _ (hη 0 (by simp)).1 h0]
      linarith [hR0 (hη 0 (by simp)).1, hR0 (hη' 1 (by simp)).1])
    (by
      simp [hP1 _ (hη' 1 (by simp)).1 h1', hP1 _ (hη 1 (by simp)).1 h1]
      linarith [hR (hη' 1 (by simp)).1 (hη 1 (by simp)).1 hgt])
  have hmul := mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e
  refine hne t ht s hs ?_
  have hIoc : ∀ z, |z.re| < 1 → z ∈ upperHalfBall → (lensCoord z).im ∈ Ioc (-1 : ℝ) 1 :=
    fun z hz hzH => by
      have h := (mem_upperHalfBall_iff hz).1 hzH
      exact ⟨by linarith [h.1], h.2⟩
  rw [← lensPlaneInv_lensPlane (hη t ht).1 (hIoc _ (hη t ht).1 (hη t ht).2), ← hmul,
    lensPlaneInv_lensPlane (hη' s hs).1 (hIoc _ (hη' s hs).1 (hη' s hs).2)]

end Canon.PlaneCurves

end
