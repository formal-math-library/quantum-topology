import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.CrossingLoop
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# A positive meridian links its component once

A small circle about the middle strand of a chart links every closed curve that runs along that
strand, and keeps off the centre elsewhere, once. So a positive meridian of a component of a link
has linking number one with that component and zero with the others.

## Main results

* `Canon.eventually_linkingNumber_chart_meridian`
* `Canon.linkingNumber_chart_circle`
* `Canon.Link.linkingNumber_isMeridianLoop`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon

open Skein Skein.LinkingForm Skein.FrameParity GaussIntegral

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The middle strand of the model loop of a crossing runs up the second axis. -/
theorem Skein.LinkingForm.crossingLoop_eq_modelPoint {s : ℝ} (hs : s ∈ Icc (1 / 6 : ℝ) (1 / 3)) :
    crossingLoop s = modelPoint 0 (-2 * Real.cos (2 * π * s)) 0 ∧
      |-2 * Real.cos (2 * π * s)| ≤ 1 := by
  have hπ := Real.pi_pos
  have hc : |Real.cos (2 * π * s)| ≤ 1 / 2 := by
    refine abs_le.2 ⟨?_, ?_⟩
    · rw [← Real.cos_pi_div_three, ← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [hs.1]) (by linarith)
        (by nlinarith [hs.2])
    · rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [hs.2])
        (by nlinarith [hs.1])
  have h0 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * s) (by nlinarith [hs.1])
    (by nlinarith [hs.2])
  have hsin : 4 / 5 ≤ Real.sin (2 * π * s) := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * s), sq_abs (Real.cos (2 * π * s)),
      abs_nonneg (Real.cos (2 * π * s))]
  refine ⟨?_, by rw [abs_mul]; norm_num; linarith⟩
  rw [crossingLoop, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, neg_zero]

/-- A small meridian of the middle strand of a chart links once every closed curve that runs along
the strand and keeps off the centre elsewhere. -/
theorem eventually_linkingNumber_chart_meridian {φ : V3 → V3}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) {α : ℝ → V3} (hαc : Continuous α)
    (hαp : Periodic α 1) {g : ℝ → ℝ} (hg : Continuous g)
    (hQs : ∀ s ∈ Icc (1 / 6 : ℝ) (1 / 3),
      φ (crossingLoop s) = α (g (-2 * Real.cos (2 * π * s))))
    (hg1 : g 1 ≤ g (-1) + 1) (hfree : ∀ t ∈ Icc (g 1) (g (-1) + 1), α t ≠ φ 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 ∧ ∀ hd : AreDisjointLoops (φ ∘ meridian η) α,
      linkingNumber hd = 1 := by
  have hs := contDiff_of_isPositiveEmbedding hφ
  have c6 : Real.cos (2 * π * (1 / 6)) = 1 / 2 := by
    rw [show 2 * π * (1 / 6) = π / 3 by ring, Real.cos_pi_div_three]
  have c3 : Real.cos (2 * π * (1 / 3)) = -(1 / 2) := by
    rw [show 2 * π * (1 / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have e6 : φ (crossingLoop (1 / 6)) = α (g (-1)) := by
    rw [hQs _ (by norm_num), c6, show (-2 : ℝ) * (1 / 2) = -1 by norm_num]
  have e3 : φ (crossingLoop (1 / 3)) = α (g 1) := by
    rw [hQs _ (by norm_num), c3, show (-2 : ℝ) * -(1 / 2) = 1 by norm_num]
  have e7 : φ (crossingLoop (7 / 6)) = α (g (-1) + 1) := by
    rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, periodic_crossingLoop, e6, hαp]
  -- outside the strand both curves stay away from the centre
  have hQ1 : ∀ t ∈ Icc (1 / 3 : ℝ) (7 / 6), crossingLoop t ≠ 0 := by
    intro t ht e
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    simp [crossingLoop] at e0 e1
    have hs2 := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [e1] at hs2
    have hsin : Real.sin (2 * π * t) = -1 := by
      rcases sq_eq_one_iff.1 (by linarith : Real.sin (2 * π * t) ^ 2 = 1) with h' | h'
      · obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.1 h'
        have hk' : (1 / 4 : ℝ) + k = t :=
          mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
        have h1 : (0 : ℝ) < k := by linarith [ht.1]
        have h2 : (k : ℝ) < 1 := by linarith [ht.2]
        norm_cast at h1 h2
        omega
      · exact h'
    rw [hsin] at e0
    norm_num at e0
  set C : Set V3 := α '' Icc (g 1) (g (-1) + 1) ∪ (φ ∘ crossingLoop) '' Icc (1 / 3) (7 / 6)
  have hC : IsCompact C := (isCompact_Icc.image hαc).union
    (isCompact_Icc.image (hφ.1.continuous.comp contDiff_crossingLoop.continuous))
  have h0C : φ 0 ∉ C := by
    rintro (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    · exact hfree t ht e
    · exact hQ1 t ht (hφ.1.injective e)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hC.isClosed.isOpen_compl.mem_nhds h0C)
  have hout : ∀ x ∈ C, r ≤ ‖x - φ 0‖ := fun x hx => by
    by_contra hlt
    exact hball (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact (not_le.1 hlt).le)) hx
  have hsmall : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (meridian η t) - φ 0‖ < r / 2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => ‖φ (meridian z.1 z.2) - φ 0‖ := by
      have : Continuous fun z : ℝ × ℝ => meridian z.1 z.2 := by
        unfold meridian; exact continuous_modelPoint (by fun_prop) continuous_const (by fun_prop)
      exact ((hφ.1.continuous.comp this).sub continuous_const).norm
    exact (hc.continuousAt (x := (0, t))).eventually (Iio_mem_nhds (by
      simpa [meridian, show modelPoint 0 0 0 = (0 : V3) by ext i; fin_cases i <;> rfl]
        using half_pos hr))
  filter_upwards [nhdsWithin_le_nhds hsmall, Ioo_mem_nhdsGT one_pos] with η hη₁ hη
  refine ⟨hη.2, fun hd => ?_⟩
  have hm : ∀ t, ‖φ (meridian η t) - φ 0‖ ≤ r / 2 := fun t => by
    obtain ⟨t', ht', e⟩ := (periodic_meridian η).exists_mem_Ico₀ one_pos t
    rw [e]; exact (hη₁ t' (Ico_subset_Icc_self ht')).le
  obtain ⟨Λ, hΛ, heΛ⟩ := exists_log_gaussPhase hd.contDiff_left hd.periodic_left hr hm
  obtain ⟨hQm, hQlk⟩ := gaussLinkingIntegral_crossingLoop (η := η) hη
  have hQ : AreDisjointLoops (φ ∘ meridian η) (φ ∘ crossingLoop) := ⟨hd.contDiff_left,
    (hs.of_le (by simp)).comp contDiff_crossingLoop, hd.periodic_left,
    periodic_crossingLoop.comp φ, fun u v e => hQm.apply_ne v u (hφ.1.injective e).symm⟩
  have hlk : linkingNumber hQ = 1 := linkingNumber_eq_of_eq_intCast _ (by
    rw [gaussLinkingIntegral_comm hQ.symm, gaussLinkingIntegral_comp_chart hφ hQm, hQlk,
      Int.cast_one])
  obtain ⟨θ, hθ, eθ, pθ⟩ := hasLogShift_gaussPhase hQ
  obtain ⟨θ', hθ', eθ', pθ'⟩ := hasLogShift_gaussPhase hd
  -- on the strand the lifts differ by a constant
  have d1 := eqOn_const_of_exp_eq (c := 1) (isPreconnected_Icc (a := (1 / 6 : ℝ)) (b := 1 / 3))
    (f := fun s => θ s - θ' (g (-2 * Real.cos (2 * π * s)))) (by fun_prop) (fun s hs => by
      rw [Complex.exp_sub, eθ, eθ']
      simp only [Function.comp_apply, hQs s hs]
      exact div_self (gaussPhase_ne_zero _ _))
    _ (right_mem_Icc.2 (by norm_num)) _ (left_mem_Icc.2 (by norm_num))
  have d2 := eqOn_const_of_exp_eq (c := 1) (isPreconnected_Icc (a := (1 / 3 : ℝ)) (b := 7 / 6))
    (hθ.continuousOn.sub (hΛ.comp ((hφ.1.continuous.comp contDiff_crossingLoop.continuous)
      ).continuousOn fun t ht => hout _ (.inr (mem_image_of_mem _ ht))))
    (fun t ht => by
      rw [Pi.sub_apply, Complex.exp_sub, eθ, Function.comp_apply,
        heΛ _ (hout _ (.inr (mem_image_of_mem _ ht))), div_self (gaussPhase_ne_zero _ _)])
    _ (right_mem_Icc.2 (by norm_num)) _ (left_mem_Icc.2 (by norm_num))
  have d3 := eqOn_const_of_exp_eq (c := 1) (isPreconnected_Icc (a := g 1) (b := g (-1) + 1))
    (hθ'.continuousOn.sub (hΛ.comp hαc.continuousOn
      fun t ht => hout _ (.inl (mem_image_of_mem _ ht))))
    (fun t ht => by
      rw [Pi.sub_apply, Complex.exp_sub, eθ', Function.comp_apply,
        heΛ _ (hout _ (.inl (mem_image_of_mem _ ht))), div_self (gaussPhase_ne_zero _ _)])
    _ (right_mem_Icc.2 hg1) _ (left_mem_Icc.2 hg1)
  simp only [Pi.sub_apply, Function.comp_apply, c3, c6, e3, e7] at d1 d2 d3
  rw [show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, show (-2 : ℝ) * (1 / 2) = -1 by norm_num] at d1
  have p1 := pθ (1 / 6)
  have p2 := pθ' (g (-1))
  rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num, hlk] at p1
  have h : ((linkingNumber hd : ℂ) - 1) * (2 * π * Complex.I) = 0 := by
    push_cast at p1
    linear_combination d3 - d2 - d1 + p1 - p2
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))

namespace Link

/-- The coordinates of space with the middle axis upright. -/
private def upright : V3 →L[ℝ] V3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 2, p 0, p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

private lemma upright_apply (p : V3) : upright p = !₂[p 2, p 0, p 1] := rfl

private lemma isOrientationPreserving_upright :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) upright := by
  intro x
  refine PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
    (fun y _ => (upright.contDiff (n := ∞)).contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => ?_)
    (mem_univ x) ?_ (mem_univ x)
  · have hi : Injective upright := fun p q e => by
      have h0 := congrArg (fun v : V3 => v 0) e
      have h1 := congrArg (fun v : V3 => v 1) e
      have h2 := congrArg (fun v : V3 => v 2) e
      simp [upright_apply] at h0 h1 h2
      ext i; fin_cases i
      exacts [h1, h2, h0]
    rw [differential, mfderiv_eq_fderiv, upright.fderiv]
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := upright.toLinearMap)).1 hi⟩
  · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [differential, mfderiv_eq_fderiv, upright.fderiv]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, upright_apply]

end Link

/-- The horizontal unit circle of a positive chart links once every closed curve that runs up the
middle strand of the chart, keeps off the centre elsewhere and misses the punctured unit disc. -/
theorem linkingNumber_chart_circle {φ : V3 → V3}
    (hloc : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (hor : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    {α : ℝ → V3} {g : ℝ → ℝ} (hg : Continuous g)
    (hgα : ∀ z ∈ Icc (-1 : ℝ) 1, φ !₂[0, 0, z] = α (g z)) (hg1 : g 1 ≤ g (-1) + 1)
    (hfree : ∀ t ∈ Icc (g 1) (g (-1) + 1), α t ≠ φ 0)
    (hoff : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t u,
      φ !₂[r * Real.cos (2 * π * t), r * Real.sin (2 * π * t), 0] ≠ α u)
    (hd : AreDisjointLoops
      (fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) α) :
    linkingNumber hd = 1 := by
  have hsm : ContDiff ℝ ∞ φ :=
    contMDiff_iff_contDiff.1 (fun x => (hloc x).contMDiffAt)
  let Γ : ℝ × ℝ → V3 := fun p =>
    φ !₂[p.1 * Real.cos (2 * π * p.2), p.1 * Real.sin (2 * π * p.2), 0]
  have hΓ : ContDiff ℝ ∞ Γ := hsm.comp (contDiff_piLp' 2 fun k => by
    fin_cases k <;> simp <;> fun_prop)
  have hΓp : ∀ r, Periodic (fun t => Γ (r, t)) 1 := fun r t => by simp [Γ, mul_add]
  have hφ : IsPositiveEmbedding (standardOrientation 3) (φ ∘ Link.upright) :=
    isPositiveEmbedding_of_isOrientationPreserving
      (hsm.comp Link.upright.contDiff).contMDiff
      (hinj.comp fun p q e => by
        have h0 := congrArg (fun v : V3 => v 0) e
        have h1 := congrArg (fun v : V3 => v 1) e
        have h2 := congrArg (fun v : V3 => v 2) e
        simp [Link.upright_apply] at h0 h1 h2
        ext k; fin_cases k
        exacts [h1, h2, h0])
      (IsOrientationPreserving.comp hor Link.isOrientationPreserving_upright
        (fun y => (hloc y).mdifferentiableAt (by simp))
        fun y => Link.upright.differentiableAt.mdifferentiableAt)
  obtain ⟨η, ⟨hη1, hlk⟩, hη0⟩ := ((eventually_linkingNumber_chart_meridian hφ
    hd.contDiff_right.continuous hd.periodic_right hg
    (fun u hu => by
      obtain ⟨e, he⟩ := crossingLoop_eq_modelPoint hu
      rw [Function.comp_apply, e, ← hgα _ (abs_le.1 he)]
      exact congrArg φ (by ext k; fin_cases k <;> simp [Link.upright_apply]))
    hg1 fun t ht e => hfree t ht (e.trans (congrArg φ (map_zero _)))).and
      self_mem_nhdsWithin).exists
  have hm : (φ ∘ Link.upright) ∘ Skein.LinkingForm.meridian η =
      fun t => Γ (η, t + -1 / 4) :=
    funext fun t => congrArg φ (by
      rw [show 2 * π * (t + -1 / 4) = 2 * π * t - π / 2 by ring, Real.cos_sub_pi_div_two,
        Real.sin_sub_pi_div_two]
      ext k; fin_cases k <;> simp [Link.upright_apply, Skein.LinkingForm.meridian])
  have hne : ∀ x ∈ uIcc η 1, ∀ t u, Γ (x, t) ≠ α u := fun x hx => by
    rw [uIcc_of_le hη1.le] at hx
    exact hoff x ⟨lt_of_lt_of_le hη0 hx.1, hx.2⟩
  have hdη : AreDisjointLoops (fun t => Γ (η, t)) α :=
    ⟨(hΓ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp), hd.contDiff_right, hΓp η,
      hd.periodic_right, hne η left_mem_uIcc⟩
  have hdm : AreDisjointLoops ((φ ∘ Link.upright) ∘ Skein.LinkingForm.meridian η) α := by
    rw [hm]
    exact ⟨hdη.contDiff_left.comp (contDiff_id.add contDiff_const), hdη.contDiff_right,
      fun t => by
        show Γ (η, t + 1 + -1 / 4) = Γ (η, t + -1 / 4)
        rw [add_right_comm]; exact hΓp η _,
      hdη.periodic_right, fun t u => hdη.apply_ne _ u⟩
  refine linkingNumber_eq_of_eq_intCast _ ?_
  have hcast : gaussLinkingIntegral (fun t => Γ (1, t)) α =
      gaussLinkingIntegral (fun t => Γ (η, t)) α := by
    have : PreconnectedSpace ↥(uIcc η 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
    have hc : Continuous fun q : uIcc η 1 × ℝ => ((q.1 : ℝ), q.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact gaussLinkingIntegral_eq_of_homotopy (X := uIcc η 1) (Γ := fun x t => Γ ((x : ℝ), t))
      (Δ := fun _ => α) (hΓ.continuous.comp hc)
      (((contDiff_deriv_snd (show ContDiff ℝ ∞ (uncurry fun x t => Γ (x, t)) from
        hΓ)).continuous).comp hc)
      (hd.contDiff_right.continuous.comp continuous_snd)
      ((hd.contDiff_right.continuous_deriv le_rfl).comp continuous_snd)
      (fun x => ⟨(hΓ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
        hd.contDiff_right, hΓp x, hd.periodic_right, hne x x.2⟩)
      ⟨1, right_mem_uIcc⟩ ⟨η, left_mem_uIcc⟩
  rw [show (fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) = fun t => Γ (1, t) from
    funext fun t => by simp [Γ], hcast, ← linkingNumber_cast hdη, Int.cast_inj, ← hlk hdm,
    linkingNumber_comm hdη.symm, ← GridPolygon.linkingNumber_shift hdη.symm (-1 / 4),
    linkingNumber_comm hdm.symm]
  simp only [hm]

namespace Link

/-- A positive meridian of a component links it once and no other component. -/
theorem linkingNumber_isMeridianLoop {L : Link} {i : Fin L.numComponents}
    {γ : C(Circle, ↥L.imageᶜ)}
    (h : IsMeridianLoop (standardOrientation 3) L.image (L.curve i) univ γ)
    (j : Fin L.numComponents)
    (hd : AreDisjointLoops
      (fun t => (γ (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3))) (L.curve j)) :
    Canon.linkingNumber hd = if j = i then 1 else 0 := by
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := h
  have hsm : ContDiff ℝ ∞ φ :=
    contMDiff_iff_contDiff.1 (fun x => (hloc x).contMDiffAt)
  -- the circles about the axis in the chart
  let Γ : ℝ × ℝ → V3 := fun p =>
    φ !₂[p.1 * Real.cos (2 * π * p.2), p.1 * Real.sin (2 * π * p.2), 0]
  have hΓ : ContDiff ℝ ∞ Γ := hsm.comp (contDiff_piLp' 2 fun k => by
    fin_cases k <;> simp <;> fun_prop)
  have hΓp : ∀ r, Periodic (fun t => Γ (r, t)) 1 := fun r t => by simp [Γ, mul_add]
  have hγ : (fun t => (γ (Circle.exp (2 * π * t)) : V3)) = fun t => Γ (1, t) := funext fun t => by
    rw [hw]; rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; simp [Γ]
  have hax : ∀ {r t : ℝ}, Γ (r, t) ∈ L.image → r = 0 := fun {r t} hm => by
    obtain ⟨h0, h1⟩ := (hK _).1 hm
    simp at h0 h1
    rcases h0 with h0 | h0
    · exact h0
    · refine h1.resolve_right fun h1 => ?_
      simpa [h0, h1] using Real.sin_sq_add_cos_sq (2 * π * t)
  have hmem : ∀ k u, L.curve k u ∈ L.image := fun k u => mem_iUnion.2 ⟨k, u, rfl⟩
  have hcast : ∀ r, (∀ x ∈ uIcc r 1, ∀ t u, Γ (x, t) ≠ L.curve j u) →
      gaussLinkingIntegral (fun t => Γ (1, t)) (L.curve j) = gaussLinkingIntegral
        (fun t => Γ (r, t)) (L.curve j) :=
    fun r hne => by
      have : PreconnectedSpace ↥(uIcc r 1) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
      have hc : Continuous fun q : uIcc r 1 × ℝ => ((q.1 : ℝ), q.2) :=
        (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      exact gaussLinkingIntegral_eq_of_homotopy (X := uIcc r 1) (Γ := fun x t => Γ ((x : ℝ), t))
        (Δ := fun _ => L.curve j) (hΓ.continuous.comp hc)
        (((contDiff_deriv_snd (show ContDiff ℝ ∞ (uncurry fun x t => Γ (x, t)) from
          hΓ)).continuous).comp hc)
        ((L.smooth j).continuous.comp continuous_snd)
        (((L.smooth j).continuous_deriv (by simp)).comp continuous_snd)
        (fun x => ⟨(hΓ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
          (L.smooth j).of_le (by simp), hΓp x, L.periodic j, hne x x.2⟩)
        ⟨1, right_mem_uIcc⟩ ⟨r, left_mem_uIcc⟩
  have hs0 : Γ (0, 0) = L.curve i (s 0) := by
    rw [← (hsa 0).2]
    exact congrArg φ (by ext k; fin_cases k <;> simp)
  split_ifs with hji
  · subst hji
    have hlt : s 1 < s (-1) + 1 := by
      by_contra hle
      obtain ⟨z, hz, hzs⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
        hsc.continuousOn (show s (-1) + 1 ∈ Icc (s (-1)) (s 1) from
          ⟨by linarith, not_lt.1 hle⟩)
      have e := congrArg (fun p : V3 => p 2) (hinj ((hsa z).2.trans
        ((congrArg _ hzs).trans ((L.periodic j _).trans (hsa (-1)).2.symm))))
      simp at e
      rw [e] at hzs
      linarith
    have e1 : (fun t => Γ (1, t)) =
        fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0] := funext fun t => by simp [Γ]
    have hd' := hd
    simp only [hγ, e1] at hd'
    refine linkingNumber_eq_of_eq_intCast _ ?_
    rw [hγ, e1, ← linkingNumber_cast hd', linkingNumber_chart_circle hloc hinj hor hsc
      (fun z _ => (hsa z).2) hlt.le (fun t ht e => ?_)
      (fun r hr t u e => hr.1.ne' (hax (r := r) (t := t) (e.symm ▸ hmem j u : φ _ ∈ L.image))) hd',
        Int.cast_one]
    obtain ⟨-, n, hn⟩ := L.eq_imp j j t (s 0) (e.trans ((hsa 0).2.symm.trans
      (congrArg φ (by ext k; fin_cases k <;> simp))).symm)
    have h1 := hs (show (-1 : ℝ) < 0 by norm_num)
    have h2 := hs (show (0 : ℝ) < 1 by norm_num)
    have h3 : (-1 : ℝ) < n := by linarith [ht.2]
    have h4 : (n : ℝ) < 0 := by linarith [ht.1]
    norm_cast at h3 h4
    omega
  · -- a circle about the axis shrinks to a point off the other component
    have hne : ∀ x ∈ uIcc (0 : ℝ) 1, ∀ t u, Γ (x, t) ≠ L.curve j u := fun x _ t u e => by
      obtain rfl := hax (e ▸ hmem j u : Γ (x, t) ∈ L.image)
      refine hji (L.eq_imp j i u (s 0) ?_).1
      rw [← e, ← hs0]
      simp [Γ]
    refine linkingNumber_eq_of_eq_intCast _ ?_
    rw [hγ, hcast 0 hne]
    simp [gaussLinkingIntegral, Γ, Matrix.det_fin_three]

end Link

end Canon

end
