/-
The two-form of the zeros of a path of spinors in the direction of the time.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingSlice

/-!
# The two-form of the zeros in the direction of the time

The part `α` of a path of spinors over `ℝ × Y` is a section of a complex line bundle. The two-form
of its zeros vanishes in the direction of the time if the path is constant. In general it is bounded
there by the derivatives of the path in the time.

## Main result

* `SeibergWitten.LargeField.IsWindingForm.abs_apply_time_le`
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace ComplexConjugate Topology
open Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

/-- The bound behind that of the two-form. -/
private theorem abs_le_of_two_pi_mul_eq {T I c s s' b : ℝ}
    (h : 2 * Real.pi * T = 16 * s' * I - (1 - s) * (c / 2)) (hs' : 0 ≤ s') (hs'2 : s' ≤ 2)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hI : |I| ≤ b) : |T| ≤ 6 * b + |c| := by
  have h1 : |16 * s' * I| ≤ 32 * b := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) hI (abs_nonneg _) (by norm_num)
  have h2 : |(1 - s) * (c / 2)| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg (by linarith), abs_div, abs_two]
    nlinarith [abs_nonneg c]
  have h3 : 2 * Real.pi * |T| ≤ 32 * b + |c| := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, h]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  nlinarith [Real.pi_gt_three, abs_nonneg T, abs_nonneg c, (abs_nonneg I).trans hI]

/-- The part `α` of a spinor is not longer than the spinor. -/
theorem norm_alphaPart_le {w n : Fin 3 → ℝ} (hw : w ⬝ᵥ w = 1) (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) :
    ‖alphaPart w n φ‖ ≤ ‖φ‖ := by
  have h := norm_sub_le φ (imQ w * φ * imQ n)
  rw [norm_mul, norm_mul, norm_imQ hw, norm_imQ hn, one_mul, mul_one] at h
  rw [alphaPart, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- The derivative of the part `α` in the time. -/
theorem deriv_alphaPath (hz : MonopoleFloer.IsSmoothFamily z) (t : ℝ) (y : Y) :
    deriv (fun s => alphaPath he u v z s y) t =
      alphaPart (v y) (direction he u y) (deriv (fun s => (z s).2 y) t) := by
  have h1 := (IsSmoothFunctionFamily.differentiableAt (u := fun t => (z t).2) hz.2 y t).hasDerivAt
  exact HasDerivAt.deriv ((h1.sub ((h1.const_mul _).mul_const _)).const_smul (1 / 2 : ℝ))

include hdir in
/-- The curvature of a constant connection vanishes in the direction of the time. -/
theorem connectionCurvature_time {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]} {W : Set (ℂ × ℂ)}
    (hW : IsOpen W) (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W)
    (hq : ContDiffOn ℝ ∞ q W) {Ψ : ℂ × ℂ → ℂ × ℂ} {B : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hΨ : ∀ p, HasFDerivAt Ψ B p) {p : ℂ × ℂ} (hp : Ψ p ∈ W) {s : ℂ × ℂ → ℝ} {x : ℂ × ℂ}
    (hx : B x = 0) (y : ℂ × ℂ) :
    connectionCurvature (lineConnection he u 0 (fun p => (s p, (Φ (Ψ p)).2)) fun p => q (Ψ p))
      p x y = 0 := by
  set G := lineConnection he u 0 Φ q
  have hG : DifferentiableAt ℝ G (Ψ p) :=
    ((contDiffOn_lineConnection (he := he) (a := 0) hdir hW hΦ hq contMDiff_const).contDiffAt
      (hW.mem_nhds hp)).differentiableAt (by simp)
  have h1 : lineConnection he u 0 (fun p => (s p, (Φ (Ψ p)).2)) (fun p => q (Ψ p)) =ᶠ[𝓝 p]
      fun p => (G (Ψ p)).comp B := by
    filter_upwards [(hΨ p).continuousAt.preimage_mem_nhds (hW.mem_nhds hp)] with p' hp'
    have h2 := lineConnection_comp (he := he) (u := u) (a := 0) (q := q) (Ψ := Ψ) (p := p')
      ((hΦ.contMDiffAt (hW.mem_nhds hp')).of_le (by simp)) (hΨ p').differentiableAt
      ((hq.contDiffAt (hW.mem_nhds hp')).differentiableAt (by simp))
    rw [(hΨ p').fderiv] at h2
    exact h2
  have h2 := ((hG.hasFDerivAt.comp p (hΨ p)).clm_comp (hasFDerivAt_const B p))
  have h3 := h1.fderiv_eq.trans h2.fderiv
  rw [connectionCurvature, h3]
  simp [hx]

include hdir hn hv hv1 in
/-- **The two-form of the zeros in the direction of the time.** -/
theorem IsWindingForm.abs_apply_time_le [CompactSpace Y] [T2Space Y]
    {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} (hτ : IsWindingForm he u v z τ)
    (hz : MonopoleFloer.IsSmoothFamily z) (t : ℝ) (y : Y) (k : Fin 3) :
    |τ (t, y) ![(1, 0), (0, e k y)]| ≤ 6 * (‖deriv (fun s => (z s).2 y) t‖ *
      gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y) +
        |deriv (fun s => (z s).1 y k) t| := by
  obtain ⟨Φ₀, U, hU, hΦ₀, p₀, hp₀, hpy, hs⟩ := exists_surjective_boxDeriv ((0 : ℝ), y)
  obtain rfl : (Φ₀ p₀).2 = y := congrArg Prod.snd hpy
  obtain ⟨W, q, hW, hpW, hWU, hq, hq1⟩ := exists_line_section (he := he) (u := u) hdir hn hv hv1 hU
    hΦ₀ hp₀
  obtain ⟨x₀, hx₀⟩ := hs (0, e k (Φ₀ p₀).2)
  set B : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight x₀
  set Ψ : ℂ × ℂ → ℂ × ℂ := fun p => p₀ + B p
  have hΨ (p : ℂ × ℂ) : HasFDerivAt Ψ B p := B.hasFDerivAt.const_add p₀
  have hΨs : ContDiff ℝ ∞ Ψ := contDiff_const.add B.contDiff
  have hΨ0 : Ψ 0 = p₀ := by simp [Ψ]
  set Φ : ℂ × ℂ → ℝ × Y := fun p => (t + p.1.re, (Φ₀ (Ψ p)).2)
  set W' : Set (ℂ × ℂ) := Ψ ⁻¹' W
  have hW' : IsOpen W' := hW.preimage hΨs.continuous
  have h0 : (0 : ℂ × ℂ) ∈ W' := by
    rw [mem_preimage, hΨ0]
    exact hpW
  have hΦ₀W := hΦ₀.mono hWU
  have hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W' :=
    (contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_fst)).contMDiff.contMDiffOn.prodMk
      ((contMDiff_snd.comp_contMDiffOn hΦ₀W).comp hΨs.contMDiff.contMDiffOn subset_rfl)
  have hq' : ContDiffOn ℝ ∞ (fun p => q (Ψ p)) W' := hq.comp hΨs.contDiffOn fun _ h => h
  have hq1' (p : ℂ × ℂ) (hp : p ∈ W') : ‖q (Ψ p)‖ = 1 ∧
      imQ (v (Φ p).2) * q (Ψ p) = q (Ψ p) * imQ (direction he u (Φ p).2) := hq1 _ hp
  have hΦ0 : Φ 0 = (t, (Φ₀ p₀).2) := by simp [Φ, hΨ0]
  have hd (x : ℂ × ℂ) : boxDeriv Φ 0 x = (x.1.re, (boxDeriv Φ₀ p₀ (B x)).2) := by
    have h1 := boxDeriv_comp (Φ := Φ₀) (Ψ := Ψ) (p := 0)
      ((hΦ₀W.contMDiffAt (hW.mem_nhds h0)).of_le (by simp)) (hΨ 0).differentiableAt
    rw [(hΨ 0).fderiv, hΨ0] at h1
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => t + p.1.re)
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 :=
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.const_add t
    exact Prod.ext (congrArg (fun L => L x) h2.fderiv) (congrArg (fun L => (L x).2) h1)
  have hd1 : boxDeriv Φ 0 (1, 0) = (1, 0) := by simp [hd, B]
  have hd2 : boxDeriv Φ 0 (0, 1) = (0, e k (Φ₀ p₀).2) := by
    simp [hd, B, hx₀]
    rfl
  have h1 : boxForm Φ τ 0 ![(1, 0), (0, 1)] = τ (t, (Φ₀ p₀).2) ![(1, 0), (0, e k (Φ₀ p₀).2)] := by
    rw [boxForm, hΦ0]
    exact congrArg (τ (t, (Φ₀ p₀).2)) (funext (Fin.forall_fin_two.2 ⟨hd1, hd2⟩))
  have h2 := two_pi_mul_windingForm hW' (contDiffOn_lineCoordinate (he := he) hdir hΦ hq' hv hz)
    (contDiffOn_lineConnection (he := he) (a := fun t => (z t).1) hdir hW' hΦ hq' hz.1) h0 (1, 0)
    (0, 1)
  rw [← hτ Φ _ W' hW' hΦ hq' hq1' 0 h0, h1] at h2
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz
  have hαv : imQ (v (Φ 0).2) * alphaPath he u v z (Φ 0).1 (Φ 0).2 =
      alphaPath he u v z (Φ 0).1 (Φ 0).2 * imQ (direction he u (Φ 0).2) :=
    imQ_mul_alphaPart (hv1 _) (hn _)
  have h3 (x : ℂ × ℂ) := covariantDeriv_spinorInner (a := fun t => (z t).1) hdir hn hα hαv
    ((hΦ.contMDiffAt (hW'.mem_nhds h0)).mdifferentiableAt (by simp))
    ((hq'.contDiffAt (hW'.mem_nhds h0)).differentiableAt (by simp))
    (Filter.eventually_of_mem (hW'.mem_nhds h0) fun p hp => (hq1' p hp).1) (hq1' 0 h0).2 x
  have h4 (i : Option (Fin 3)) : boxComponent he Φ 0 i (1, 0) = if i = none then 1 else 0 := by
    cases i with
    | none => exact congrArg Prod.fst hd1
    | some i =>
      refine (congrArg (fun w => (he.toBasisAt (mem_univ (Φ 0).2)).equivFun w.2 i) hd1).trans ?_
      exact congrFun (map_zero (he.toBasisAt (mem_univ (Φ 0).2)).equivFun) i
  have h5 (i : Option (Fin 3)) : boxComponent he Φ 0 i (0, 1) = if i = some k then 1 else 0 := by
    cases i with
    | none => exact congrArg Prod.fst hd2
    | some i =>
      have h6 (y : Y) (hy : y = (Φ₀ p₀).2) : (he.toBasisAt (mem_univ y)).equivFun
          (show EuclideanSpace ℝ (Fin 3) from e k (Φ₀ p₀).2) i = if i = k then 1 else 0 := by
        subst hy
        have h7 := Module.Basis.equivFun_self (he.toBasisAt (mem_univ (Φ₀ p₀).2)) k i
        rw [he.toBasisAt_coe] at h7
        simpa [eq_comm] using h7
      refine (congrArg (fun w => (he.toBasisAt (mem_univ (Φ 0).2)).equivFun w.2 i) hd2).trans ?_
      simpa using h6 (Φ 0).2 (by rw [hΦ0])
  have h6 := connectionCurvature_lineConnection (a := fun t => (z t).1) hdir hn hz.1 hW' hΦ hq'
    (fun p hp => (hq1' p hp).1) h0 (1, 0) (0, 1)
  have h7 := connectionCurvature_time (he := he) hdir hW hΦ₀W hq hΨ h0 (s := fun p => t + p.1.re)
    (x := (1, 0)) (by simp [B]) (0, 1)
  have h8 := h3 (1, 0)
  have h9 := h3 (0, 1)
  simp only [h4, h5, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    hΦ0] at h8 h9
  simp only [h4, h5, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hΦ0] at h6
  have h10 : pathCurvature he u 0 none (some k) t (Φ₀ p₀).2 = 0 := deriv_const t (0 : ℝ)
  have h11 : connectionCurvature (lineConnection he u (fun t => (z t).1) Φ fun p => q (Ψ p)) 0
      (1, 0) (0, 1) = deriv (fun s => (z s).1 (Φ₀ p₀).2 k) t / 2 := by
    rw [h6, h10, sub_zero]
    exact (congrArg (· + _) h7).trans (zero_add _)
  rw [covariantPath_none, deriv_alphaPath hz] at h8
  have h12 : (conj (covariantDeriv (lineConnection he u (fun t => (z t).1) Φ fun p => q (Ψ p))
      (lineCoordinate he u v z Φ fun p => q (Ψ p)) 0 (1, 0)) *
        covariantDeriv (lineConnection he u (fun t => (z t).1) Φ fun p => q (Ψ p))
          (lineCoordinate he u v z Φ fun p => q (Ψ p)) 0 (0, 1)).im = _ :=
    (congrArg₂ (fun a b : ℂ => (conj a * b).im) h8 h9).trans
      (im_conj_mul_spinorInner (v := v (Φ₀ p₀).2) (hn _) (hq1' 0 h0).1
        (by rw [hΨ0]; exact (hq1 p₀ hpW).2) (imQ_mul_alphaPart (hv1 _) (hn _)) _)
  rw [h11, h12] at h2
  have h13 := (abs_real_inner_le_norm (covariantPath he u (fun t => (z t).1) (some k)
    (alphaPath he u v z) t (Φ₀ p₀).2 * imQ (direction he u (Φ₀ p₀).2)) (alphaPart (v (Φ₀ p₀).2)
      (direction he u (Φ₀ p₀).2) (deriv (fun s => (z s).2 (Φ₀ p₀).2) t))).trans
        (mul_le_mul ((norm_mul _ _).trans_le ?_) (norm_alphaPart_le (hv1 _) (hn _) _)
          (norm_nonneg _) (gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
            (f := alphaPath he u v z) t (Φ₀ p₀).2))
  · have h14 := Real.deriv_smoothTransition_nonneg
      (8 * ‖lineCoordinate he u v z Φ (fun p => q (Ψ p)) 0‖ ^ 2 - 5)
    have h15 := Real.deriv_smoothTransition_le_two
      (8 * ‖lineCoordinate he u v z Φ (fun p => q (Ψ p)) 0‖ ^ 2 - 5)
    have h16 := Real.smoothTransition.nonneg
      (8 * ‖lineCoordinate he u v z Φ (fun p => q (Ψ p)) 0‖ ^ 2 - 5)
    have h17 := Real.smoothTransition.le_one
      (8 * ‖lineCoordinate he u v z Φ (fun p => q (Ψ p)) 0‖ ^ 2 - 5)
    exact abs_le_of_two_pi_mul_eq h2 h14 h15 h16 h17 (h13.trans_eq (mul_comm _ _))
  · rw [norm_imQ (hn _), mul_one]
    exact norm_covariantPath_le (some k) t _

end SeibergWitten.LargeField
