import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.ImplicitZero
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleMove
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Twisting a handle onto a level

Where a function on the manifold has a simple zero along the circle of a handle, a twist of the
handle about its axis, which keeps the piece, carries the half plane at angle zero near the circle
onto the zeros of the function.

## Main definitions

* `Canon.Sutured.twistPoint`

## Main results

* `Canon.Sutured.IsHandleChart.exists_twist`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The point turned about the axis by an angle depending on its radius and level. -/
def twistPoint (Θ : ℝ × ℝ → ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (Complex.exp (Θ (‖p.1‖, p.2) * Complex.I) * p.1, p.2)

theorem norm_twistPoint (Θ : ℝ × ℝ → ℝ) (p : ℂ × ℝ) : ‖(twistPoint Θ p).1‖ = ‖p.1‖ := by
  simp [twistPoint]

/-- A twist supported where the radius is positive is smooth. -/
theorem contDiff_twistPoint {Θ : ℝ × ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hs : ∀ q ∈ tsupport Θ, 0 < q.1) : ContDiff ℝ ∞ (twistPoint Θ) := by
  refine ContDiff.prodMk ((Complex.contDiff_exp.comp (ContDiff.mul ?_ contDiff_const)).mul
    contDiff_fst) contDiff_snd
  refine Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun p => ?_)
  by_cases hp : p.1 = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun q : ℂ × ℝ => (‖q.1‖, q.2)) p := by fun_prop
    have h0 : ((‖p.1‖, p.2) : ℝ × ℝ) ∉ tsupport Θ := fun h => (hs _ h).ne' (by simp [hp])
    filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.1 h0)] with q hq
    simpa using hq
  · exact hΘ.contDiffAt.comp p ((contDiffAt_fst.norm ℝ hp).prodMk contDiffAt_snd)

theorem twistPoint_neg (Θ : ℝ × ℝ → ℝ) (p : ℂ × ℝ) :
    twistPoint (fun q => -Θ q) (twistPoint Θ p) = p := by
  refine Prod.ext ?_ rfl
  show Complex.exp ((-Θ (‖(twistPoint Θ p).1‖, p.2) : ℝ) * Complex.I) *
    (Complex.exp (Θ (‖p.1‖, p.2) * Complex.I) * p.1) = p.1
  rw [norm_twistPoint, ← mul_assoc, ← Complex.exp_add]
  simp

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {x : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}

/-- The twist onto the zeros of a function with a simple zero on the circle. -/
theorem IsHandleChart.exists_twist (h : IsHandleChart ι γ P Q x e τ) (hQ : IsFilling ι γ P Q)
    {f : ℂ × ℝ → ℝ} {V : Set (ℂ × ℝ)} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) {θ : ℝ}
    (hθV : (Complex.exp (θ * Complex.I), (0 : ℝ)) ∈ V)
    (h0 : f (Complex.exp (θ * Complex.I), 0) = 0)
    (hd : fderiv ℝ f (Complex.exp (θ * Complex.I), 0)
      (Complex.I * Complex.exp (θ * Complex.I), 0) ≠ 0) :
    ∃ (Θ : ℝ × ℝ → ℝ) (R : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M), ContDiff ℝ ∞ Θ ∧
      (∀ q ∈ tsupport Θ, 0 < q.1) ∧ Θ (1, 0) = θ ∧
      (∀ p ∈ handleBox, R (e p) = e (twistPoint Θ p)) ∧
      (∀ y ∉ e '' handleBox, R y = y) ∧ KeepsPiece ι P R.symm ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (1, 0), f (twistPoint Θ ((q.1 : ℂ), q.2)) = 0) ∧
      ∀ᶠ p : ℂ × ℝ in 𝓝 (Complex.exp (θ * Complex.I), 0),
        f p = 0 → twistPoint Θ ((‖p.1‖ : ℂ), p.2) = p := by
  set w₀ := Complex.exp (θ * Complex.I)
  -- the function in the radius, the level and the angle
  set pt : (ℝ × ℝ) × ℝ → ℂ × ℝ :=
    fun v => (Complex.exp (v.2 * Complex.I) * (v.1.1 : ℂ), v.1.2)
  have hpt : ContDiff ℝ ∞ pt :=
    (((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      contDiff_const)).mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)))).prodMk
      (contDiff_snd.comp contDiff_fst)
  have hpt0 : pt ((1, 0), θ) = (w₀, 0) := by simp [pt, w₀]
  have hdpt : fderiv ℝ (f ∘ pt) ((1, 0), θ) (0, 1) ≠ 0 := by
    have hline : HasDerivAt (fun s : ℝ => pt ((1, 0), s)) (Complex.I * w₀, (0 : ℝ)) θ := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const θ (0 : ℝ))
      refine ((((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).cexp.mul_const (1 : ℂ)
        |>.congr_of_eventuallyEq ?_).congr_deriv ?_
      · exact Eventually.of_forall fun s => by simp
      · simp [w₀, mul_comm]
    have hcomp : DifferentiableAt ℝ (f ∘ pt) ((1, 0), θ) :=
      ((hpt0 ▸ hf.contDiffAt (hV.mem_nhds hθV) : ContDiffAt ℝ ∞ f (pt ((1, 0), θ))).comp _
        hpt.contDiffAt).differentiableAt (by simp)
    have h1 := hcomp.hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ ((1 : ℝ), (0 : ℝ))).prodMk (hasDerivAt_id θ))
    have h2 := ((hpt0 ▸ hf.contDiffAt (hV.mem_nhds hθV) :
      ContDiffAt ℝ ∞ f (pt ((1, 0), θ))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        θ hline
    have h3 := h1.unique h2
    rw [hpt0] at h3
    exact fun h' => hd (h3 ▸ h' :)
  obtain ⟨ψ, hψ0, hψ, huniq⟩ := exists_graph_zeros (f := f ∘ pt) (u := ((1, 0), θ))
    (hV.preimage hpt.continuous) (show pt ((1, 0), θ) ∈ V from hpt0 ▸ hθV)
    (hf.comp hpt.contDiffOn fun v hv => hv) (by simp [hpt0, h0]) hdpt
  obtain ⟨W, hW, hWo, hW10⟩ := _root_.eventually_nhds_iff.1 hψ
  set O : Set (ℝ × ℝ) := W ∩ Ioo (1 / 2) (3 / 2) ×ˢ Ioo (-1) 1
  have hO : IsOpen O := hWo.inter (isOpen_Ioo.prod isOpen_Ioo)
  obtain ⟨χ, hχ, hχ1, hχc, hχO⟩ := exists_contDiff_bump (isCompact_singleton (x := (1, 0))) hO
    (singleton_subset_iff.2 ⟨hW10, by norm_num, by norm_num⟩)
  rw [nhdsSet_singleton] at hχ1
  set Θ : ℝ × ℝ → ℝ := fun q => χ q * ψ q
  have hΘs : tsupport Θ ⊆ tsupport χ := tsupport_mul_subset_left
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ O
    · exact hχ.contDiffAt.mul (hW q hq.1).1
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h' => hq (hχO (hΘs h')))
  have hpos : ∀ q ∈ tsupport Θ, 0 < q.1 := fun q hq => by
    have := (hχO (hΘs hq)).2.1.1
    linarith
  have hneg : tsupport (fun q => -Θ q) ⊆ tsupport Θ :=
    closure_mono fun q hq h => hq (by simp [h])
  have hinv : ∀ p, twistPoint Θ (twistPoint (fun q => -Θ q) p) = p := fun p => by
    have := twistPoint_neg (fun q => -Θ q) p
    simpa using this
  let g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toFun := twistPoint Θ
      invFun := twistPoint fun q => -Θ q
      left_inv := twistPoint_neg Θ
      right_inv := hinv
      contMDiff_toFun := (contDiff_twistPoint hΘ hpos).contMDiff
      contMDiff_invFun := (contDiff_twistPoint hΘ.neg fun q hq => hpos q (hneg hq)).contMDiff }
  set C : Set (ℂ × ℝ) := closedBall 0 (3 / 2) ×ˢ Icc (-1) 1
  have hfix : ∀ p ∉ C, g.symm p = p := fun p hp => by
    have h0 : Θ (‖p.1‖, p.2) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hq => hp ?_
      obtain ⟨⟨-, hr⟩, ht, ht'⟩ := (hχO (hΘs hq)).2
      exact ⟨mem_closedBall_zero_iff.2 hr.le, ht.le, ht'.le⟩
    show twistPoint (fun q => -Θ q) p = p
    simp [twistPoint, h0]
  obtain ⟨G, hGe, hGfix, hGk⟩ := h.exists_keepsPiece hQ g.symm
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    (prod_mono (closedBall_subset_ball (by norm_num))
      (Icc_subset_Ioo (by norm_num) one_lt_two)) hfix
    (fun p _ => by simp [show g.symm p = twistPoint (fun q => -Θ q) p from rfl, norm_twistPoint])
    (fun p _ => ⟨Iff.rfl, Iff.rfl⟩)
  have hΘ10 : Θ (1, 0) = θ := by
    show χ (1, 0) * ψ (1, 0) = θ
    rw [hχ1.self_of_nhds, one_mul]
    exact hψ0
  refine ⟨Θ, G.symm, hΘ, hpos, hΘ10, fun p hp => ?_, fun y hy => ?_, hGk, ?_, ?_⟩
  · have hp' : twistPoint Θ p ∈ handleBox :=
      ⟨mem_ball_zero_iff.2 ((norm_twistPoint Θ p).trans_lt (mem_ball_zero_iff.1 hp.1)), hp.2⟩
    refine G.injective (?_ : G (G.symm (e p)) = G (e (twistPoint Θ p)))
    rw [G.apply_symm_apply, hGe _ hp']
    exact congrArg e (twistPoint_neg Θ p).symm
  · refine G.injective (?_ : G (G.symm y) = G y)
    rw [G.apply_symm_apply, hGfix y fun hy' => hy (image_mono (prod_mono
      (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by norm_num) one_lt_two)) hy')]
  · filter_upwards [hψ, hχ1, (continuous_fst.tendsto ((1 : ℝ), (0 : ℝ))).eventually
      (lt_mem_nhds one_pos)] with q hq h1 hq0
    rw [show twistPoint Θ ((q.1 : ℂ), q.2) = pt (q, ψ q) by
      simp [twistPoint, pt, Θ, abs_of_pos hq0, h1]]
    exact hq.2
  · -- the angle about `θ`
    set ang : ℂ × ℝ → (ℝ × ℝ) × ℝ := fun p =>
      ((‖p.1‖, p.2), θ + Complex.arg (p.1 / w₀))
    have hang : ContinuousAt ang (w₀, 0) := by
      have harg : ContinuousAt (fun p : ℂ × ℝ => Complex.arg (p.1 / w₀)) (w₀, 0) :=
        (Complex.continuousAt_arg (by simp [w₀])).comp
          (f := fun p : ℂ × ℝ => p.1 / w₀) (by fun_prop)
      exact (continuousAt_fst.norm.prodMk continuousAt_snd).prodMk (continuousAt_const.add harg)
    have hang0 : ang (w₀, 0) = ((1, 0), θ) := by simp [ang, w₀]
    have hev := (hang.tendsto.mono_right (le_of_eq (by rw [hang0]))).eventually huniq
    have hev' : ∀ᶠ p : ℂ × ℝ in 𝓝 (w₀, 0), χ (‖p.1‖, p.2) = 1 := by
      have hc : ContinuousAt (fun p : ℂ × ℝ => (‖p.1‖, p.2)) (w₀, 0) := by fun_prop
      exact (hc.tendsto.mono_right (le_of_eq (by simp [w₀]))).eventually hχ1
    filter_upwards [hev, hev'] with p hp hp1 hfp
    have hpe : pt (ang p) = p := by
      refine Prod.ext ?_ rfl
      show Complex.exp (((θ + Complex.arg (p.1 / w₀) : ℝ) : ℂ) * Complex.I) * (‖p.1‖ : ℂ) = p.1
      have hpol := Complex.norm_mul_exp_arg_mul_I (p.1 / w₀)
      rw [norm_div, show ‖w₀‖ = 1 by simp [w₀], div_one, eq_div_iff (by simp [w₀])] at hpol
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [show Complex.exp (θ * Complex.I) = w₀ from rfl]
      linear_combination hpol
    have hψp : ψ (‖p.1‖, p.2) = (ang p).2 := hp (by rw [comp_apply, hpe]; exact hfp)
    conv_rhs => rw [← hpe]
    simp [twistPoint, pt, Θ, hp1, hψp, ang]

end Canon.Sutured

end
