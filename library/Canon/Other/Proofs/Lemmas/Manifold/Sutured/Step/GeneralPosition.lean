import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Lemmas.Manifold.MorseShift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# General position away from the edge

A map to the circle that is transversal to the edge, to the sutures and misses the filled ones
becomes a sheet map by a turn that vanishes near the edge: the turn is a small constant away from
the edge, one for which the value one is regular there.

## Main results

* `Canon.Sutured.Piece.exists_isSheet_turn`
-/

noncomputable section

open Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- Where a constant turn of a map to the circle takes the value one, it is regular if the map is
regular there. -/
private theorem mfderiv_turn_ne_zero {ψ : N → ℂ} {θ : ℝ} {x : N}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (h1 : ψ x = 1)
    (hev : ∀ᶠ y in 𝓝 x, ‖ψ y‖ = 1 ∧ φ y = ψ y * (Circle.exp θ : ℂ))
    (hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x ≠ 0 := by
  set H : ℝ → ℝ := fun v => v * Real.cos θ + √(1 - v ^ 2) * Real.sin θ
  have hH : DifferentiableAt ℝ H ((ψ x).im) := by
    rw [h1, Complex.one_im]
    exact (differentiableAt_id.mul_const (Real.cos θ)).add
      ((((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.pow 2)).sqrt
        (by simp)).mul_const (Real.sin θ))
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x :=
    (Complex.imCLM.contDiff.contMDiff.comp hψ).mdifferentiableAt (by simp)
  have heq : (fun y => (φ y).im) =ᶠ[𝓝 x] H ∘ fun y => (ψ y).im := by
    filter_upwards [hev, (Complex.continuous_re.comp hψ.continuous).continuousAt.eventually
      (lt_mem_nhds (show (0 : ℝ) < (ψ x).re by simp [h1]))] with y hy (hre : 0 < (ψ y).re)
    have hn := hy.1
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at hn
    show (φ y).im = (ψ y).im * Real.cos θ + √(1 - (ψ y).im ^ 2) * Real.sin θ
    rw [show 1 - (ψ y).im ^ 2 = (ψ y).re ^ 2 by linarith, Real.sqrt_sq hre.le, hy.2,
      Complex.mul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  intro h0
  refine hne ?_
  rw [heq.mfderiv_eq, mfderiv_comp x hH.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hg, h0]
  exact ContinuousLinearMap.comp_zero _

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A map to the circle transversal to the edge, and to the sutures, that misses the filled
sutures is made a sheet map by a turn vanishing near the edge. -/
theorem exists_isSheet_turn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hn : ∀ x, 0 ≤ P.height x → ‖φ x‖ = 1)
    (htr : ∀ x, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) x))
    (hts : ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y).im)) x))
    (hfill : ∀ x ∈ P.filled, φ x ≠ 1) :
    ∃ d : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d ∧ (∀ x ∈ P.edge, d =ᶠ[𝓝 x] 0) ∧
      P.IsSheet fun x => φ x * (Circle.exp (2 * π * d x) : ℂ) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hh := P.isCompactSide.contMDiff
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ
  have hone : ∀ x, 0 ≤ P.height x → (φ x).im = 0 → 0 ≤ (φ x).re → φ x = 1 := fun x hx hi hr => by
    have h := hn x hx
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, hi] at h
    exact Complex.ext (by rw [Complex.one_re]; nlinarith) hi
  -- below some height the value one is regular
  set K := {x | x ∈ P.side ∧ φ x = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x = 0}
  have hK : IsCompact K := P.isCompact_side.of_isClosed_subset
    (P.isCompact_side.isClosed.inter ((isClosed_eq hφ.continuous continuous_const).inter
      ⟨isOpen_iff_mem_nhds.2 fun x hx => eventually_mfderiv_ne_zero hg hx⟩)) fun x hx => hx.1
  obtain ⟨η, hη, hlow⟩ : ∃ η > (0 : ℝ), ∀ x ∈ P.side, P.height x ≤ η → φ x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0 := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ h1 h0 => he.le ⟨hx, h1, h0⟩⟩
    obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne P.continuous_height.continuousOn
    have hz0 : 0 < P.height z := hz.1.lt_of_ne fun e =>
      mfderiv_ne_zero_of_surjective_pair ((hh z).mdifferentiableAt (by simp))
        ((hg z).mdifferentiableAt (by simp)) (htr z e.symm hz.2.1) hz.2.2
    refine ⟨P.height z / 2, half_pos hz0, fun x hx hle h1 h0 => ?_⟩
    linarith [show P.height z ≤ P.height x from hmin ⟨hx, h1, h0⟩]
  -- the turn
  set β : N → ℝ := fun x => Real.smoothTransition (2 * P.height x / η - 1)
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ β :=
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const η).sub contDiff_const)).contMDiff.comp hh
  set ψ : ℝ → N → ℂ := fun c x => φ x * (Circle.exp (2 * π * (c * β x)) : ℂ)
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (uncurry ψ) := by
    have he : ContDiff ℝ ∞ fun p : ℂ × ℝ × ℝ =>
        p.1 * ((Circle.exp (2 * π * (p.2.1 * p.2.2)) : Circle) : ℂ) := by
      simp only [Circle.coe_exp]
      exact contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        ((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd)))).mul
          contDiff_const).cexp
    exact he.contMDiff.comp ((hφ.comp contMDiff_snd).prodMk_space
      (contMDiff_fst.prodMk_space (hβ.comp contMDiff_snd)))
  have hψ0 : ψ 0 = φ := funext fun x => by simp [ψ]
  -- small turns keep one regular below that height
  set C := {x | x ∈ P.side ∧ P.height x ≤ η ∧ 0 ≤ (φ x).re}
  have hC : IsCompact C := P.isCompact_side.of_isClosed_subset (P.isCompact_side.isClosed.inter
    ((isClosed_le P.continuous_height continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hφ.continuous)))) fun x hx => hx.1
  have hstable := eventually_ne_criticalValue (I := 𝓡 3) (r := 0)
    (F := fun c x => (ψ c x).im) (Complex.imCLM.contDiff.contMDiff.comp hψ) hC
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun y hy hcrit h0 => by
      simp only [hψ0] at hcrit h0
      exact hlow y hy.1 hy.2.1 (hone y hy.1 h0 hy.2.2) hcrit.2
  -- a regular value near zero
  set U := {x | 0 < P.height x}
  have hnull := volume_image_critical_manifold_eq_zero (N := N)
    (isOpen_lt continuous_const P.continuous_height : IsOpen U) (h := fun y => (φ y).im)
    hg.contMDiffOn
  have ht : Tendsto (fun a => -Real.arcsin a / (2 * π)) (𝓝 (0 : ℝ)) (𝓝 0) :=
    (Real.continuous_arcsin.neg.div_const _).tendsto' 0 0 (by simp)
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < 1 / 8 :=
    (continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.1
    ((ht.eventually (hstable.and hsmall)).and
      ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (gt_mem_nhds zero_lt_one)))
  obtain ⟨a, ha, hreg⟩ : ∃ a ∈ Metric.ball (0 : ℝ) r,
      a ∉ (fun y => (φ y).im) '' {x ∈ U | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x = 0} := by
    refine not_subset.1 fun hsub => ?_
    have := measure_mono_null hsub hnull
    exact (Metric.measure_ball_pos volume 0 hr).ne' this
  obtain ⟨⟨hstab, hc⟩, ha1⟩ := hgood ha
  set c := -Real.arcsin a / (2 * π) with hcdef
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (ψ c) := hψ.comp (contMDiff_const.prodMk contMDiff_id)
  have hnear : ∀ x ∈ P.edge, (fun y => c * β y) =ᶠ[𝓝 x] 0 := fun x hx => by
    filter_upwards [P.continuous_height.continuousAt.eventually
      (gt_mem_nhds (show P.height x < η / 2 from hx.trans_lt (half_pos hη)))] with y hy
    have : β y = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hη]
      linarith)
    simp [this]
  have hsame : ∀ x ∈ P.edge, ψ c =ᶠ[𝓝 x] φ := fun x hx => (hnear x hx).mono fun y hy => by
    show φ y * (Circle.exp (2 * π * (c * β y)) : ℂ) = φ y
    rw [show c * β y = 0 from hy, mul_zero, Circle.exp_zero, Circle.coe_one, mul_one]
  refine ⟨fun x => c * β x, contMDiff_const.mul hβ, hnear,
    ⟨hψs, fun x hx => by rw [norm_mul, hn x hx, Circle.norm_coe, mul_one],
      fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_, fun x hx => ?_⟩⟩
  · have hexp : φ x = ((Circle.exp (-(2 * π * (c * β x))) : Circle) : ℂ) := by
      rw [← one_mul ((Circle.exp (-_) : Circle) : ℂ), ← h1]
      show φ x = φ x * _ * _
      rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
        Circle.coe_one, mul_one]
    rcases le_or_gt (P.height x) η with hle | hgt
    · have hβx : |β x| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hre : 0 ≤ (φ x).re := by
        rw [hexp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;>
          nlinarith [abs_le.1 (show |c * β x| ≤ 1 / 8 by
            rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg (β x)]), Real.pi_pos]
      intro h0
      refine hstab x ⟨hx, hle, hre⟩
        ⟨(Complex.imCLM.contDiff.contMDiff.comp hψs).mdifferentiableAt (by simp), h0⟩ ?_
      show (φ x * (Circle.exp (2 * π * (c * β x)) : ℂ)).im = 0
      rw [h1, Complex.one_im]
    · have hβ1 : ∀ᶠ y in 𝓝 x, β y = 1 ∧ 0 < P.height y :=
        (P.continuous_height.continuousAt.eventually (lt_mem_nhds hgt)).mono fun y hy =>
          ⟨Real.smoothTransition.one_of_one_le (by
            rw [le_sub_iff_add_le, le_div_iff₀ hη]
            linarith), hη.trans hy⟩
      have him : (φ x).im = a := by
        rw [hexp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hβ1.self_of_nhds.1, mul_one,
          hcdef, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), neg_neg,
          Real.sin_arcsin (abs_le.1 ha1.le).1 (abs_le.1 ha1.le).2]
      refine mfderiv_turn_ne_zero (θ := -(2 * π * c)) hψs h1 (hβ1.mono fun y hy => ?_)
        fun h0 => hreg ⟨x, ⟨hη.trans hgt, h0⟩, him⟩
      refine ⟨by rw [norm_mul, hn y hy.2.le, Circle.norm_coe, mul_one], ?_⟩
      show φ y = φ y * (Circle.exp (2 * π * (c * β y)) : ℂ) *
        (Circle.exp (-(2 * π * c)) : ℂ)
      rw [hy.1, mul_one, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel,
        Circle.exp_zero, Circle.coe_one, mul_one]
  · rw [(show (fun y => (P.height y, (ψ c y).im)) =ᶠ[𝓝 x] fun y => (P.height y, (φ y).im) from
      (hsame x hx).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact htr x hx ((hsame x hx).eq_of_nhds.symm.trans h1)
  · rw [(show (fun y => (P.height y, P.sign y, (ψ c y).im)) =ᶠ[𝓝 x]
      fun y => (P.height y, P.sign y, (φ y).im) from
      (hsame x hx).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact hts x hx hs ((hsame x hx).eq_of_nhds.symm.trans h1)
  · show ψ c x ≠ 1
    rw [(hsame x (P.filled_subset hx).1).eq_of_nhds]
    exact hfill x hx

end Canon.Sutured.Piece

end
