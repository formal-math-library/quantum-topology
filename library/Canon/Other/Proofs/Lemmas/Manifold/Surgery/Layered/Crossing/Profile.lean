import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Arc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs given by the parameter of the band, and turned coordinates

An arc through a crossing is drawn with the parameter of the band, and often in coordinates which
turn once round the core in each period, so that the parallel of the core stays still.

## Main definitions

* `LayerCrossing.IsProfile K G`: a framed arc in the parameter of the band;
* `LayerCrossing.turn`, `turnField`: the turned coordinates and their differential.
-/

noncomputable section

open Set Function Filter Complex
open scoped ContDiff Topology

namespace Canon.LayerCrossing

/-- A framed arc in the parameter of the band. -/
structure IsProfile (K G : ℝ → ℝ × ℂ) : Prop where
  contDiff_curve : ContDiff ℝ ∞ K
  contDiff_field : ContDiff ℝ ∞ G
  straight : ∀ u, u ∉ Ioo (-100 : ℝ) 131 →
    (∃ n : ℤ, K u = ((n : ℝ), (bandSide u : ℂ) - I)) ∧ G u = (-1, 0)
  norm_le : ∀ u ∈ Ioo (-100 : ℝ) 131, ‖(K u).2‖ ≤ 8
  ne_zero : ∀ u, (K u).2 ≠ 0
  injective : ∀ u v (n : ℤ), (K v).1 = (K u).1 + n → (K v).2 = (K u).2 → u = v
  deriv_ne_zero : ∀ u, deriv K u ≠ 0
  ne_smul : ∀ u (r : ℝ), G u ≠ r • deriv K u

variable {K G : ℝ → ℝ × ℂ}

/-- A framed arc in the parameter of the band is one in the position across the core. -/
theorem IsProfile.isArc (h : IsProfile K G) : IsArc (K ∘ bandParam) (G ∘ bandParam) := by
  have hout : ∀ p, 6 ≤ |p| → bandParam p ∉ Ioo (-100 : ℝ) 131 ∧ bandSide (bandParam p) = p :=
    fun p hp => by
      rcases le_abs.1 hp with hp | hp
      · refine ⟨fun hm => ?_, bandSide_bandParam (.inr (by linarith))⟩
        rw [bandParam_of_ge (by linarith)] at hm
        linarith [hm.2]
      · refine ⟨fun hm => ?_, bandSide_bandParam (.inl (by linarith))⟩
        rw [bandParam_of_le (by linarith)] at hm
        linarith [hm.1]
  have hd : ∀ p, deriv (K ∘ bandParam) p = deriv bandParam p • deriv K (bandParam p) := fun p =>
    ((h.contDiff_curve.differentiable (by simp) _).hasDerivAt.scomp p
      (contDiff_bandParam.differentiable (by simp) p).hasDerivAt).deriv
  refine
    { contDiff_curve := h.contDiff_curve.comp contDiff_bandParam
      contDiff_field := h.contDiff_field.comp contDiff_bandParam
      straight := fun p hp => ?_
      norm_le := fun p hp => ?_
      ne_zero := fun p => h.ne_zero _
      injective := fun p q n h1 h2 => strictMono_bandParam.injective (h.injective _ _ n h1 h2)
      deriv_ne_zero := fun p h0 => ?_
      ne_smul := fun p r hr => ?_ }
  · obtain ⟨hm, hs⟩ := hout p hp
    simpa [hs] using h.straight _ hm
  · by_cases hm : bandParam p ∈ Ioo (-100 : ℝ) 131
    · exact h.norm_le _ hm
    · obtain ⟨⟨n, hn⟩, -⟩ := h.straight _ hm
      have hp' : p ≤ 1 / 2 ∨ 3 / 2 ≤ p := by
        by_contra hc
        rw [not_or, not_le, not_le] at hc
        refine hm ⟨?_, ?_⟩
        · have := strictMono_bandParam hc.1
          rw [bandParam_of_le le_rfl] at this
          linarith
        · have := strictMono_bandParam hc.2
          rw [bandParam_of_ge le_rfl] at this
          linarith
      simp only [comp_apply, hn, bandSide_bandParam hp']
      calc ‖(p : ℂ) - I‖ ≤ ‖(p : ℂ)‖ + ‖I‖ := norm_sub_le _ _
        _ ≤ 8 := by simp only [norm_real, Real.norm_eq_abs, norm_I]; linarith
  · rw [hd] at h0
    exact h.deriv_ne_zero _ ((smul_eq_zero.1 h0).resolve_left (deriv_bandParam_pos p).ne')
  · rw [hd, smul_smul] at hr
    exact h.ne_smul _ _ hr

theorem phase_add_int (x : ℝ) (n : ℤ) : phase (x + n) = phase x + n := by
  simp only [phase, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

theorem deriv_phase_intCast (n : ℤ) : deriv phase n = 0 := by
  refine (EventuallyEq.deriv_eq (f := fun _ : ℝ => (n : ℝ)) ?_).trans (deriv_const _ _)
  filter_upwards [Ioo_mem_nhds (show (n : ℝ) - 1 / 4 < n by linarith)
    (show (n : ℝ) < n + 1 / 4 by linarith)] with x hx
  rw [show x = x - n + (n : ℤ) by ring, phase_add_int,
    phase_of_near_zero (by linarith [hx.1]) (by linarith [hx.2]), zero_add]

/-- The factor by which the coordinates turn at time `t`. -/
def turnFactor (t : ℝ) : ℂ := exp ((2 * Real.pi * phase t : ℝ) * I)

theorem norm_turnFactor (t : ℝ) : ‖turnFactor t‖ = 1 := norm_exp_ofReal_mul_I _

theorem turnFactor_ne_zero (t : ℝ) : turnFactor t ≠ 0 := exp_ne_zero _

theorem turnFactor_add_int (t : ℝ) (n : ℤ) : turnFactor (t + n) = turnFactor t := by
  rw [turnFactor, phase_add_int, show ((2 * Real.pi * (phase t + n) : ℝ) : ℂ) * I =
    (2 * Real.pi * phase t : ℝ) * I + (n : ℂ) * (2 * Real.pi * I) by push_cast; ring, exp_add,
    exp_int_mul_two_pi_mul_I, mul_one, turnFactor]

theorem turnFactor_intCast (n : ℤ) : turnFactor n = 1 := by
  rw [show (n : ℝ) = 0 + (n : ℤ) by simp, turnFactor_add_int, turnFactor,
    phase_of_near_zero (by norm_num) (by norm_num)]
  simp

theorem contDiff_turnFactor : ContDiff ℝ ∞ turnFactor :=
  ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_phase)).mul contDiff_const).cexp

/-- The coordinates which turn once round the core in each period. -/
def turn (x : ℝ × ℂ) : ℝ × ℂ := (x.1, turnFactor x.1 * x.2)

/-- The differential of the turned coordinates. -/
def turnField (x v : ℝ × ℂ) : ℝ × ℂ :=
  (v.1, turnFactor x.1 * (v.2 + ((2 * Real.pi * deriv phase x.1 * v.1 : ℝ) : ℂ) * I * x.2))

theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  contDiff_fst.prodMk ((contDiff_turnFactor.comp contDiff_fst).mul contDiff_snd)

theorem contDiff_turnField : ContDiff ℝ ∞ (uncurry turnField) := by
  have hd : ContDiff ℝ ∞ (deriv phase) := (contDiff_infty_iff_deriv.1 contDiff_phase).2
  exact (contDiff_fst.comp contDiff_snd).prodMk
    (((contDiff_turnFactor.comp (contDiff_fst.comp contDiff_fst))).mul
      ((contDiff_snd.comp contDiff_snd).add (((ofRealCLM.contDiff.comp
        ((contDiff_const.mul (hd.comp (contDiff_fst.comp contDiff_fst))).mul
          (contDiff_fst.comp contDiff_snd))).mul contDiff_const).mul
        (contDiff_snd.comp contDiff_fst))))

theorem hasDerivAt_turn {K : ℝ → ℝ × ℂ} {K' : ℝ × ℂ} {u : ℝ} (h : HasDerivAt K K' u) :
    HasDerivAt (fun v => turn (K v)) (turnField (K u) K') u := by
  have h1 : HasDerivAt (fun v => (K v).1) K'.1 u :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u h
  have h2 : HasDerivAt (fun v => (K v).2) K'.2 u :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u h
  have hp : HasDerivAt (fun v => 2 * Real.pi * phase (K v).1)
      (2 * Real.pi * (deriv phase (K u).1 * K'.1)) u :=
    (((contDiff_phase.differentiable (by simp) _).hasDerivAt).comp u h1).const_mul _
  have he := ((hp.ofReal_comp).mul_const I).cexp
  refine (HasDerivAt.prodMk h1 (he.mul h2)).congr_deriv (Prod.ext rfl ?_)
  simp only [turnField, turnFactor]
  push_cast
  ring

theorem turnField_smul (x v : ℝ × ℂ) (r : ℝ) : turnField x (r • v) = r • turnField x v := by
  refine Prod.ext rfl ?_
  simp only [turnField, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem turnField_injective (x : ℝ × ℂ) : Injective (turnField x) := fun v w h => by
  have h1 : v.1 = w.1 := (congrArg Prod.fst h :)
  have h2 := mul_left_cancel₀ (turnFactor_ne_zero _) (congrArg Prod.snd h)
  rw [h1] at h2
  exact Prod.ext h1 (add_right_cancel h2)

theorem turn_intCast (n : ℤ) (w : ℂ) : turn ((n : ℝ), w) = ((n : ℝ), w) := by
  simp [turn, turnFactor_intCast]

theorem turnField_intCast (n : ℤ) (w : ℂ) (v : ℝ × ℂ) : turnField ((n : ℝ), w) v = v := by
  simp [turnField, turnFactor_intCast, deriv_phase_intCast]

/-- The turned coordinates carry framed arcs to framed arcs. -/
theorem IsProfile.turned (h : IsProfile K G) :
    IsProfile (fun u => turn (K u)) fun u => turnField (K u) (G u) := by
  have hd : ∀ u, deriv (fun v => turn (K v)) u = turnField (K u) (deriv K u) := fun u =>
    (hasDerivAt_turn (h.contDiff_curve.differentiable (by simp) u).hasDerivAt).deriv
  refine
    { contDiff_curve := contDiff_turn.comp h.contDiff_curve
      contDiff_field := contDiff_turnField.comp (h.contDiff_curve.prodMk h.contDiff_field)
      straight := fun u hu => ?_
      norm_le := fun u hu => by simpa [turn, norm_turnFactor] using h.norm_le u hu
      ne_zero := fun u => mul_ne_zero (turnFactor_ne_zero _) (h.ne_zero u)
      injective := fun u v n h1 h2 => ?_
      deriv_ne_zero := fun u h0 => ?_
      ne_smul := fun u r hr => ?_ }
  · obtain ⟨⟨n, hn⟩, hG⟩ := h.straight u hu
    exact ⟨⟨n, by rw [hn, turn_intCast]⟩, by rw [hn, turnField_intCast, hG]⟩
  · simp only [turn] at h1 h2
    rw [h1, turnFactor_add_int] at h2
    exact h.injective u v n h1 (mul_left_cancel₀ (turnFactor_ne_zero _) h2)
  · rw [hd] at h0
    exact h.deriv_ne_zero u (turnField_injective (K u) (h0.trans (by
      rw [show (0 : ℝ × ℂ) = (0 : ℝ) • (0 : ℝ × ℂ) by simp, turnField_smul]; simp)))
  · rw [hd, ← turnField_smul] at hr
    exact h.ne_smul u r (turnField_injective _ hr)

end Canon.LayerCrossing
