/-
Unit quaternions that turn one vector field into another one.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VacuumFrame
import Canon.Lemmas.SeibergWitten.LargeField.VacuumSeries

/-!
# Turning a field

If two fields agree near their zeros and are nowhere opposite, then unit quaternions turn the first
one into a positive multiple of the second one. Where the fields agree nothing is turned.

## Main result

* `SeibergWitten.exists_turn`
-/

open Filter Manifold SeibergWitten.LargeField Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten

/-- The square of an imaginary quaternion. -/
private theorem imQ_mul_self (a : Fin 3 → ℝ) : imQ a * imQ a = (-‖imQ a‖ ^ 2) • (1 : ℍ[ℝ]) := by
  have h := Quaternion.self_mul_star (imQ a)
  rw [star_imQ, mul_neg, Quaternion.normSq_eq_norm_mul_self] at h
  rw [← neg_neg (imQ a * imQ a), h, neg_smul, sq, ← Quaternion.coe_mul_eq_smul, mul_one]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- **Two fields that are nowhere opposite** are turned into each other. -/
theorem exists_turn {F F' : Y → Fin 3 → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F)
    (hF' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F') {U : Set Y} (hU : IsOpen U) (hUF : EqOn F' F U)
    (h0 : ∀ y ∉ U, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • F y + t • F' y ≠ 0) :
    ∃ (r : Y → ℍ[ℝ]) (l : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ r ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l ∧
      ∀ y, ‖r y‖ = 1 ∧ 0 < l y ∧ imQ (F' y) * r y = l y • (r y * imQ (F y)) ∧
        (F' y = F y → r y = 1 ∧ l y = 1) := by
  classical
  let a (y : Y) : ℍ[ℝ] := imQ (F y)
  let b (y : Y) : ℍ[ℝ] := imQ (F' y)
  let p (y : Y) : ℍ[ℝ] := (‖b y‖ * ‖a y‖) • (1 : ℍ[ℝ]) - b y * a y
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a := imQCLM.contMDiff.comp hF
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b := imQCLM.contMDiff.comp hF'
  have haa (y : Y) : a y * a y = (-‖a y‖ ^ 2) • (1 : ℍ[ℝ]) := imQ_mul_self _
  have hbb (y : Y) : b y * b y = (-‖b y‖ ^ 2) • (1 : ℍ[ℝ]) := imQ_mul_self _
  have h1 (y : Y) (hy : F' y = F y) : p y = (2 * ‖a y‖ ^ 2) • (1 : ℍ[ℝ]) := by
    have h2 : b y = a y := congrArg imQ hy
    simp only [p, h2]
    rw [haa, ← sub_smul]
    congr 1
    ring
  have haU (y : Y) (hy : y ∉ U) : a y ≠ 0 := fun h => h0 y hy 0 ⟨le_rfl, zero_le_one⟩ (by
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact imQ_eq_zero.1 h)
  have hab (y : Y) (hy : a y ≠ 0) : b y ≠ 0 := fun h => by
    by_cases hyU : y ∈ U
    · exact hy ((congrArg imQ (hUF hyU)).symm.trans h)
    · refine h0 y hyU 1 ⟨zero_le_one, le_rfl⟩ ?_
      rw [sub_self, zero_smul, zero_add, one_smul]
      exact imQ_eq_zero.1 h
  have hp (y : Y) (hy : a y ≠ 0) : p y ≠ 0 := fun h => by
    have ha0 := norm_pos_iff.2 hy
    by_cases hyU : y ∈ U
    · rw [h1 y (hUF hyU)] at h
      exact (smul_ne_zero (by positivity) one_ne_zero) h
    · have hb0 := norm_pos_iff.2 (hab y hy)
      have h3 : ‖b y‖ • a y + ‖a y‖ • b y = 0 := by
        have h3 := congrArg (· * a y) (sub_eq_zero.1 h)
        simp only [mul_assoc, haa, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h3
        have h4 : ‖a y‖ • (‖b y‖ • a y + ‖a y‖ • b y) = 0 := by
          rw [smul_add, smul_smul, smul_smul, mul_comm, h3, ← add_smul]
          simp [sq]
        exact (smul_eq_zero.1 h4).resolve_left ha0.ne'
      refine h0 y hyU (‖a y‖ / (‖b y‖ + ‖a y‖)) ⟨by positivity, div_le_one_of_le₀
        (by linarith) (by positivity)⟩ (imQ_eq_zero.1 ?_)
      have h5 : 1 - ‖a y‖ / (‖b y‖ + ‖a y‖) = (‖b y‖ + ‖a y‖)⁻¹ * ‖b y‖ := by
        field_simp
        ring
      rw [h5, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← imQCLM_apply, map_smul, map_add,
        map_smul, map_smul]
      exact smul_eq_zero_of_right _ h3
  have hr (y : Y) (hy : F' y = F y) : (if a y = 0 then 1 else ‖p y‖⁻¹ • p y) = (1 : ℍ[ℝ]) ∧
      (if a y = 0 then 1 else ‖b y‖ / ‖a y‖) = 1 := by
    by_cases h : a y = 0
    · simp only [if_pos h, and_self]
    · have h2 : b y = a y := congrArg imQ hy
      have h3 := norm_pos_iff.2 h
      simp only [if_neg h, h2, div_self h3.ne', h1 y hy, norm_smul, norm_one, mul_one, smul_smul,
        and_true]
      rw [Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity), one_smul]
  have hra (y : Y) (hy : a y = 0) : ∀ᶠ z in 𝓝 y, F' z = F z :=
    mem_of_superset (hU.mem_nhds (by_contra fun h => haU y h hy)) fun z hz => hUF hz
  have ha0 (y : Y) (hy : a y ≠ 0) : ∀ᶠ z in 𝓝 y, a z ≠ 0 :=
    ha.continuous.continuousAt.eventually_ne hy
  have hna (y : Y) (hy : a y ≠ 0) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ‖a y‖) y :=
    (contDiffAt_norm ℝ hy).comp_contMDiffAt (ha y)
  have hnb (y : Y) (hy : a y ≠ 0) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ‖b y‖) y :=
    (contDiffAt_norm ℝ (hab y hy)).comp_contMDiffAt (hb y)
  refine ⟨fun y => if a y = 0 then 1 else ‖p y‖⁻¹ • p y, fun y => if a y = 0 then 1 else
    ‖b y‖ / ‖a y‖, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · by_cases hy : a y = 0
    · exact contMDiffAt_const.congr_of_eventuallyEq ((hra y hy).mono fun z hz => (hr z hz).1)
    · have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p y :=
        (((hnb y hy).mul (hna y hy)).smul contMDiffAt_const).sub (contMDiffAt_mul (hb y) (ha y))
      have h3 : ContDiffAt ℝ ∞ (fun v : ℍ[ℝ] => ‖v‖⁻¹ • v) (p y) :=
        ((contDiffAt_norm ℝ (hp y hy)).inv (norm_ne_zero_iff.2 (hp y hy))).smul contDiffAt_id
      exact (h3.comp_contMDiffAt h2).congr_of_eventuallyEq ((ha0 y hy).mono fun z hz => if_neg hz)
  · by_cases hy : a y = 0
    · exact contMDiffAt_const.congr_of_eventuallyEq ((hra y hy).mono fun z hz => (hr z hz).2)
    · exact ((hnb y hy).div₀ (hna y hy) (norm_ne_zero_iff.2 hy)).congr_of_eventuallyEq
        ((ha0 y hy).mono fun z hz => if_neg hz)
  · refine ⟨?_, ?_, ?_, hr y⟩
    · beta_reduce
      split_ifs with h
      exacts [norm_one, norm_smul_inv_norm (hp y h)]
    · beta_reduce
      split_ifs with h
      exacts [one_pos, div_pos (norm_pos_iff.2 (hab y h)) (norm_pos_iff.2 h)]
    · by_cases h : a y = 0
      · have h2 : b y = 0 := (congrArg imQ (hra y h).self_of_nhds).trans h
        simp only [if_pos h]
        exact (congrArg (· * 1) h2).trans (by rw [show imQ (F y) = 0 from h]; simp)
      · have h2 := norm_ne_zero_iff.2 h
        simp only [if_neg h]
        change b y * _ = _ • (_ * a y)
        rw [mul_smul_comm, smul_mul_assoc, smul_comm]
        congr 1
        have h3 : b y * (b y * a y) = (-‖b y‖ ^ 2) • a y := by
          rw [← mul_assoc, hbb, smul_mul_assoc, one_mul]
        simp only [p, mul_sub, sub_mul, mul_assoc, haa, h3, mul_smul_comm, smul_mul_assoc, mul_one,
          one_mul, smul_sub, smul_smul]
        match_scalars <;> field_simp

end SeibergWitten
