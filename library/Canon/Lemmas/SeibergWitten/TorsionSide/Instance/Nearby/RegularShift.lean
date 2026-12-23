/-
Regular data of nearby classes.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Control
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.RegularForm

/-!
# Regular moves to nearby classes

Classes tending to that of a datum have moves with weights tending to zero and perturbation that
of the datum.  An exact perturbation of the moved datum supported away from the ends, as small as
one likes, makes it regular; it is again a move, the two-form being closed in either frame, so the
moved regular data are controlled in common and their perturbations tend to that of the datum.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_shift_addExact`: one regular move.
* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_regularShifts`: the moves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

namespace PreData

variable {d : P.PreData b}

/-- The components in the old frame of a form with small components in the new one. -/
private theorem abs_frameTwoForm_shift_le (S : d.Shift) {y : P.carrier}
    (hw : ∀ i, |S.weight y i| ≤ 1 / 12) {κ : P.carrier → Fin 3 → ℝ} {ε : ℝ}
    (hκ : ∀ k, |κ y k| ≤ ε) (k : Fin 3) :
    |frameTwoForm S.isFrame κ y ![d.frame (k + 1) y, d.frame (k + 2) y]| ≤ 216 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hκ 0)
  obtain ⟨-, -, hA, -⟩ := shiftFrame_bounds (he := d.isFrame) (v := d.endField) S.isFrame hw
  have hpair : ∀ l m : Fin 3,
      |frameTwoForm S.isFrame κ y ![S.frame l y, S.frame m y]| ≤ 3 * ε := fun l m => by
    rw [frameTwoForm_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => ε)
      fun i _ => ?_).trans (le_of_eq (by simp)))
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hκ i)
    split_ifs <;> norm_num
  rw [← sum_frameMatrix_smul S.isFrame d.frame (k + 1) y,
    ← sum_frameMatrix_smul S.isFrame d.frame (k + 2) y, apply_sum_smul_sum_smul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 72 * ε)
    fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => 24 * ε) fun m _ => ?_).trans (le_of_eq (by simp; ring)))).trans ?_)
  · rw [abs_mul, abs_mul]
    calc |frameMatrix S.isFrame d.frame y (k + 1) l| * |frameMatrix S.isFrame d.frame y (k + 2) m| *
          |frameTwoForm S.isFrame κ y ![S.frame l y, S.frame m y]|
        ≤ 2 * 2 * (3 * ε) := mul_le_mul (mul_le_mul (hA _ l) (hA _ m) (abs_nonneg _) zero_le_two)
          (hpair l m) (abs_nonneg _) (by norm_num)
      _ ≤ 24 * ε := by linarith
  · simp
    linarith

variable (d) in
/-- **A move becomes regular by a small change of its perturbation.** -/
theorem exists_shift_addExact [ConnectedSpace P.carrier] (hE : P.numEnds ≠ 0) (S₀ : d.Shift)
    (hw : ∀ y i, |S₀.weight y i| ≤ 1 / 12) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : d.Shift, S.weight = S₀.weight ∧ S.periods = S₀.periods ∧
      spinorRemainder S.isFrame d.endField = spinorRemainder S₀.isFrame d.endField ∧
      (∀ y (k : Fin 3), |S.form y ![d.frame (k + 1) y, d.frame (k + 2) y] -
        S₀.form y ![d.frame (k + 1) y, d.frame (k + 2) y]| ≤ ε) ∧
      ∃ d' : P.Data b, d'.toPreData = S.preData hE := by
  obtain ⟨K, c, hK, hKd, hc, hc0, hsmall, d', hd'⟩ :=
    (S₀.preData hE).exists_data_addExact (div_pos hε (by norm_num : (0 : ℝ) < 216))
  set X : P.TwoForm := frameTwoForm S₀.isFrame fun y k =>
    frameCurl S₀.isFrame (fun i z => c z i) k y
  set d₁ := (S₀.preData hE).addExact hK hKd hc hc0
  have hX0 : ∀ y, 0 < d.exhaustion y → X y = 0 := fun y hy => by
    have hyK : y ∉ K := fun h => disjoint_left.1 hKd h hy
    have h : ∀ k, frameCurl S₀.isFrame (fun i z => c z i) k y = 0 := fun k => by
      rw [frameCurl_congr S₀.isFrame (μ' := fun _ _ => (0 : ℝ)) (fun l => by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with z hz
        simp [hc0 z hz]) k]
      simp [frameCurl, FrameHodge.frameDeriv_constant]
    simp [X, frameTwoForm, h]
    rfl
  refine ⟨{ S₀ with
      form := S₀.form + X
      isSmoothForm_form := d₁.isSmoothForm_form d.endField
      integral_form := fun w hw hws =>
        (integral_sum_frameDeriv_mul_shiftFrame S₀.isFrame S₀.pos (S₀.form + X) w).symm.trans
          (d₁.integral_form d.endField w hw hws)
      form_eq := fun y hy => by
        rw [Pi.add_apply, hX0 y hy, add_zero]
        exact S₀.form_eq y hy }, rfl, rfl, rfl, fun y k => ?_, d', hd'.trans rfl⟩
  show |(S₀.form + X) y ![d.frame (k + 1) y, d.frame (k + 2) y] -
    S₀.form y ![d.frame (k + 1) y, d.frame (k + 2) y]| ≤ ε
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, add_sub_cancel_left]
  exact (abs_frameTwoForm_shift_le S₀ (hw y) (hsmall y) k).trans (le_of_eq (by ring))

end PreData

variable [ConnectedSpace P.carrier]

/-- **Regular moves to classes tending to that of a datum**: their weights and the differences of
their perturbations tend to zero, and their data are controlled in common and regular. -/
theorem Data.exists_regularShifts (d : P.Data b) (hE : P.numEnds ≠ 0) {x : ℕ → Fin n → ℝ}
    (hx : Tendsto x atTop (𝓝 d.periods)) :
    ∃ (S : ℕ → d.toPreData.Shift) (𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))) (B : ℝ),
      (∀ i, HasSliceNets (𝓛 i)) ∧
      (∀ ε > 0, ∀ᶠ m in atTop, ∀ y i, |(S m).weight y i| ≤ ε ∧
        ∀ k, |frameDeriv d.frame k (fun z => (S m).weight z i) y| ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ m in atTop, ∀ y (k : Fin 3),
        |(S m).form y ![d.frame (k + 1) y, d.frame (k + 2) y] -
          d.form d.endField y ![d.frame (k + 1) y, d.frame (k + 2) y]| ≤ ε) ∧
      ∀ᶠ m in atTop, (S m).periods = x m ∧
        ((S m).preData hE).IsControlled d.strength 𝓛 B ∧
          ∃ d' : P.Data b, d'.toPreData = (S m).preData hE := by
  obtain ⟨C, K, hC, hshift⟩ := d.toPreData.exists_shift
  set η₀ : P.TwoForm := d.form d.endField
  have hη₀ : IsSmoothForm (𝓡 3) η₀ := d.isSmoothForm_form d.endField
  have hcont : ∀ k : Fin 3,
      Continuous fun y => η₀ y ![d.frame (k + 1) y, d.frame (k + 2) y] := fun k =>
    (hη₀.contMDiff_apply_vectorFields (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)).continuous
  obtain ⟨F, hF⟩ := ((d.isCompact_le 0).image (continuous_pi hcont).norm).bddAbove
  obtain ⟨𝓛, B, h𝓛, hctrl⟩ := d.toPreData.exists_isControlled_preData hE
    (max (max K (F + 1)) (‖d.periods‖ + 1))
  have hclosed := d.integral_form d.endField
  obtain ⟨Z, -⟩ := hshift.self_of_nhds η₀ hη₀ hclosed fun _ _ => rfl
  have ht := tendsto_iff_norm_sub_tendsto_zero.1 hx
  have hw0 : Tendsto (fun m => C * ‖x m - d.periods‖) atTop (𝓝 0) := by simpa using ht.const_mul C
  have key : ∀ m : ℕ, ∃ S : d.toPreData.Shift,
      C * ‖x m - d.periods‖ ≤ 1 / 12 → ‖x m - d.periods‖ ≤ 1 →
      (∃ S₀ : d.toPreData.Shift, S₀.periods = x m ∧ S₀.form = η₀ ∧
        (∀ y i, |S₀.weight y i| ≤ C * ‖x m - d.periods‖ ∧
          ∀ k, |frameDeriv d.frame k (fun z => S₀.weight z i) y| ≤ C * ‖x m - d.periods‖) ∧
        ∀ y, d.exhaustion y ≤ 0 → ∀ k, ‖spinorRemainder S₀.isFrame d.endField k y‖ ≤ K) →
      S.periods = x m ∧ (∀ y i, |S.weight y i| ≤ C * ‖x m - d.periods‖ ∧
        ∀ k, |frameDeriv d.frame k (fun z => S.weight z i) y| ≤ C * ‖x m - d.periods‖) ∧
      (∀ y (k : Fin 3), |S.form y ![d.frame (k + 1) y, d.frame (k + 2) y] -
        η₀ y ![d.frame (k + 1) y, d.frame (k + 2) y]| ≤ 1 / ((m : ℝ) + 1)) ∧
      (S.preData hE).IsControlled d.strength 𝓛 B ∧
      ∃ d' : P.Data b, d'.toPreData = S.preData hE := fun m => by
    by_cases h : C * ‖x m - d.periods‖ ≤ 1 / 12 ∧ ‖x m - d.periods‖ ≤ 1 ∧
      ∃ S₀ : d.toPreData.Shift, S₀.periods = x m ∧ S₀.form = η₀ ∧
        (∀ y i, |S₀.weight y i| ≤ C * ‖x m - d.periods‖ ∧
          ∀ k, |frameDeriv d.frame k (fun z => S₀.weight z i) y| ≤ C * ‖x m - d.periods‖) ∧
        ∀ y, d.exhaustion y ≤ 0 → ∀ k, ‖spinorRemainder S₀.isFrame d.endField k y‖ ≤ K
    · obtain ⟨h12, h1, S₀, hp, hη, hw, hK⟩ := h
      have hw12 : ∀ y i, |S₀.weight y i| ≤ 1 / 12 := fun y i => (hw y i).1.trans h12
      obtain ⟨S, hSw, hSp, hSf, hSη, hreg⟩ := d.toPreData.exists_shift_addExact hE S₀ hw12
        (show 0 < 1 / ((m : ℝ) + 1) by positivity)
      rw [hη] at hSη
      refine ⟨S, fun _ _ _ => ⟨hSp.trans hp, fun y i => hSw ▸ hw y i, hSη,
        hctrl S (fun y i => hSw ▸ hw12 y i) ?_ (fun y hy k => ?_) (fun y hy k => ?_), hreg⟩⟩
      · rw [hSp, hp]
        linarith [norm_le_norm_add_norm_sub' (x m) d.periods,
          le_max_right (max K (F + 1)) (‖d.periods‖ + 1)]
      · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
        rw [hSf]
        exact hK y hy k
      · refine le_trans ?_ ((le_max_right K (F + 1)).trans (le_max_left _ _))
        have hF' : |η₀ y ![d.frame (k + 1) y, d.frame (k + 2) y]| ≤ F :=
          (norm_le_pi_norm (fun j : Fin 3 => η₀ y ![d.frame (j + 1) y, d.frame (j + 2) y]) k).trans
            (hF (mem_image_of_mem _ hy))
        have h1m : 1 / ((m : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [m.cast_nonneg (α := ℝ)]
        exact (norm_le_norm_add_norm_sub' (S.form y ![d.frame (k + 1) y, d.frame (k + 2) y])
          (η₀ y ![d.frame (k + 1) y, d.frame (k + 2) y])).trans
            (add_le_add hF' ((hSη y k).trans h1m))
    · exact ⟨Z, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose S hS using key
  have hev : ∀ᶠ m in atTop, (S m).periods = x m ∧
      (∀ y i, |(S m).weight y i| ≤ C * ‖x m - d.periods‖ ∧
        ∀ k, |frameDeriv d.frame k (fun z => (S m).weight z i) y| ≤ C * ‖x m - d.periods‖) ∧
      (∀ y (k : Fin 3), |(S m).form y ![d.frame (k + 1) y, d.frame (k + 2) y] -
        η₀ y ![d.frame (k + 1) y, d.frame (k + 2) y]| ≤ 1 / ((m : ℝ) + 1)) ∧
      ((S m).preData hE).IsControlled d.strength 𝓛 B ∧
      ∃ d' : P.Data b, d'.toPreData = (S m).preData hE := by
    filter_upwards [hx.eventually hshift,
      hw0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 12)),
      ht.eventually (eventually_le_nhds zero_lt_one)] with m hm h12 h1
    exact hS m h12 h1 (hm η₀ hη₀ hclosed fun _ _ => rfl)
  refine ⟨S, 𝓛, B, h𝓛, fun ε hε => ?_, fun ε hε => ?_, hev.mono fun m h => ⟨h.1, h.2.2.2⟩⟩
  · filter_upwards [hev, hw0.eventually (eventually_le_nhds hε)] with m h hm y i
    exact ⟨(h.2.1 y i).1.trans hm, fun k => ((h.2.1 y i).2 k).trans hm⟩
  · filter_upwards [hev, tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (eventually_le_nhds hε)] with m h hm y k
    exact (h.2.2.1 y k).trans hm

end SeibergWitten.TorsionSide.TorusManifold

end
