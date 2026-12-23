/-
Gauge transformations with a logarithm carry limits along continuously.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.MonopoleFloer.Signs.GaugeRoots
import Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns

/-!
# Gauge transformations with a logarithm

A gauge transformation `exp (i ξ)` is joined to the identity by the transformations `exp (i z ξ)`.
They change the linearised monopole equations by terms of order zero which depend continuously on
`z`, and so they carry the limits of these equations along continuously.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_turns_exp`: **these gauge transformations.**
-/

open Complex Manifold MonopoleFloer SeibergWitten
open scoped ContDiff
open private norm_toSection_pair from Canon.Lemmas.MonopoleFloer.Signs.GaugeRoots
open private continuous_turnValues from Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {ξ : D.Slice → ℝ}

private theorem eq_add_comp_inverse {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g p q c : H →L[ℝ] H} (hg : g.IsInvertible) (h : ∀ x, (p - q) (g x) = g (c x)) :
    p = q + (g ∘L c) ∘L g.inverse := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 := h (g.inverse x)
  rw [hg.self_apply_inverse] at h1
  exact sub_eq_iff_eq_add'.1 h1

/-- The operator at the pair zero moves little. -/
private theorem exists_norm_turnTerm_sub_le (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) :
    ∃ (b : D.ZeroTerm) (C : ℝ), ∀ {g g' : D.turns} {r r' : ℝ},
      (∀ y, (g.1 y : ℂ) = exp ((r * ξ y : ℝ) * I)) →
      (∀ y, (g'.1 y : ℂ) = exp ((r' * ξ y : ℝ) * I)) →
        ‖turnTerm g b - turnTerm g' b‖ ≤ C * |r - r'| := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun y k => frameDeriv D.frame k ξ y) (continuous_pi fun k => (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn D.isLocalFrameOn k) hξ).continuous).continuousOn
  let x (g : D.turns) : MonopoleFloer.Field D.Slice :=
    gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) 0
  have h1 (g : D.turns) : IsSmoothField (x g) :=
    isSmoothField_gaugeField (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero) (coe_mem_gaugeGroup g) isSmoothField_zero
  have h2 (g : D.turns) : turnTerm g (D.unperturbed.limitTerm isSmoothField_zero) =
      D.unperturbed.limitTerm (h1 g) := (carriesTerm_turnTerm g _).eq
    (carriesTerm_limitTerm (N := D.unperturbed) g isSmoothField_zero (h1 g))
  refine ⟨D.unperturbed.limitTerm isSmoothField_zero,
    ‖pairProduct.toContinuousBilinearMap‖ * (2 * C), fun {g g' r r'} hg hg' => ?_⟩
  rw [h2, h2, mul_assoc]
  refine norm_limitTerm_sub_le (D := D.unperturbed) (c := 0) rfl (h1 g') (h1 g) fun y => ?_
  have h3 {g : D.turns} {r : ℝ} (hg : ∀ y, (g.1 y : ℂ) = exp ((r * ξ y : ℝ) * I)) :
      (∀ k, (x g).1 y k = -2 * r * frameDeriv D.frame k ξ y) ∧ (x g).2 y = 0 := by
    have h4 := VortexSurface.gaugeField_mul_exp (he := D.isLocalFrameOn) D.field_ne_zero
      (g := fun _ => 1) ⟨contMDiff_const, fun _ => norm_one⟩ (f := fun y => r * ξ y)
      (contMDiff_const.mul hξ) (fun y => (hg y).trans (one_mul _).symm) 0 y
    rw [gaugeField_one] at h4
    refine ⟨fun k => (h4.1 k).trans ?_, h4.2.trans (zero_mul _)⟩
    have h5 : frameDeriv D.frame k (fun y => r * ξ y) y = r * frameDeriv D.frame k ξ y :=
      frameDeriv_const_smul k r (hξ.mdifferentiableAt (by simp))
    change 0 - 2 * _ = _
    rw [h5]
    ring
  refine ((norm_toSection_pair (D := D.unperturbed) (x g - x g') y).2.2 (2 * C * |r - r'|) 0
    (fun k => ?_) ?_).trans_eq (add_zero _)
  · have h4 := (norm_le_pi_norm (fun k => frameDeriv D.frame k ξ y) k).trans (hC y trivial)
    rw [Real.norm_eq_abs] at h4
    calc |(x g).1 y k - (x g').1 y k| = 2 * |frameDeriv D.frame k ξ y| * |r - r'| := by
          rw [(h3 hg).1, (h3 hg').1, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_two,
            mul_right_comm]
      _ ≤ 2 * C * |r - r'| := by gcongr
  · change ‖(x g).2 y - (x g').2 y‖ ≤ 0
    rw [(h3 hg).2, (h3 hg').2, sub_zero, norm_zero]

/-- **Gauge transformations with a logarithm** are joined to the identity, and on their way they
carry all limits along continuously. -/
theorem exists_turns_exp (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) : ∃ u : unitInterval → D.turns,
    u 0 = 1 ∧ (∀ z y, ((u z).1 y : ℂ) = exp ((z * ξ y : ℝ) * I)) ∧
      Continuous (fun p : unitInterval × D.Slice => ((u p.1).1 p.2 : ℂ)) ∧
        ∀ t : D.Limit, Continuous fun z => Limit.term (u z • t) := by
  have hξ' (z : unitInterval) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => z * ξ y :=
    contMDiff_const.mul hξ
  let u (z : unitInterval) : D.turns := expTurn (hξ' z)
  have h1 (z : unitInterval) (y : D.Slice) : ((u z).1 y : ℂ) = exp ((z * ξ y : ℝ) * I) :=
    Circle.coe_exp _
  have h2 : Continuous fun p : unitInterval × D.Slice => ((u p.1).1 p.2 : ℂ) := by
    have := hξ.continuous
    simp only [h1]
    fun_prop
  refine ⟨u, Subtype.ext (funext fun y => Circle.ext ?_), h1, h2, fun t => ?_⟩
  · rw [h1]
    simp
  · obtain ⟨b, C, hC⟩ := exists_norm_turnTerm_sub_le hξ
    have h3 : Continuous fun z => turnTerm (u z) b := by
      refine (LipschitzWith.of_dist_le' (K := C) fun z w => ?_).continuous
      rw [dist_eq_norm]
      exact hC (h1 z) (h1 w)
    have h4 := continuous_turnValues h2
    have h5 (z : unitInterval) : (turnValues (u z)).IsInvertible := ⟨_, rfl⟩
    have h6 : Continuous fun z => (turnValues (u z)).inverse := continuous_iff_continuousAt.2
      fun z => ((h5 z).contDiffAt_map_inverse (n := 0)).continuousAt.comp
        (f := fun z => turnValues (u z)) h4.continuousAt
    have h7 (z : unitInterval) : Limit.term (u z • t) = turnTerm (u z) b +
        (turnValues (u z) ∘L (t.term - b)) ∘L (turnValues (u z)).inverse :=
      eq_add_comp_inverse (h5 z)
        ((Limit.carriesTerm_smul (u z) t).sub_apply (carriesTerm_turnTerm (u z) b))
    simp only [h7]
    exact h3.add ((h4.clm_comp continuous_const).clm_comp h6)

end FurtherProofs.MonopoleKnot.SliceDatum
