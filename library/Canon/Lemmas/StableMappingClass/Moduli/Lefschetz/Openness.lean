/-
Every stable curve lies in a Lefschetz family that contains all curves near it.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Family
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Recognition
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Converge
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Normalisation

/-!
# Enough Lefschetz families

The model curves of small parameters fill a neighbourhood of the class of a stable curve, and they
form a Lefschetz family.

## Main results

* `exists_isLefschetzFamily_image_mem_nhds`.
-/

open Set Metric Filter Topology Module

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- Small parameters can be given linear coordinates in the unit ball. -/
theorem CoverDiscs.exists_coordinates_norm_lt {C : StableNodalCurve g n} (F : CoverDiscs C) :
    ∃ L : (Fin F.paramDim → ℂ) ≃L[ℂ] Param F.crit C.nodes n,
      ∀ b ∈ unitBall F.paramDim, ‖L b‖ < 1 / 8 := by
  set A := F.paramEquiv.toContinuousLinearMap
  set r : ℝ := 8 * (‖A‖ + 1)
  have hr : 0 < r := by positivity
  refine ⟨(ContinuousLinearEquiv.smulLeft (Units.mk0 (r⁻¹ : ℂ) (by simpa using hr.ne'))).trans
    F.paramEquiv, fun b hb => ?_⟩
  have hb' : ‖b‖ < 1 := mem_ball_zero_iff.1 hb
  have h := A.le_opNorm ((r⁻¹ : ℂ) • b)
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  refine (show _ ≤ _ from h).trans_lt ?_
  rw [← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div, div_lt_iff₀ hr]
  nlinarith [norm_nonneg A]

/-- **Every stable curve is the member over `0` of a Lefschetz family whose members near `0` are,
up to isomorphism, all stable curves near it.** -/
theorem exists_isLefschetzFamily_image_mem_nhds (C : StableNodalCurve g n) :
    ∃ (d : ℕ) (D : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n),
      StableNodalCurve.IsLefschetzFamily d D ∧
      StableNodalCurve.Moduli.mk (D ⟨0, mem_ball_self one_pos⟩) = StableNodalCurve.Moduli.mk C ∧
      ∀ U ∈ 𝓝 (⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin d → ℂ) 1),
        (fun b => StableNodalCurve.Moduli.mk (D b)) '' U ∈ 𝓝 (StableNodalCurve.Moduli.mk C) := by
  obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
    (2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
  obtain ⟨L, hL⟩ := F.exists_coordinates_norm_lt
  have h0 : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), w = 0 →
      StableNodalCurve.Moduli.mk (F.curve w ⟨f, P, r, hF⟩ hw) = StableNodalCurve.Moduli.mk C := by
    rintro _ hw rfl
    exact F.mk_curve_zero _ hw
  refine ⟨F.paramDim, _, F.isLefschetzFamily_curve hL ⟨f, P, r, hF⟩, h0 _ _ (map_zero L),
    fun U hU => ?_⟩
  have hU' : L '' (Subtype.val '' U) ∈ 𝓝 0 := by
    rw [← map_zero L]
    exact L.toHomeomorph.isOpenEmbedding.image_mem_nhds.2
      (isOpen_ball.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hU)
  refine mem_of_superset (hF.mk_curve_mem_nhds hf0 hmany hU') ?_
  rintro _ ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, hw, rfl⟩
  exact ⟨b, hb, rfl⟩

end StableMappingClass.Moduli
