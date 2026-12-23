/-
The normal section of a line of vortices away from the line.
-/
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart

/-!
# The normal section of a line away from the line

Near a zero of the perturbation a line of vortices begins. Its normal section is the part of a
constant spinor that belongs to the direction of the perturbation. We show that it has no zeros away
from the line.

## Main results

* `SeibergWitten.VortexEnd.FlatChart.eq_line_of_alphaPart_eq_zero`
* `SeibergWitten.VortexEnd.StillSet.IsContinued.exists_le_norm`
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F)

/-- The spinor of a line belongs to the part `β` for the direction of the line. -/
theorem FlatChart.imQ_line_mul_spinor : imQ Z.line * Z.spinor = -(Z.spinor * imQ Z.spin) := by
  have h := Z.isFlatLine.isFlatFrame
  have h1 : imQ Z.line * imQ Z.side = -(imQ Z.side * imQ Z.line) := by
    have h2 := Z.isFlatLine.isFlatRegion.dotProduct_eq_zero
    rw [imQ_mul_imQ_eq, imQ_mul_imQ_eq, dotProduct_comm Z.side, h2, ← cross_anticomm Z.line]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, -cross_anticomm]
  rw [FlatChart.spinor, mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, h1, neg_mul, neg_mul, mul_assoc
    (imQ Z.side), h.imQ_mul, mul_assoc _ (lineValue _ _), lineValue_mul_imQ]
  simp only [mul_assoc]

/-- The part `α` of the spinor of a line is zero for the direction of the line only. -/
theorem FlatChart.eq_line_of_alphaPart_eq_zero {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (h : alphaPart v Z.spin Z.spinor = 0) : v = Z.line := by
  have hf := Z.isFlatLine.isFlatFrame
  have h1 : imQ v * Z.spinor = imQ Z.line * Z.spinor := by
    have h2 := alphaPart_add_betaPart v Z.spin Z.spinor
    rw [h, zero_add] at h2
    have h3 := imQ_mul_betaPart (φ := Z.spinor) hv hf.spinorDirection
    rw [h2] at h3
    rw [h3, Z.imQ_line_mul_spinor]
  have h2 : Z.spinor ≠ 0 := by
    have h3 : Z.rate / ‖Z.rate‖ ≠ 0 := div_ne_zero Z.isFlatLine.rate_ne_zero
      (ofReal_ne_zero.2 (norm_ne_zero_iff.2 Z.isFlatLine.rate_ne_zero))
    have h4 := lineValue_mul (a := Z.rate / ‖Z.rate‖) (b := (Z.rate / ‖Z.rate‖)⁻¹)
      hf.spinorDirection
    rw [mul_inv_cancel₀ h3, lineValue_eq] at h4
    refine neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.1 ?_)
      (norm_ne_zero_iff.1 ?_)) fun h5 => ?_)
    · rw [hf.norm_normal]
      exact one_ne_zero
    · rw [hf.norm_spinor]
      exact one_ne_zero
    · rw [h5, zero_mul] at h4
      simp at h4
  have h3 := mul_right_cancel₀ h2 h1
  funext k
  fin_cases k
  · exact congrArg (·.imI) h3
  · exact congrArg (·.imJ) h3
  · exact congrArg (·.imK) h3

/-- The component of the field along the line. -/
theorem FlatChart.dotProduct_line {p : ℝ × ℂ} (hp : p ∈ Z.source) :
    F (Z.toFun p) ⬝ᵥ Z.line = Z.length p.1 := by
  have hr := Z.isFlatLine.isFlatRegion
  have h1 : Z.line ⨯₃ Z.side ⬝ᵥ Z.line = 0 := by
    rw [dotProduct_comm, dot_self_cross]
  simp only [Z.isFlatLine.field_apply p hp, add_dotProduct, smul_dotProduct, h1, hr.dotProduct_line,
    dotProduct_comm Z.side, hr.dotProduct_eq_zero, smul_eq_mul, mul_zero, mul_one, add_zero]

/-- The field near a line has the direction of the line on the line only. -/
theorem FlatChart.snd_eq_zero {p : ℝ × ℂ} (hp : p ∈ Z.source) {l : ℝ}
    (h : F (Z.toFun p) = l • Z.line) (hl : |deriv Z.length p.1| ≤ ‖Z.rate‖) : p.2 = 0 := by
  have h1 := Z.isFlatLine.field_apply p hp
  have hr := Z.isFlatLine.isFlatRegion
  have h2 : acrossField Z.length Z.rate p = 0 := by
    have h3 := congrArg (· ⬝ᵥ Z.side) (h1.symm.trans h)
    have h4 := congrArg (· ⬝ᵥ (Z.line ⨯₃ Z.side)) (h1.symm.trans h)
    have h5 : Z.line ⨯₃ Z.side ⬝ᵥ Z.side = 0 := by
      rw [dotProduct_comm, dot_cross_self]
    have h6 : Z.side ⬝ᵥ Z.line ⨯₃ Z.side = 0 := dot_cross_self _ _
    have h7 : Z.line ⬝ᵥ Z.line ⨯₃ Z.side = 0 := dot_self_cross _ _
    have h8 : Z.line ⨯₃ Z.side ⬝ᵥ Z.line ⨯₃ Z.side = 1 := by
      rw [cross_dot_cross, hr.dotProduct_eq_zero, hr.dotProduct_line, hr.dotProduct_plane]
      norm_num
    simp only [add_dotProduct, smul_dotProduct, hr.dotProduct_eq_zero, hr.dotProduct_plane, h5, h6,
      h7, h8, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at h3 h4
    have h9 : 2 * I * acrossField Z.length Z.rate p = 0 := Complex.ext h3 h4
    simpa using h9
  have h3 := congrArg norm (eq_neg_of_add_eq_zero_left h2)
  have h4 := mul_le_mul hl (abs_re_le_norm p.2) (abs_nonneg _) (norm_nonneg _)
  have h5 := norm_pos_iff.2 Z.isFlatLine.rate_ne_zero
  rw [norm_neg, norm_mul, norm_mul, norm_div, norm_I, norm_conj, norm_real, Real.norm_eq_abs,
    abs_mul, norm_ofNat] at h3
  have h6 : ‖Z.rate‖ * ‖p.2‖ ≤ 0 := by linarith
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h6 h5)

section Continued

variable {J : Type*} {N : StillSet he u J} {V : Set Y} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} (h : N.IsContinued V v μ σ) (hv : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hμ : ∀ t y, 0 < μ t y) {j : J}

include h hv hμ

/-- The section that continues the vacuum does not move. -/
theorem StillSet.IsContinued.apply_eq {p : ℝ × ℂ} (hp : p ∈ closure (N.chart j).region)
    (hV : (N.chart j).toFun p ∉ V) (t : ℝ) :
    σ t ((N.chart j).toFun p) = σ 0 ((N.chart j).toFun p) := by
  have h0 := (h.eventually_eq j p hp hV).self_of_nhds
  have h1 := (h0 t).1.symm.trans (h0 0).1
  have h2 := congrArg (fun w => w ⬝ᵥ w) h1
  simp only [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, mul_one] at h2
  rw [(mul_self_inj (hμ t _).le (hμ 0 _).le).1 h2] at h1
  rw [(h0 t).2, (h0 0).2, smul_right_injective _ (hμ 0 _).ne' h1]

/-- **Away from the zeros on the line** the section that continues the vacuum is not small. -/
theorem StillSet.IsContinued.exists_le_norm (hV : IsOpen V) (hσ : Continuous (σ 0))
    (hj : ∀ t, |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖) {d : ℝ} (hd : 0 < d) :
    ∃ c > 0, ∀ p ∈ closure (N.chart j).region, (N.chart j).toFun p ∉ V →
      d ≤ ‖p.2‖ ∨ (N.chart j).length p.1 ≤ 0 → c ≤ ‖σ 0 ((N.chart j).toFun p)‖ := by
  have hc : ContinuousOn (N.chart j).toFun (closure (N.chart j).region) :=
    (N.chart j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.mono (N.chart j).closure_subset
  have hK : IsCompact (closure (N.chart j).region ∩ ((N.chart j).toFun ⁻¹' Vᶜ ∩
      {p | d ≤ ‖p.2‖ ∨ (N.chart j).length p.1 ≤ 0})) := by
    refine (N.chart j).isCompact_closure.of_isClosed_subset ?_ inter_subset_left
    rw [← inter_assoc]
    exact (hc.preimage_isClosed_of_isClosed isClosed_closure hV.isClosed_compl).inter
      ((isClosed_le continuous_const continuous_snd.norm).union (isClosed_le
        ((N.chart j).isFlatLine.contDiff.continuous.comp continuous_fst) continuous_const))
  obtain ⟨c, hc0, hc⟩ := hK.exists_forall_le' (f := fun p => ‖σ 0 ((N.chart j).toFun p)‖)
    (hσ.norm.comp_continuousOn (hc.mono inter_subset_left)) (a := 0) fun p hp => by
      have hp0 := (N.chart j).closure_subset hp.1
      obtain ⟨h0, h1⟩ := (h.eventually_eq j p hp.1 hp.2.1).self_of_nhds 0
      rw [(N.chart j).isFlatLine.direction_eq p hp0] at h1
      refine norm_pos_iff.2 fun h2 => ?_
      rw [h1, smul_eq_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.2
        (N.chart j).isFlatLine.rate_ne_zero))] at h2
      rw [(N.chart j).eq_line_of_alphaPart_eq_zero (hv 0 _) h2] at h0
      rcases hp.2.2 with h4 | h4
      · rw [(N.chart j).snd_eq_zero hp0 h0 (hj p.1), norm_zero] at h4
        linarith
      · rw [← (N.chart j).dotProduct_line hp0, h0, smul_dotProduct,
          (N.chart j).isFlatLine.isFlatRegion.dotProduct_line, smul_eq_mul, mul_one] at h4
        linarith [hμ 0 ((N.chart j).toFun p)]
  exact ⟨c, hc0, fun p hp hpV hpd => hc p ⟨hp, hpV, hpd⟩⟩

end Continued

end SeibergWitten.VortexEnd
