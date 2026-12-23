/-
Displacements inside one neck seen from another.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Overlap

/-!
# Paths between necks

Two points of a good neck whose axial coordinates `log ‖x‖` differ by `l` are joined in it by a
path of cylindrical length at most `l + 4`.  If the first point is in a second good neck, far
enough from its ends, then so is the other, and its axial coordinate there differs from that of the
first by at most `2 (l + 4)`.

* `Riemannian.Surgery.exists_lift_in_neck`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 6

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- A path on a great circle with exponentially varying radius: it is smooth, and its length and
speed in the cylinder are controlled. -/
theorem exists_contDiff_cylinder_path {b b' : Space 3} (hb : b ≠ 0) (hb' : b' ≠ 0) :
    ∃ (w w' : ℝ → Space 3), ContDiff ℝ 1 w ∧ w 0 = b ∧ w 1 = b' ∧ (∀ r, HasDerivAt w (w' r) r) ∧
      (∀ r, w r ≠ 0 ∧ Real.log ‖w r‖ = (1 - r) * Real.log ‖b‖ + r * Real.log ‖b'‖) ∧
      ∀ r, ‖w' r‖ / ‖w r‖ ≤ |Real.log ‖b'‖ - Real.log ‖b‖| + 4 := by
  have hn : ∀ z : Space 3, z ≠ 0 → ‖(‖z‖⁻¹ • z)‖ = 1 := fun z hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨e, T, he, hye, hT, hz⟩ := Neck.exists_cos_sin_eq (hn b hb) (hn b' hb')
  set y := ‖b‖⁻¹ • b
  have hy : ‖y‖ = 1 := hn b hb
  set l := Real.log ‖b‖
  set Δ := Real.log ‖b'‖ - Real.log ‖b‖
  set γ : ℝ → Space 3 := fun r => Real.cos (r * T) • y + Real.sin (r * T) • e
  set γ' : ℝ → Space 3 := fun r => T • (-Real.sin (r * T) • y + Real.cos (r * T) • e)
  have hcirc : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → ‖p • y + q • e‖ = 1 := fun p q hpq => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_add_sq_real,
      real_inner_smul_left, real_inner_smul_right, hye, norm_smul p y, norm_smul q e, hy, he]
    simpa using hpq
  have hγ : ∀ r, ‖γ r‖ = 1 := fun r => hcirc _ _ (Real.cos_sq_add_sin_sq _)
  have hγ' : ∀ r, ‖γ' r‖ ≤ 4 := fun r => by
    rw [norm_smul, hcirc _ _ (by rw [neg_sq, Real.sin_sq_add_cos_sq]), mul_one,
      Real.norm_of_nonneg hT.1]
    exact hT.2.trans Real.pi_le_four
  have hγd : ∀ r, HasDerivAt γ (γ' r) r := fun r => by
    have h1 : HasDerivAt (fun s : ℝ => s * T) T r := by simpa using (hasDerivAt_id r).mul_const T
    refine ((((Real.hasDerivAt_cos _).comp r h1).smul_const y).add
      (((Real.hasDerivAt_sin _).comp r h1).smul_const e)).congr_deriv ?_
    simp only [γ', smul_add, smul_smul]
    ring_nf
  set w : ℝ → Space 3 := fun r => Real.exp (l + r * Δ) • γ r
  refine ⟨w, fun r => Real.exp (l + r * Δ) • γ' r + (Real.exp (l + r * Δ) * Δ) • γ r,
    (((contDiff_const.add (contDiff_id.mul contDiff_const)).exp).smul
      (((Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).smul contDiff_const))), ?_, ?_,
    fun r => ?_, fun r => ⟨?_, ?_⟩, fun r => ?_⟩
  · show Real.exp (l + 0 * Δ) • γ 0 = b
    simp only [γ, l, y, zero_mul, add_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      Real.exp_log (norm_pos_iff.2 hb), smul_inv_smul₀ (norm_ne_zero_iff.2 hb)]
  · show Real.exp (l + 1 * Δ) • γ 1 = b'
    rw [show l + 1 * Δ = Real.log ‖b'‖ by ring, Real.exp_log (norm_pos_iff.2 hb'),
      show γ 1 = ‖b'‖⁻¹ • b' by rw [hz]; simp [γ],
      smul_inv_smul₀ (norm_ne_zero_iff.2 hb')]
  · have h1 : HasDerivAt (fun s : ℝ => Real.exp (l + s * Δ)) (Real.exp (l + r * Δ) * Δ) r := by
      have h := (((hasDerivAt_id r).mul_const Δ).const_add l).exp
      simpa using h
    exact h1.smul (hγd r)
  · exact smul_ne_zero (Real.exp_ne_zero _) (norm_ne_zero_iff.1 (by rw [hγ]; exact one_ne_zero))
  · rw [norm_smul, hγ, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
    ring
  · have hpos := Real.exp_pos (l + r * Δ)
    rw [show ‖w r‖ = Real.exp (l + r * Δ) by
      rw [norm_smul, hγ, mul_one, Real.norm_of_nonneg hpos.le], div_le_iff₀ hpos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul (Real.exp (l + r * Δ)) (γ' r), norm_smul (Real.exp (l + r * Δ) * Δ) (γ r), hγ,
      mul_one, Real.norm_of_nonneg hpos.le, norm_mul,
      Real.norm_of_nonneg hpos.le, Real.norm_eq_abs]
    nlinarith [hγ' r]

/-- A path on a great circle with exponentially varying radius: its length and its speed in the
cylinder. -/
theorem exists_cylinder_path {b b' : Space 3} (hb : b ≠ 0) (hb' : b' ≠ 0) :
    ∃ (w w' : ℝ → Space 3), w 0 = b ∧ w 1 = b' ∧ (∀ r, HasDerivAt w (w' r) r) ∧
      (∀ r, w r ≠ 0 ∧ Real.log ‖w r‖ = (1 - r) * Real.log ‖b‖ + r * Real.log ‖b'‖) ∧
      ∀ r, ‖w' r‖ / ‖w r‖ ≤ |Real.log ‖b'‖ - Real.log ‖b‖| + 4 :=
  let ⟨w, w', _, h⟩ := exists_contDiff_cylinder_path hb hb'
  ⟨w, w', h⟩

/-- The shell in logarithmic coordinates. -/
theorem mem_shell_iff {L : ℝ} {z : Space 3} :
    z ∈ shell 3 L ↔ z ≠ 0 ∧ |Real.log ‖z‖| < L := by
  constructor
  · intro hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hz)
    exact ⟨ne_zero_of_mem_shell hz, abs_lt.2 ⟨(Real.lt_log_iff_exp_lt hn).2 hz.1,
      (Real.log_lt_iff_lt_exp hn).2 hz.2⟩⟩
  · rintro ⟨hz0, hz⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    exact ⟨(Real.lt_log_iff_exp_lt hn).1 (abs_lt.1 hz).1,
      (Real.log_lt_iff_lt_exp hn).1 (abs_lt.1 hz).2⟩

/-- **Displacements in one neck seen from another.** If `ψ b = φ a` for two good necks and `a` is
far enough from the ends, then every point `ψ b'` is some `φ a'` with
`|log ‖a'‖ - log ‖a‖| ≤ 2 (|log ‖b'‖ - log ‖b‖| + 4)`. -/
theorem exists_lift_in_neck :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M] {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)} {ε Q Q' : ℝ} {φ ψ : Space 3 → M},
      ε ≤ ε₀ → IsNeck g ε Q φ → IsNeck g ε Q' ψ → ∀ {a b b' : Space 3}, a ∈ shell 3 ε⁻¹ →
      b ∈ shell 3 ε⁻¹ → b' ∈ shell 3 ε⁻¹ → φ a = ψ b →
      |Real.log ‖a‖| + 2 * (|Real.log ‖b'‖ - Real.log ‖b‖| + 4) < ε⁻¹ →
      ∃ a' ∈ shell 3 ε⁻¹, φ a' = ψ b' ∧
        |Real.log ‖a'‖ - Real.log ‖a‖| ≤ 2 * (|Real.log ‖b'‖ - Real.log ‖b‖| + 4) := by
  obtain ⟨ε₁, hε₁, hε₁2, hbd⟩ := exists_transition_bounds.{u} (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨ε₁, hε₁, ?_⟩
  intro M _ _ _ _ g ε Q Q' φ ψ hεε hA hB a b b' ha hb hb' hab hroom
  set U := shell 3 ε⁻¹
  set D := |Real.log ‖b'‖ - Real.log ‖b‖| + 4 with hD
  obtain ⟨w, w', hw0, hw1, hwd, hwlog, hwspeed⟩ :=
    exists_cylinder_path (ne_zero_of_mem_shell hb) (ne_zero_of_mem_shell hb')
  have hwU : ∀ r ∈ Icc (0 : ℝ) 1, w r ∈ U := fun r hr => by
    refine mem_shell_iff.2 ⟨(hwlog r).1, ?_⟩
    rw [(hwlog r).2]
    have h0 := abs_lt.1 (mem_shell_iff.1 hb).2
    have h1 := abs_lt.1 (mem_shell_iff.1 hb').2
    exact abs_lt.2
      (convex_Ioo (-ε⁻¹) ε⁻¹ h0 h1 (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r))
  have hspeed : ∀ r ∈ Icc (0 : ℝ) 1, ψ (w r) ∈ φ '' U →
      |⟪invFunOn φ U (ψ (w r)), fderiv ℝ (invFunOn φ U ∘ ψ) (w r) (w' r)⟫ /
        ‖invFunOn φ U (ψ (w r))‖ ^ 2| ≤ 2 * D := by
    intro r hr hm
    have hb := ((hbd hεε hA hB (w r) (hwU r hr) hm).2 (w' r)).2
    refine le_trans (abs_le.2 (abs_le_of_sq_le_sq' ?_ (by positivity)))
      (mul_le_mul_of_nonneg_left (hwspeed r) zero_le_two)
    have hn : 0 < ‖w r‖ := norm_pos_iff.2 (hwlog r).1
    have h5 : (⟪w r, w' r⟫ / ‖w r‖ ^ 2) ^ 2 ≤ (‖w' r‖ / ‖w r‖) ^ 2 := by
      rw [← sq_abs (⟪w r, w' r⟫ / ‖w r‖ ^ 2), abs_div, abs_of_pos (pow_pos hn 2)]
      refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (pow_pos hn 2)).2 ?_) 2
      refine (abs_real_inner_le_norm (w r) (w' r)).trans (le_of_eq ?_)
      field_simp
    nlinarith [abs_le.1 hb, sq_nonneg (‖w' r‖ / ‖w r‖)]
  obtain ⟨hm, hlog⟩ := hA.exists_lift_along hB (hεε.trans_lt hε₁2) (γ := w) (γ' := w') (T := 1)
    (s := 2 * D) zero_le_one (by positivity) (fun r _ => hwd r) hwU ha (by rw [hw0, hab])
    (by linarith) hspeed 1 (right_mem_Icc.2 zero_le_one)
  rw [hw1] at hm hlog
  exact ⟨invFunOn φ U (ψ b'), invFunOn_mem hm, invFunOn_eq hm, by simpa using hlog⟩

end Riemannian.Surgery
