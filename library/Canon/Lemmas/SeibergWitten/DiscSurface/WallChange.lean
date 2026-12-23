/-
Affine changes of operators with walls.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartChange

/-!
# Changes of operators with walls

An operator with a wall behind one edge of a strip becomes an operator with a wall behind an edge of
the strip `0 ≤ re z ≤ 1` by an affine change of the coordinate. The new direction of the tangent of
the edge depends on the frame.

## Main result

* `SeibergWitten.DiscSurface.IsWallOperator.affine`: affine changes of the coordinate.
-/

open Complex MeasureTheory Set
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

variable {K κ ℓ r σ τ t l : ℝ} {p q u : ℂ} {V V' : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ}
  {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- **Affine changes of an operator with a wall** behind the left edge. For `τ = -1` the wall gets
behind the right edge. -/
theorem IsWallOperator.affine (h : IsWallOperator K κ ℓ r σ 1 (-1) V B m c A A' C) (hV : IsOpen V)
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : 0 < r) (hτ : τ ^ 2 = 1) (hl : l ∈ Icc (1 / 2) 1) (hu : u ≠ 0)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hV' : ∀ z ∈ V', t + l * reSign τ z ∈ V ∧
      (z.re ∈ Icc 0 1 → t + l * (τ * z.re) ∈ Icc 0 ℓ) ∧
      (z.re ∉ Icc 0 1 → t + l * (τ * z.re) < 0) ∧ (z.re < 0 → τ = 1 ∧ u * p = conj u) ∧
      (1 < z.re → τ = -1 ∧ u * q = conj u)) :
    let w (z : ℂ) : ℂ := t + l * reSign τ z
    let n (u : ℂ) : ℂ →L[ℝ] ℂ := .mul ℝ ℂ u
    IsWallOperator (2 * K) κ 1 (2 * r) (τ * σ) p q V' {x | t + l * (τ * x) ∈ B}
      (fun z => l * m (w z)) (fun z => τ * l * c (w z)) (fun z => n u⁻¹ ∘L A (w z) ∘L n u)
      (fun z => τ • A' (w z)) (fun z => (τ * l) • n u⁻¹ ∘L C (w z) ∘L n u) := by
  intro w n
  obtain ⟨M, N, S, hM, hN, hS, hw, h1⟩ := h.exists_factors
  have hl0 : 0 < l := by linarith [hl.1]
  have hτ1 : |τ| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg τ) zero_le_one, sq_abs, hτ, one_pow]
  have hτ0 : τ ≠ 0 := fun h0 => by simp [h0] at hτ
  have hwd (z : ℂ) : HasFDerivAt w (l • reSign τ) z := by
    have h2 := ((l • reSign τ).hasFDerivAt (x := z)).const_add (t : ℂ)
    exact h2.congr_of_eventuallyEq (.of_forall fun x => by simp [w])
  have hwc : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_const.mul (reSign τ).contDiff)
  have hwV : MapsTo w V' V := fun z hz => (hV' z hz).1
  have hwr (z : ℂ) : (w z).re = t + l * (τ * z.re) := by simp [w, reSign_apply]
  have hI : reSign τ I = I := by rw [reSign_apply]; apply Complex.ext <;> simp
  -- derivatives in the direction of the edge
  have hd {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f V) {z : ℂ} (hz : z ∈ V') (a : ℝ) :
      fderiv ℝ (fun z => a * f (w z)) z I = a * l * fderiv ℝ f (w z) I := by
    have h2 := (((hf.contDiffAt (hV.mem_nhds (hwV hz))).differentiableAt (by simp)).hasFDerivAt.comp
      z (hwd z)).const_mul a
    refine (congrArg (· I) h2.fderiv).trans ?_
    simp [hI]
    ring
  have hn (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
      ((τ * l) • n u⁻¹ ∘L L ∘L n u) a = τ * l * (u⁻¹ * L (u * a)) := by simp [n]
  have hSc : ContDiffOn ℝ ∞ (fun z => (τ * l) • n u⁻¹ ∘L S (w z) ∘L n u) V' :=
    (contDiffOn_const.clm_comp ((hS.comp hwc.contDiffOn hwV).clm_comp
      contDiffOn_const)).const_smul _
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hτl : ‖(τ * l : ℂ)‖ = l := by
    rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, hτ1, one_mul, Real.norm_of_nonneg hl0.le]
  have hKr : 2 * K / (2 * r) = K / r := by field_simp
  have h3 (a b : ℂ) (hb : ‖b‖ ≤ K * ‖u * a‖) : ‖τ * l * (u⁻¹ * b)‖ ≤ 2 * K * ‖a‖ := by
    rw [norm_mul, hτl, norm_mul, norm_inv]
    rw [norm_mul] at hb
    calc l * (‖u‖⁻¹ * ‖b‖) ≤ 1 * (‖u‖⁻¹ * (K * (‖u‖ * ‖a‖))) := by
          gcongr
          exact hl.2
      _ = K * ‖a‖ := by field_simp
      _ ≤ 2 * K * ‖a‖ := by nlinarith [mul_nonneg hK (norm_nonneg a)]
  refine ⟨by rw [abs_mul, hτ1, h.abs_sign, one_mul], fun z => M (w z), fun z => τ * N (w z),
    fun z => (τ * l) • n u⁻¹ ∘L S (w z) ∘L n u, hM.comp hwc.contDiffOn hwV,
    contDiffOn_const.mul (hN.comp hwc.contDiffOn hwV), hSc, ⟨hp, hq, ?_, ?_,
      contDiffOn_const.mul (hw.contDiffOn_mass.comp hwc.contDiffOn hwV),
      contDiffOn_const.mul (hw.contDiffOn_shear.comp hwc.contDiffOn hwV), hSc.continuousOn,
      fun z hz hz1 => ?_, fun z hz hz1 => ?_, fun z hz hz1 hz2 => ?_, fun z hz hz1 a => ?_,
      fun z hz hz1 a => ?_⟩, fun z hz => ?_⟩
  · exact (by fun_prop : Continuous fun x : ℝ => t + l * (τ * x)).measurable hw.measurableSet
  · have h2 : {x : ℝ | t + l * (τ * x) ∈ B} =
        (fun x => l * τ * x) ⁻¹' ((fun x => t + x) ⁻¹' B) := by
      ext x
      simp [mul_assoc]
    rw [h2, Real.volume_preimage_mul_left (mul_ne_zero hl0.ne' hτ0), measure_preimage_add]
    refine (mul_le_mul_right hw.volume_le _).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_inv, abs_mul, hτ1, mul_one, abs_of_pos hl0]
    have h3 : l⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hl0 two_pos]
      linarith [hl.1]
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hK hr.le)
    nlinarith [mul_nonneg hK hr.le]
  · obtain ⟨h2, h3, h4⟩ := hw.page (w z) (hwV hz) (hwr z ▸ (hV' z hz).2.1 hz1)
    refine ⟨by rw [h2, mul_zero], by rw [h3, mul_zero], ContinuousLinearMap.opNorm_le_bound _ hκ
      fun a => ?_⟩
    rw [hn, norm_mul, hτl, norm_mul, norm_inv]
    have h5 := (S (w z)).le_of_opNorm_le h4 (u * a)
    rw [norm_mul] at h5
    calc l * (‖u‖⁻¹ * ‖S (w z) (u * a)‖) ≤ 1 * (‖u‖⁻¹ * (κ * (‖u‖ * ‖a‖))) := by
          gcongr
          exact hl.2
      _ = κ * ‖a‖ := by field_simp
  · obtain ⟨h2, h3, h4, h5⟩ := hw.layer (w z) (hwV hz) (by rw [hwr]; exact hz1)
    have h0 (a : ℝ) : |τ * l * l * a| = l * l * |a| := by
      rw [abs_mul, abs_mul, abs_mul, hτ1, abs_of_pos hl0, one_mul]
    rw [hd hw.contDiffOn_mass hz, hd hw.contDiffOn_shear hz, hKr, h0, abs_mul, abs_mul, abs_mul,
      abs_mul, abs_mul, hτ1, abs_of_pos hl0, one_mul]
    have h6 : 0 ≤ K / r := div_nonneg hK hr.le
    have h7 := hl.2
    refine ⟨by nlinarith, ?_, ?_, ?_⟩
    · exact (mul_le_of_le_one_left (abs_nonneg _) h7).trans h3
    · have h8 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hl0.le hl0.le)
      refine h8.trans ?_
      have h9 : l * l * (K / r + |m (w z)|) ≤ K / r + l * |m (w z)| := by
        have h10 : l * l ≤ l := mul_le_of_le_one_left hl0.le h7
        nlinarith [abs_nonneg (m (w z))]
      nlinarith
    · have h8 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hl0.le hl0.le)
      refine h8.trans ?_
      rw [mul_div_assoc, mul_div_assoc, hKr]
      have h9 : 0 ≤ κ * (K / r) := mul_nonneg hκ h6
      nlinarith [mul_le_of_le_one_left hl0.le h7]
  · obtain ⟨h2, h3, h4, h5⟩ := hw.mass (w z) (hwV hz) (by rw [hwr]; exact hz1)
      fun h0 => ((hV' z hz).2.2.1 hz2).not_ge (hwr z ▸ h0.1)
    rw [hd hw.contDiffOn_mass hz, hd hw.contDiffOn_shear hz, h3, h5, mul_zero, mul_zero, abs_mul,
      abs_mul, abs_of_pos hl0]
    have h6 : 0 < m (w z) := (inv_pos.2 hr).trans_le h2
    refine ⟨?_, rfl, ?_, rfl⟩
    · rw [mul_inv]
      nlinarith [hl.1, inv_pos.2 hr]
    · have h7 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hl0.le hl0.le)
      refine h7.trans ?_
      have h8 : 0 ≤ κ * (l * m (w z)) := by positivity
      nlinarith [hl.2]
  · obtain ⟨hτ2, hpu⟩ := (hV' z hz).2.2.2.1 hz1
    have h2 := hw.left (w z) (hwV hz) (hwr z ▸ (hV' z hz).2.2.1 fun h0 => hz1.not_ge h0.1) (u * a)
    refine le_trans (le_of_eq ?_) (h3 a _ h2)
    congr 1
    rw [hn, hτ2]
    simp only [map_mul, ← hpu]
    push_cast
    field_simp
  · obtain ⟨hτ2, hqu⟩ := (hV' z hz).2.2.2.2 hz1
    have h2 := hw.left (w z) (hwV hz) (hwr z ▸ (hV' z hz).2.2.1 fun h0 => hz1.not_ge h0.2) (u * a)
    refine le_trans (le_of_eq ?_) (h3 a _ h2)
    congr 1
    rw [hn, hτ2]
    simp only [map_mul, ← hqu]
    push_cast
    field_simp
    ring
  · obtain ⟨h2, h3, h4, h5, h6⟩ := h1 (w z) (hwV hz)
    refine ⟨h2, ?_, ?_, fun hz1 => ?_, fun b => ⟨?_, ?_, ?_⟩⟩
    · rw [ofReal_mul, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, hτ1, one_mul]
      exact h3
    · have h7 := (((hN.contDiffAt (hV.mem_nhds (hwV hz))).differentiableAt
        (by simp)).hasFDerivAt.comp z (hwd z)).const_mul (τ : ℂ)
      have h8 : fderiv ℝ (fun z => τ * N (w z)) z I = τ * (l * fderiv ℝ N (w z) I) := by
        refine (congrArg (· I) h7.fderiv).trans ?_
        simp [hI]
      rw [h8, ← mul_assoc, norm_mul, hτl]
      nlinarith [mul_le_of_le_one_left (norm_nonneg (fderiv ℝ N (w z) I)) hl.2]
    · obtain ⟨h7, h8⟩ := h5 (hwr z ▸ (hV' z hz).2.1 hz1)
      exact ⟨h7, by simp only [h8, ofReal_mul]⟩
    · change u⁻¹ * A (w z) (u * b) = _
      rw [(h6 _).1]
      field_simp
    · change τ • A' (w z) b = _
      rw [(h6 _).2.1, real_smul]
      ring
    · rw [hn, hn, (h6 _).2.2]
      ring

end SeibergWitten.DiscSurface
