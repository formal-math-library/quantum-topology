/-
Sectors of the plane, flattened by piecewise-linear homeomorphisms.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Sectors of the plane

A closed cone in the plane with a connected base is a sector, and a piecewise-linear homeomorphism
carries every sector to a half plane.

## Main results

* `PL.PlaneSector.exists_sector`: a connected cone with a compact base is the plane or a sector.
* `PL.PlaneSector.exists_flattening`: a sector is flattened by a piecewise-linear homeomorphism.
-/

open Set Filter Topology

noncomputable section

namespace PL.PlaneSector

open Real in
/-- An angle is at most `δ` in absolute value if its point on the circle lies in the sector. -/
theorem abs_le_iff_cos_mul_le {x δ : ℝ} (h0 : 0 < δ) (h1 : δ < π) (hx : |x| < 2 * π - δ) :
    |x| ≤ δ ↔ cos δ * |sin x| ≤ sin δ * cos x := by
  have h2 : |sin x| = |sin (|x|)| := by
    rcases abs_choice x with h | h <;> simp [h]
  rw [h2, ← cos_abs x]
  have hy := abs_nonneg x
  generalize |x| = y at *
  rcases le_or_gt y π with h | h
  · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hy h), ← sub_nonneg (b := cos δ * _),
      ← sin_sub]
    refine ⟨fun h3 => sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), fun h3 => ?_⟩
    by_contra h4
    exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).not_ge h3
  · refine iff_of_false (by linarith) fun h3 => ?_
    have h4 : 0 < sin (y - π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h5 : 0 < sin (δ + y - π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_sub_pi] at h4 h5
    rw [abs_of_neg (by linarith)] at h3
    rw [sin_add] at h5
    linarith

/-- **Closed connected cones in the plane are sectors.**  A cone with vertex `0` in the plane, which
is connected off `0` and has a compact base and more than one ray, is the plane or a sector. -/
theorem exists_sector {S K : Set ℂ} (h0 : (0 : ℂ) ∉ S) (hS : IsPreconnected S)
    (hcone : ∀ w ∈ S, ∀ t : ℝ, 0 < t → (t : ℂ) * w ∈ S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hSK : ∀ w ∈ S, ∃ t : ℝ, 0 < t ∧ (t : ℂ) * w ∈ K)
    (h2 : ∃ v ∈ S, ∃ w ∈ S, ∀ t : ℝ, 0 < t → w ≠ t * v) :
    S = {0}ᶜ ∨ ∃ u : ℂ, u ≠ 0 ∧ ∃ k : ℝ, ∀ w, w ≠ 0 →
      (w ∈ S ↔ k * |(w * u).im| ≤ (w * u).re) := by
  by_cases h : ∀ w ≠ 0, w ∈ S
  · exact .inl (Subset.antisymm (fun w hw h => h0 (h ▸ hw)) h)
  right
  push Not at h
  obtain ⟨w₀, hw₀, hw₀S⟩ := h
  set a : ℂ := -w₀⁻¹ with ha
  have ha0 : a ≠ 0 := neg_ne_zero.2 (inv_ne_zero hw₀)
  have hne : ∀ w ∈ S, w * a ≠ 0 := fun w hw => mul_ne_zero (fun h => h0 (h ▸ hw)) ha0
  -- the angle from the ray of `-w₀`
  have hray : ∀ v w : ℂ, v ≠ 0 → w ≠ 0 → (v * a).arg = (w * a).arg →
      ∃ t : ℝ, 0 < t ∧ w = t * v := fun v w hv hw h => by
    have h1 := (Complex.arg_eq_arg_iff (mul_ne_zero hv ha0) (mul_ne_zero hw ha0)).1 h
    refine ⟨‖w * a‖ / ‖v * a‖, div_pos (norm_pos_iff.2 (mul_ne_zero hw ha0))
      (norm_pos_iff.2 (mul_ne_zero hv ha0)), ?_⟩
    rw [← mul_assoc] at h1
    push_cast
    exact (mul_right_cancel₀ ha0 h1).symm
  have hS0 : ∀ w ∈ S, w ≠ 0 := fun w hw h => h0 (h ▸ hw)
  have hpi : ∀ w ∈ S, (w * a).arg ≠ Real.pi := fun w hw h => by
    have h1 : (w₀ * a).arg = Real.pi := by
      rw [ha, mul_neg, mul_inv_cancel₀ hw₀, Complex.arg_neg_one]
    obtain ⟨t, ht, h2⟩ := hray w w₀ (hS0 w hw) hw₀ (h.trans h1.symm)
    exact hw₀S (h2 ▸ hcone w hw t ht)
  have hmem : ∀ w, w ≠ 0 → (w ∈ S ↔ (w * a).arg ∈ (fun w => (w * a).arg) '' S) := fun w hw => by
    refine ⟨fun h => ⟨w, h, rfl⟩, fun ⟨v, hv, h⟩ => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hray v w (hS0 v hv) hw h
    exact hcone v hv t ht
  have hcont : ContinuousOn (fun w => (w * a).arg) S := fun w hw =>
    (ContinuousAt.comp (g := Complex.arg) (f := fun w => w * a)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨hpi w hw,
        mul_ne_zero (hS0 w hw) ha0⟩)) (continuous_mul_const a).continuousAt).continuousWithinAt
  have hJ : (fun w => (w * a).arg) '' S = (fun w => (w * a).arg) '' K := by
    refine Subset.antisymm ?_ (image_mono hKS)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht, htK⟩ := hSK w hw
    exact ⟨_, htK, by simp only [mul_assoc, Complex.arg_real_mul _ ht]⟩
  obtain ⟨v, hv, w, hw, hvw⟩ := h2
  have hIcc := eq_Icc_of_connected_compact ⟨Set.Nonempty.image _ ⟨v, hv⟩, hS.image _ hcont⟩
    (hJ ▸ hK.image_of_continuousOn (hcont.mono hKS))
  set α := sInf ((fun w => (w * a).arg) '' S)
  set β := sSup ((fun w => (w * a).arg) '' S)
  have hvI : (v * a).arg ∈ Icc α β := hIcc ▸ mem_image_of_mem _ hv
  have hwI : (w * a).arg ∈ Icc α β := hIcc ▸ mem_image_of_mem _ hw
  have hle : α ≤ β := hvI.1.trans hvI.2
  have hα : -Real.pi < α := by
    obtain ⟨z, -, hz⟩ := hIcc.symm ▸ left_mem_Icc.2 hle
    exact hz ▸ Complex.neg_pi_lt_arg _
  have hβ : β < Real.pi := by
    obtain ⟨z, hzS, hz⟩ := hIcc.symm ▸ right_mem_Icc.2 hle
    exact hz ▸ lt_of_le_of_ne (Complex.arg_le_pi _) (hpi z hzS)
  have hαβ : α < β := lt_of_le_of_ne hle fun h => by
    rw [h, Icc_self] at hvI hwI
    obtain ⟨t, ht, h1⟩ := hray v w (hS0 v hv) (hS0 w hw) (hvI.trans hwI.symm)
    exact hvw t ht h1
  rw [hIcc] at hmem
  -- turn the middle of the sector to the positive axis
  set γ := (α + β) / 2 with hγ
  set δ := (β - α) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < Real.pi := by linarith
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδ1
  refine ⟨a * Complex.exp (-γ * Complex.I), mul_ne_zero ha0 (Complex.exp_ne_zero _),
    Real.cos δ / Real.sin δ, fun z hz => ?_⟩
  have hz0 : 0 < ‖z * a‖ := norm_pos_iff.2 (mul_ne_zero hz ha0)
  have h1 : z * (a * Complex.exp (-γ * Complex.I)) =
      ‖z * a‖ * Complex.exp (((z * a).arg - γ : ℝ) * Complex.I) := by
    conv_lhs => rw [← mul_assoc, ← Complex.norm_mul_exp_arg_mul_I (z * a)]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h2 := Complex.arg_le_pi (z * a)
  have h3 := Complex.neg_pi_lt_arg (z * a)
  have h4 : (z * a).arg ∈ Icc α β ↔ |(z * a).arg - γ| ≤ δ := by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> linarith
  rw [hmem z hz, h4, abs_le_iff_cos_mul_le hδ0 hδ1 (abs_lt.2 ⟨by linarith, by linarith⟩), h1,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_pos hz0, ← mul_le_mul_iff_of_pos_right
      (div_pos hz0 hsin)]
  have h5 : Real.sin δ ≠ 0 := hsin.ne'
  constructor <;> intro h6 <;> field_simp at h6 ⊢ <;> linarith

/-- The map of the plane takes at each point the value of one of finitely many affine maps. -/
def IsPlaneSelection (f : ℂ → ℂ) : Prop :=
  ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), ∀ z, ∃ a ∈ A, f z = a z

theorem IsPlaneSelection.comp {f g : ℂ → ℂ} (hf : IsPlaneSelection f) (hg : IsPlaneSelection g) :
    IsPlaneSelection (f ∘ g) := by
  classical
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨Finset.image₂ AffineMap.comp A B, fun z => ?_⟩
  obtain ⟨b, hb, h1⟩ := hB z
  obtain ⟨a, ha, h2⟩ := hA (b z)
  exact ⟨_, Finset.mem_image₂_of_mem ha hb, (congrArg f h1).trans h2⟩

theorem isPlaneSelection_affine (a : ℂ →ᵃ[ℝ] ℂ) : IsPlaneSelection a :=
  ⟨{a}, fun _ => ⟨a, Finset.mem_singleton_self a, rfl⟩⟩

/-- The shear of the plane which opens or closes a sector about the positive axis. -/
def wedge (k : ℝ) : ℂ ≃ₜ ℂ where
  toFun w := w + (-k * |w.im| : ℝ)
  invFun w := w + (k * |w.im| : ℝ)
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := continuous_id.add
    (Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_im.abs))
  continuous_invFun := continuous_id.add
    (Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_im.abs))

theorem isPlaneSelection_shear (k : ℝ) : IsPlaneSelection fun w => w + (k * |w.im| : ℝ) := by
  classical
  let L (k : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
    (LinearMap.id + Complex.imLm.smulRight (k : ℂ)).toAffineMap
  have hL : ∀ k w, L k w = w + (k * w.im : ℝ) := fun k w => by simp [L, mul_comm]
  refine ⟨{L k, L (-k)}, fun w => ?_⟩
  rcases abs_choice w.im with h | h
  · exact ⟨L k, by simp, by simp only [hL, h]⟩
  · exact ⟨L (-k), by simp, by simp only [hL, h, mul_neg, neg_mul]⟩

/-- **Flattening a sector.**  A piecewise-linear homeomorphism of the plane carries a sector with
vertex `c` to a half plane. -/
theorem exists_flattening {S : Set ℂ} (c : ℂ)
    (hS : S = {0}ᶜ ∨ ∃ u : ℂ, u ≠ 0 ∧ ∃ k : ℝ, ∀ w, w ≠ 0 →
      (w ∈ S ↔ k * |(w * u).im| ≤ (w * u).re)) :
    ∃ G : ℂ ≃ₜ ℂ, IsPlaneSelection G ∧ IsPlaneSelection G.symm ∧
      ∀ᶠ z in 𝓝 c, z = c ∨ z - c ∈ S ↔ 0 ≤ (G z).re := by
  rcases hS with rfl | ⟨u, hu, k, h⟩
  · refine ⟨Homeomorph.addRight (1 - c), isPlaneSelection_affine
      (AffineMap.id ℝ ℂ + AffineMap.const ℝ ℂ (1 - c)), isPlaneSelection_affine
      (AffineMap.id ℝ ℂ + AffineMap.const ℝ ℂ (-(1 - c))), ?_⟩
    have h1 : ContinuousAt (fun z : ℂ => (z + (1 - c)).re) c := by fun_prop
    filter_upwards [h1.eventually (lt_mem_nhds (show (0 : ℝ) < (c + (1 - c)).re by simp))] with z hz
    refine iff_of_true ?_ hz.le
    by_cases h : z = c
    · exact .inl h
    · exact .inr (sub_ne_zero.2 h)
  · let G : ℂ ≃ₜ ℂ := (Homeomorph.subRight c).trans
      ((Homeomorph.mulRight₀ u hu).trans (wedge k))
    refine ⟨G, ?_, ?_, Eventually.of_forall fun z => ?_⟩
    · exact ((isPlaneSelection_shear (-k)).comp (isPlaneSelection_affine
        (LinearMap.mulRight ℝ u).toAffineMap)).comp (isPlaneSelection_affine
          (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ c))
    · exact (isPlaneSelection_affine (AffineMap.id ℝ ℂ + AffineMap.const ℝ ℂ c)).comp
        ((isPlaneSelection_affine (LinearMap.mulRight ℝ u⁻¹).toAffineMap).comp
          (isPlaneSelection_shear k))
    · have h1 : (G z).re = ((z - c) * u).re - k * |((z - c) * u).im| := by
        show ((z - c) * u + ((-k * |((z - c) * u).im| : ℝ) : ℂ)).re = _
        rw [Complex.add_re, Complex.ofReal_re, neg_mul, ← sub_eq_add_neg]
      rw [h1, sub_nonneg]
      by_cases hz : z = c
      · simp [hz]
      · rw [← h _ (sub_ne_zero.2 hz), or_iff_right hz]

end PL.PlaneSector
