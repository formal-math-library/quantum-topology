/-
The energy of the zeros of a solution with a large perturbation.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.SeibergWitten.LargeField.Bounds
import Canon.Lemmas.SeibergWitten.LargeField.SlabDerivative
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.LargeField.WindingSlice
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# The energy of the zeros

Let `(a, φ)` be a solution on the cylinder over a contact manifold, whose perturbation is a large
multiple `r` of the Reeb field. The mass is the integral of `r (1 - |α|²)`. The zeros of the part
`α` of `φ` have an energy, the integral of the contact form over the slices of their two-form. It is
a multiple of the integral of the curvature against the contact form, up to the root of the mass:
the integral of the derivative of the phase of `α` along the Reeb field is at most that of the
gradient of `φ`.

## Main results

* `SeibergWitten.LargeField.exists_integral_gradientNorm_sq_add_le`,
  `SeibergWitten.LargeField.exists_integral_one_add_gradientNorm_le`: integrals of the gradient.
* `SeibergWitten.LargeField.exists_slabEnergy_eq`,
  `SeibergWitten.LargeField.exists_abs_slabEnergy_add_le`: the energy of the zeros.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

open VortexSurface (IsReebFrame)

/-- The cut-off inverse of the square times the number is bounded. -/
theorem cutInverse_sq_mul_le {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ cutInverse (x ^ 2) ∧ cutInverse (x ^ 2) * x ≤ 2 := by
  have h0 : 0 ≤ cutInverse (x ^ 2) :=
    div_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg x)
  refine ⟨h0, ?_⟩
  rcases le_or_gt x (1 / 2) with h | h
  · have h1 : x ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hx h 2
    rw [cutInverse, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div, zero_mul]
    exact zero_le_two
  · have h1 := mul_cutInverse (x ^ 2)
    have h2 := Real.smoothTransition.le_one (8 * x ^ 2 - 5)
    have h3 := mul_nonneg h0 hx
    by_contra! h4
    have h5 : 2 * (1 / 2) < cutInverse (x ^ 2) * x * x :=
      mul_lt_mul'' h4 h zero_le_two (by norm_num)
    have h6 : cutInverse (x ^ 2) * x * x = x ^ 2 * cutInverse (x ^ 2) := by ring
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hn in
/-- The derivative of the phase is bounded by the gradient. -/
theorem abs_phaseForm_le (t : ℝ) (y : Y) (k : Fin 3) : |phaseForm he u v z t y k| ≤
    2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y := by
  set α := alphaPath he u v z
  obtain ⟨h1, h2⟩ := cutInverse_sq_mul_le (norm_nonneg (α t y))
  have h3 : |phaseDeriv he u (fun t => (z t).1) α (some k) t y| ≤
      gradientNorm he u (fun t => (z t).1) α t y * ‖α t y‖ := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_mul, norm_imQ (hn y), mul_one]
    exact norm_covariantPath_le (some k) t y
  rw [phaseForm, abs_mul, abs_of_nonneg h1]
  refine (mul_le_mul_of_nonneg_left h3 h1).trans ?_
  rw [mul_left_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (gradientNorm_nonneg t y)

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir hn hv hv1 hb in
/-- **The integral of the square of the gradient of the spinor** is bounded by the mass. -/
theorem exists_integral_gradientNorm_sq_add_le : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ s, ∫ t in s..(s + 1), ∫ y,
      (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
        r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e ≤
      C * (C + ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2)
        ∂frameVolume e) := by
  obtain ⟨κ, hκ, h₁⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨χ, hχ, hχc, hχS, hχ0, hχ1, hχ2⟩ := exists_timeCutOff (by norm_num : (1 / 2 : ℝ) < 3 / 2)
    (by norm_num)
  obtain ⟨K, hK⟩ := exists_isCutOff_mul (he := he) (ζ := fun _ _ => 1) hχ hχc hχ0 contMDiff_const
    (fun _ _ => zero_le_one) 0 0 (3 / 2) univ
  have hη := hK 0 (by simpa using hχS) 0 (by simp) (subset_univ _)
  simp only [add_zero, mul_one] at hη
  obtain ⟨C₀, hC₀, h₂⟩ := exists_integral_sq_mul_gradientNorm_sq_le (he := he) (U := univ) hdir hn
    hv (fun y _ => hv1 y) hb (by norm_num : (0 : ℝ) < 3 / 2) isOpen_univ K
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hκV : 0 ≤ 6 * κ * V := by positivity
  refine ⟨1 + C₀ + κ + 6 * κ * V, by positivity, fun r hr z B hz hB s => ?_⟩
  have hr0 : 0 < r := by linarith
  have hκr : |κ| ≤ r := by
    rw [abs_of_pos hκ]
    linarith
  have hφ := h₁ r (by linarith) z B hz hB
  set m := ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e
  set g := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2)
  have hα := (isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz.smooth).continuous
  let G₂ : C(ℝ × Y, ℝ) := ⟨fun p => g p.1 p.2 ^ 2,
    (isSmoothFunctionFamily_gradientNorm_sq (a := fun t => (z t).1) (f := fun t => (z t).2) hdir
      hz.smooth.1 hz.smooth.2).continuous⟩
  let M : C(ℝ × Y, ℝ) := ⟨fun p => r * (1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2),
    continuous_const.mul (continuous_const.sub (hα.norm.pow 2))⟩
  let M' : C(ℝ × Y, ℝ) := ⟨fun p => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|,
    continuous_const.mul (continuous_const.sub (hα.norm.pow 2)).abs⟩
  have hM' (p : ℝ × Y) : 0 ≤ M' p := mul_nonneg hr0.le (abs_nonneg _)
  have h3 := h₂ _ hη r hr0.le _ _ (isPathOn_comp_add_half (U := univ) (s := s)
    (fun t y _ => hz.isPathAt t y) (fun t y _ => by
      have h2 := (norm_sq_le_and_mul_one_sub_norm_sq (hv1 y) (hn y) hr0 hκr (hφ t y)).1
      exact abs_le_of_sq_le_sq' (by linarith) zero_le_two |>.2) (div_mul_cancel₀ _ hr0.ne').ge)
  have i1 : slabIntegral he univ s (s + 1) G₂ ≤ _ :=
    slabIntegral_le_integral_mul (hχ.continuous.pow 2) (fun t => sq_nonneg _)
      (fun t ht => (congrArg (· ^ 2) (hχ2 t ht)).trans (one_pow 2)) MeasurableSet.univ
      (fun t y _ => sq_nonneg (g t y)) s
  have i2 : ∫ t in (-(3 / 2))..(3 / 2), ∫ y in univ, χ t ^ 2 * M' (t + (s + 1 / 2), y)
      ∂frameVolume e ≤ slabIntegral he univ (s - 1) (s + 2) M' :=
    integral_mul_le_slabIntegral (hχ.continuous.pow 2) (fun t => pow_le_one₀ (hχ0 t) (hχ1 t))
      MeasurableSet.univ (fun t y _ => hM' (t, y)) s
  have i3 : slabIntegral he univ (s - 1) (s + 2) M' ≤
      slabIntegral he univ (s - 1) (s + 2) (M + (2 * |κ|) • 1) :=
    slabIntegral_mono MeasurableSet.univ (by linarith) fun t _ y _ =>
      (mul_abs_one_sub_norm_sq_le (hv1 y) (hn y) hr0 hκr (hφ t y)).trans_eq
        (congrArg _ (mul_one (2 * |κ|)).symm)
  have i4 : slabIntegral he univ s (s + 1) M' ≤ slabIntegral he univ (s - 1) (s + 2) M' :=
    slabIntegral_le_of_subset MeasurableSet.univ (by linarith) (by linarith) (by linarith)
      fun t _ y _ => hM' (t, y)
  have i5 : 0 ≤ slabIntegral he univ s (s + 1) M' :=
    slabIntegral_nonneg MeasurableSet.univ (by linarith) fun t _ y _ => hM' (t, y)
  have h4 (t : ℝ) (y : Y) : gradientNorm he u (fun t => (z (t + (s + 1 / 2))).1)
      (fun t => (z (t + (s + 1 / 2))).2) t y = g (t + (s + 1 / 2)) y :=
    gradientNorm_comp_add_const (fun t => (z t).1) (fun t => (z t).2) _ t y
  simp only [h4] at h3
  have i6 := (i1.trans h3).trans (mul_le_mul_of_nonneg_left (add_le_add_right i2 1) hC₀.le)
  rw [map_add, map_smul, slabIntegral_one, smul_eq_mul, slabIntegral_univ M, abs_of_pos hκ] at i3
  change _ ≤ m + _ * (_ * V) at i3
  refine (slabIntegral_univ (he := he) (G₂ + M')).symm.trans_le ?_
  rw [map_add]
  calc _ ≤ (1 + C₀) * (1 + slabIntegral he univ (s - 1) (s + 2) M') := by linarith
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

include hdir hn hv hv1 hb in
/-- **The integral of the gradient of the spinor** is bounded by the root of the mass. -/
theorem exists_integral_one_add_gradientNorm_le : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ s, ∫ t in s..(s + 1), ∫ y,
      (1 + gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) ∂frameVolume e ≤
      C * √(C + ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2)
        ∂frameVolume e) := by
  obtain ⟨C, hC, h₁⟩ := exists_integral_gradientNorm_sq_add_le (he := he) hdir hn hv hv1 hb
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨1 + C + 2 * V, by positivity, fun r hr z B hz hB s => ?_⟩
  have h4 := h₁ r (by linarith) z B hz hB s
  set m := ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e
  set g := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2)
  have hg : Continuous fun p : ℝ × Y => g p.1 p.2 ^ 2 :=
    (isSmoothFunctionFamily_gradientNorm_sq (a := fun t => (z t).1) (f := fun t => (z t).2) hdir
      hz.smooth.1 hz.smooth.2).continuous
  have hα := (isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz.smooth).continuous
  let G : C(ℝ × Y, ℝ) :=
    ⟨fun p => g p.1 p.2, hg.sqrt.congr fun p => Real.sqrt_sq (gradientNorm_nonneg _ _)⟩
  let G₂ : C(ℝ × Y, ℝ) := ⟨fun p => g p.1 p.2 ^ 2 + r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|,
    hg.add (continuous_const.mul (continuous_const.sub (hα.norm.pow 2)).abs)⟩
  have hG₂ (t : ℝ) (y : Y) : g t y ^ 2 ≤ G₂ (t, y) :=
    le_add_of_nonneg_right (mul_nonneg (by linarith) (abs_nonneg _))
  replace h4 : slabIntegral he univ s (s + 1) G₂ ≤ C * (C + m) :=
    (slabIntegral_univ (he := he) G₂).trans_le h4
  have h5 : 0 ≤ C + m := nonneg_of_mul_nonneg_right ((slabIntegral_nonneg MeasurableSet.univ
    (by linarith) fun t _ y _ => (sq_nonneg _).trans (hG₂ t y)).trans h4) hC
  refine (slabIntegral_univ (he := he) (1 + G)).symm.trans_le ?_
  have hc := Real.sq_sqrt (by linarith : 0 ≤ 1 + C + 2 * V + m)
  have hc1 : 1 ≤ √(1 + C + 2 * V + m) := Real.one_le_sqrt.2 (by linarith)
  set c := √(1 + C + 2 * V + m)
  have h6 : slabIntegral he univ s (s + 1) ((2 * c) • G) ≤
      slabIntegral he univ s (s + 1) (G₂ + (c ^ 2) • 1) := by
    refine slabIntegral_mono MeasurableSet.univ (by linarith) fun t _ y _ => ?_
    change 2 * c * g t y ≤ G₂ (t, y) + c ^ 2 * 1
    linarith [sq_nonneg (g t y - c), hG₂ t y]
  rw [map_smul, map_add, map_smul, slabIntegral_one, smul_eq_mul, smul_eq_mul, add_sub_cancel_left,
    one_mul] at h6
  have h7 : C * (C + m) ≤ C * c ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hC.le
  have h8 : V * (c * 1) ≤ V * (c * c) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 (by linarith)) hV
  rw [map_add, slabIntegral_one, add_sub_cancel_left, one_mul]
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < c)
  have h9 : 0 ≤ (2 + C) * c ^ 2 := by positivity
  have h10 : 0 ≤ V * c ^ 2 := by positivity
  linarith

variable {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

include hdir hn in
/-- **The energy of the zeros**, in terms of the curvature and the phase of the part `α`. -/
theorem exists_slabEnergy_eq (hα : IsReebFrame o he α v) : ∃ c, ∀ z,
    MonopoleFloer.IsSmoothFamily z → ∀ τ, IsWindingForm he u v z τ → ∀ s, slabEnergy e α τ s =
      (4 * Real.pi)⁻¹ * (c - (∫ t in s..(s + 1), ∫ y,
        (fun k => α y fun _ => e k y) ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y
          ∂frameVolume e) +
        2 * ∫ t in s..(s + 1), ∫ y, phaseForm he u v z t y ⬝ᵥ v y ∂frameVolume e) := by
  have hv := hα.contMDiff
  set l : Y → Fin 3 → ℝ := fun y k => α y fun _ => e k y
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l := contMDiff_pi_space.2 hα.contMDiff_apply
  obtain ⟨B, hB, h₀⟩ := exists_four_pi_mul_apply_eq (he := he) (u := u) hdir hn hv
    hα.dotProduct_self
  refine ⟨∫ y, l y ⬝ᵥ B y ∂frameVolume e, fun z hz τ hτ s => ?_⟩
  have hθ := isSmoothFunctionFamily_phaseForm (he := he) (u := u) hdir hv hz
  set θ := phaseForm he u v z
  have hl' (k : Fin 3) : Continuous fun p : ℝ × Y => l p.2 k :=
    (continuous_apply k).comp (hl.continuous.comp continuous_snd)
  let FB : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, l p.2 k * B p.2 k, continuous_finsetSum _ fun k _ =>
    (hl' k).mul ((continuous_apply k).comp (hB.continuous.comp continuous_snd))⟩
  let FS : C(ℝ × Y, ℝ) := ⟨fun p => l p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2,
    continuous_finsetSum _ fun k _ => (hl' k).mul (isSmoothFunctionFamily_starCurvature
      (a := fun t => (z t).1) hdir hz.1 k).continuous⟩
  let FC : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, l p.2 k * frameCurl he (fun k y => θ p.1 y k) k p.2,
    continuous_finsetSum _ fun k _ => (hl' k).mul
      ((continuous_apply k).comp (isSmoothFunctionFamily_frameCurl hθ).continuous)⟩
  have h1 : slabEnergy e α τ s =
      slabIntegral he univ s (s + 1) ((4 * Real.pi)⁻¹ • (FB - FS + (2 : ℝ) • FC)) := by
    rw [slabIntegral_univ]
    refine intervalIntegral.integral_congr fun t _ => integral_congr_ae (.of_forall fun y => ?_)
    have h2 (k : Fin 3) := (eq_inv_mul_iff_mul_eq₀ (by positivity)).2 (h₀ z hz τ hτ t y k)
    change ∑ k, l y k * τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)] = (4 * Real.pi)⁻¹ *
      (∑ k, l y k * B y k - ∑ k, l y k * MonopoleFloer.starCurvature he u (z t).1 y k +
        2 * ∑ k, l y k * frameCurl he (fun k y => θ t y k) k y)
    simp only [h2, Fin.sum_univ_three]
    ring
  have h2 : slabIntegral he univ s (s + 1) FC =
      ∫ t in s..(s + 1), ∫ y, θ t y ⬝ᵥ v y ∂frameVolume e := by
    rw [slabIntegral_univ]
    refine intervalIntegral.integral_congr fun t _ =>
      (FrameHodge.integral_sum_mul_frameCurl_comm he hl (hθ.contMDiff t)).trans
        (integral_congr_ae (.of_forall fun y => ?_))
    exact Finset.sum_congr rfl fun k _ => congrArg _ (hα.frameCurl_eq k y)
  have h3 : slabIntegral he univ s (s + 1) FB = ∫ y, l y ⬝ᵥ B y ∂frameVolume e := by
    rw [slabIntegral_univ]
    change ∫ _ in s..(s + 1), ∫ y, l y ⬝ᵥ B y ∂frameVolume e = _
    simp
  rw [h1, map_smul, map_add, map_sub, map_smul, h2, h3, slabIntegral_univ FS]
  rfl

include hdir hn hb in
/-- **The energy of the zeros** is the integral of the curvature, up to the root of the mass. -/
theorem exists_abs_slabEnergy_add_le (hα : IsReebFrame o he α v) : ∃ C, 0 < C ∧ ∀ r, C ≤ r →
    ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ τ, IsWindingForm he u v z τ → ∀ s,
      |slabEnergy e α τ s + (4 * Real.pi)⁻¹ * ∫ t in s..(s + 1), ∫ y,
        (fun k => α y fun _ => e k y) ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y
          ∂frameVolume e| ≤
      C * √(C + ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2)
        ∂frameVolume e) := by
  have hv := hα.contMDiff
  have hv1 := hα.dotProduct_self
  obtain ⟨c, h₀⟩ := exists_slabEnergy_eq (he := he) (u := u) hdir hn hα
  obtain ⟨κ, hκ, h₁⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨C, hC, h₂⟩ := exists_integral_one_add_gradientNorm_le (he := he) hdir hn hv hv1 hb
  obtain ⟨C', hC', h₃⟩ := exists_integral_gradientNorm_sq_add_le (he := he) hdir hn hv hv1 hb
  obtain ⟨P, hP, h₄⟩ := exists_gradientNorm_parts_le (W := ℝ) (he := fun _ => he) (u := fun _ => u)
    (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1)
  refine ⟨1 + κ + C + C' + (|c| + 12 * (1 + 2 * P) * C), by positivity,
    fun r hr z B hz hB τ hτ s => ?_⟩
  have hcP : 0 ≤ |c| + 12 * (1 + 2 * P) * C := by positivity
  have hr0 : 0 < r := by linarith
  have hθ := isSmoothFunctionFamily_phaseForm (he := he) (u := u) hdir hv hz.smooth
  have h5 (t : ℝ) (y : Y) (k : Fin 3) := abs_phaseForm_le (he := he) (v := v) (z := z) hn t y k
  have hg := isSmoothFunctionFamily_gradientNorm_sq (a := fun t => (z t).1)
    (f := fun t => (z t).2) hdir hz.smooth.1 hz.smooth.2
  have h6 := h₂ r (by linarith) z B hz hB s
  have h7 := h₃ r (by linarith) z B hz hB s
  set g := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2)
  set θ := phaseForm he u v z
  set m := ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e
  let FG : C(ℝ × Y, ℝ) := ⟨fun p => θ p.1 p.2 ⬝ᵥ v p.2, continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp hθ.continuous).mul
      ((continuous_apply k).comp (hv.continuous.comp continuous_snd))⟩
  let G : C(ℝ × Y, ℝ) := ⟨fun p => 1 + g p.1 p.2, continuous_const.add
    (hg.continuous.sqrt.congr fun p => Real.sqrt_sq (gradientNorm_nonneg _ _))⟩
  have hm : 0 ≤ C' + m := nonneg_of_mul_nonneg_right ((intervalIntegral.integral_nonneg
    (by linarith) fun t _ => integral_nonneg fun y => add_nonneg (sq_nonneg (g t y))
      (mul_nonneg hr0.le (abs_nonneg _))).trans h7) hC'
  have h8 : |slabIntegral he univ s (s + 1) FG| ≤
      slabIntegral he univ s (s + 1) ((6 * (1 + 2 * P)) • G) := by
    refine abs_slabIntegral_le MeasurableSet.univ (by linarith) fun t _ y _ => ?_
    change |∑ k, θ t y k * v y k| ≤ 6 * (1 + 2 * P) * (1 + g t y)
    have h9 : ‖(z t).2 y‖ ≤ 2 := by
      have h10 := h₁ r hr0 z B hz hB t y
      have h11 : κ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
      exact abs_le_of_sq_le_sq' (by linarith) zero_le_two |>.2
    have h10 : |∑ k, θ t y k * v y k| ≤ 3 * (2 * (g t y + P * 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
        (2 * (g t y + P * 2)) fun k _ => ?_).trans_eq (by simp))
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_apply_le_one (hv1 y) k)).trans ((h5 t y
        k).trans (mul_le_mul_of_nonneg_left ((h₄ 0 rfl z hz.smooth t y).1.trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left h9 hP))) zero_le_two))
    have h11 : 0 ≤ P * g t y := mul_nonneg hP (gradientNorm_nonneg t y)
    linarith
  rw [map_smul, slabIntegral_univ G, slabIntegral_univ FG, smul_eq_mul] at h8
  have h9 : |(4 * Real.pi)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  rw [h₀ z hz.smooth τ hτ, ← mul_add, abs_mul, show ∀ x y w : ℝ, x - y + w + y = x + w by
    intros; ring]
  refine (mul_le_of_le_one_left (abs_nonneg _) h9).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_two]
  set S := √(1 + κ + C + C' + (|c| + 12 * (1 + 2 * P) * C) + m)
  have h10 : 1 ≤ S := Real.one_le_sqrt.2 (by linarith)
  have h11 : √(C + m) ≤ S := Real.sqrt_le_sqrt (by linarith)
  calc _ ≤ |c| * S + 2 * (6 * (1 + 2 * P) * (C * S)) := add_le_add
        (le_mul_of_one_le_right (abs_nonneg c) h10) (mul_le_mul_of_nonneg_left (h8.trans
          (mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h11 hC.le))
            (by positivity))) zero_le_two)
    _ = (|c| + 12 * (1 + 2 * P) * C) * S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end SeibergWitten.LargeField
