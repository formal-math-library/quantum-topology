/-
Solutions for a large perturbation where they move slowly.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ConnectionEnergy
import Canon.Lemmas.SeibergWitten.LargeField.ThickEnergy

/-!
# The mass of slow solutions

We consider solutions of the Seiberg-Witten equations on the product of the line with a contact
three-manifold, for a large perturbation. Where the connection moves slowly and the energy of the
zeros is bounded above, the mass is bounded. So there the sum of the energy of the zeros and of that
of the connection is nearly constant.

## Main results

* `SeibergWitten.LargeField.exists_integral_le_of_slabEnergy_le`: the mass.
* `SeibergWitten.LargeField.exists_abs_slabEnergy_add_sub_le_add`: the energies.
* `SeibergWitten.LargeField.tendsto_integral_add_one`: integrals over intervals that move to an end.
-/

open EmbeddedContact Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) [MeasurableSpace Y] [BorelSpace Y]

include hdir hn hb in
/-- The integral of the curvature is bounded above where the connection moves slowly. -/
theorem exists_integral_starCurvature_le (hα : IsReebFrame o he α v) : ∃ C, 0 < C ∧ ∀ r, C ≤ r →
    ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ s,
      ∫ t in s..(s + 1), ∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
        MonopoleFloer.starCurvature he u (z t).1 y ∂frameVolume e ≤ C * (1 + ∫ t in s..(s + 1), ∫ y,
          ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 ∂frameVolume e) := by
  have hv := hα.contMDiff
  have hv1 := hα.dotProduct_self
  set l : Y → Fin 3 → ℝ := fun y k => α y fun _ => e k y
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l := contMDiff_pi_space.2 hα.contMDiff_apply
  obtain ⟨κ, hκ, h₁⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨k, hk, h₂⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  obtain ⟨L, hL, h₃⟩ := exists_norm_le_of_continuous fun _ : Unit =>
    imQCLM.continuous.comp hl.continuous
  obtain ⟨K, hK, h₄⟩ := exists_norm_le_of_continuous fun _ : Unit =>
    imQCLM.continuous.comp hb.continuous
  set C₀ := L * (K + 2 * k) + 1 * k / 2 + 72 * L ^ 2 * k / 1
  have hC₀ : 0 ≤ C₀ := by positivity
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨κ + k + L + (L + C₀ + k) * V, by positivity, fun r hr z B hz hB s => ?_⟩
  have hC : 0 ≤ (L + C₀ + k) * V := by positivity
  have hr0 : 0 < r := by linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  let FS : C(ℝ × Y, ℝ) := ⟨fun p => l p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2,
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (hl.continuous.comp continuous_snd)).mul
        (isSmoothFunctionFamily_starCurvature hdir ha k).continuous⟩
  let A : C(ℝ × Y, ℝ) := ⟨fun p => ‖imQ fun k => deriv (fun s => (z s).1 p.2 k) p.1‖ ^ 2,
    (imQCLM.continuous.comp (continuous_pi fun k => (ha.clm_comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) k)).deriv.continuous)).norm.pow 2⟩
  have h5 : slabIntegral he univ s (s + 1) FS ≤
      slabIntegral he univ s (s + 1) (L • A + (L + C₀ + k) • 1) := by
    refine slabIntegral_mono MeasurableSet.univ (by linarith) fun t _ y _ => ?_
    change l y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y ≤
      L * ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 + (L + C₀ + k) * 1
    have h6 := h₁ r hr0 z B hz hB t y
    have h7 : κ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    have h8 := h₂ r (by linarith) z B hz hB t y
    have h9 := div_two_mul_le_neg_dotProduct_add (hv1 y) (hn y) hr0 hk (by linarith) one_pos
      (hα.dotProduct_eq_one y).ge (h₃ () y) (h₄ () y)
      (abs_le_of_sq_le_sq' (by linarith) zero_le_two |>.2) h8 (hz.deriv_form t y)
    have h10 : 0 ≤ r * (1 - ‖alphaPath he u v z t y‖ ^ 2) + k := by
      have h11 := mul_nonneg hr0.le ((mul_nonneg_iff_right_nonneg_of_pos hk).1
        ((mul_nonneg hr0.le (sq_nonneg _)).trans h8))
      rwa [mul_add, mul_div_cancel₀ _ hr0.ne'] at h11
    set a := ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖
    change 1 / 2 * (r * (1 - ‖alphaPath he u v z t y‖ ^ 2)) ≤ _ + L * a + C₀ at h9
    have h11 : L * a ≤ L * (a ^ 2 + 1) := mul_le_mul_of_nonneg_left (by nlinarith) hL
    linarith
  rw [map_add, map_smul, map_smul, slabIntegral_one, add_sub_cancel_left, one_mul,
    slabIntegral_univ A, slabIntegral_univ FS, smul_eq_mul, smul_eq_mul] at h5
  have h6 : 0 ≤ ∫ t in s..(s + 1), ∫ y, A (t, y) ∂frameVolume e :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => integral_nonneg fun y => sq_nonneg _
  refine h5.trans ?_
  change _ ≤ _ * (1 + ∫ t in s..(s + 1), ∫ y, A (t, y) ∂frameVolume e)
  have h7 := mul_nonneg (by positivity : 0 ≤ κ + k + (L + C₀ + k) * V) h6
  linarith

variable [T2Space Y]

include hdir hn hb in
/-- **The mass is bounded** where the solution moves slowly and the energy of the zeros is bounded
above. -/
theorem exists_integral_le_of_slabEnergy_le
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0) (hα : IsReebFrame o he α v)
    (D Λ : ℝ) : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
      (∀ s, ∫ t in s..(s + 1), ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
        r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r) →
      ∀ τ, IsWindingForm he u v z τ → ∀ s, slabEnergy e α τ s ≤ Λ →
      ∫ t in s..(s + 1), ∫ y, ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 ∂frameVolume e ≤ 1 →
      ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_starCurvature_le (he := he) hdir hn hb hα
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_slabEnergy_add_le (he := he) hdir hn hb hα
  obtain ⟨C₃, hC₃, h₃⟩ := exists_neg_le_integral (he := he) hdir hn hb hα.contMDiff
    hα.dotProduct_self
  have hπ := Real.pi_pos
  set K := 4 * Real.pi * (|Λ| + C₂) + C₂ + 2 * C₁ + C₃ + 1
  obtain ⟨C, hC, h₄⟩ := exists_integral_le_of_energy (he := he) hdir hn hα.contMDiff
    hα.dotProduct_self hb hα.codifferential_eq_zero hb0 (contMDiff_pi_space.2 hα.contMDiff_apply)
    hα.dotProduct_eq_one D K
  refine ⟨C₁ + C₂ + C₃ + 33 * C, by positivity, fun r hr z B hz hB hD τ hτ s hs hs' => ?_⟩
  have h5 := h₁ r (by linarith) z B hz hB s
  have h6 := h₂ r (by linarith) z B hz hB τ hτ s
  have h7 := h₃ r (by linarith) z B hz hB s
  have h8 := h₄ r (by linarith) z B hz hB hD s
  set m := ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e
  set I := ∫ t in s..(s + 1), ∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
    MonopoleFloer.starCurvature he u (z t).1 y ∂frameVolume e
  let M : C(ℝ × Y, ℝ) := ⟨fun p => r * (1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2),
    continuous_const.mul (continuous_const.sub ((isSmoothFunctionFamily_alphaPath (he := he)
      (u := u) hdir hα.contMDiff hz.smooth).continuous.norm.pow 2))⟩
  have hM (s : ℝ) : ∫ t in s..(s + 1), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e =
      slabIntegral he univ s (s + 1) M := (slabIntegral_univ M).symm
  have hK : 0 ≤ 4 * Real.pi * (|Λ| + C₂) := by positivity
  have h9 : 1 ≤ √(K + m) := Real.one_le_sqrt.2 (by linarith)
  have h10 : |I| ≤ K * √(K + m) := by
    refine abs_le'.2 ⟨?_, ?_⟩
    · have h11 : C₁ * (1 + 1) ≤ K := by linarith
      exact (h5.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁.le)).trans
        (h11.trans (le_mul_of_one_le_right (by linarith) h9))
    · have h11 : √(C₂ + m) ≤ √(K + m) := Real.sqrt_le_sqrt (by linarith)
      have h12 : (4 * Real.pi)⁻¹ * -I ≤ (|Λ| + C₂) * √(K + m) := by
        have h13 := mul_le_mul_of_nonneg_left h11 hC₂.le
        have h14 := le_mul_of_one_le_right (abs_nonneg Λ) h9
        linarith [(abs_le.1 h6).1, le_abs_self Λ]
      rw [inv_mul_le_iff₀ (by positivity), ← mul_assoc] at h12
      exact h12.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  replace h8 := h8 h10
  have h11 : m = slabIntegral he univ (s - 1) (s - 1 + 1) M + slabIntegral he univ s (s + 1) M +
      slabIntegral he univ (s + 1) (s + 1 + 1) M := by
    rw [sub_add_cancel, slabIntegral_add_adjacent, slabIntegral_add_adjacent, slabIntegral_univ,
      add_assoc, one_add_one_eq_two]
    rfl
  have h12 := h8 (s - 1)
  have h13 := h8 s
  have h14 := h8 (s + 1)
  rw [hM, sub_sub_cancel_left, abs_neg, abs_one] at h12
  rw [hM, sub_self, abs_zero] at h13
  rw [hM, add_sub_cancel_left, abs_one] at h14
  linarith

include hdir hn hb in
/-- **The energy of the zeros and the connection** where the solution moves slowly. -/
theorem exists_abs_slabEnergy_add_sub_le_add
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0) (hα : IsReebFrame o he α v)
    (D Λ : ℝ) : ∃ c C : ℝ, 0 < C ∧ ∀ r, C ≤ r → ∀ z B, IsPath he u v b r z →
      (∀ t y, ‖(z t).2 y‖ ≤ B) →
      (∀ s, ∫ t in s..(s + 1), ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
        r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r) →
      ∀ τ, IsWindingForm he u v z τ → ∀ s, slabEnergy e α τ s ≤ Λ →
      ∫ t in s..(s + 1), ∫ y, ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 ∂frameVolume e ≤ 1 →
      |slabEnergy e α τ s + (4 * Real.pi)⁻¹ *
          (∫ t in s..(s + 1), ∫ y, (z t).1 y ⬝ᵥ v y ∂frameVolume e) - c| ≤
        C / √r + C * ∫ t in s..(s + 1), ∫ y, ‖deriv (fun s => (z s).2 y) t‖ ∂frameVolume e := by
  obtain ⟨c, C₁, hC₁, h₁⟩ := exists_abs_slabEnergy_add_sub_le (he := he) hdir hn hb hα
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_le_of_slabEnergy_le (he := he) hdir hn hb hb0 hα D Λ
  refine ⟨c, C₁ + C₂ + C₁ * (C₁ + C₂), by positivity, fun r hr z B hz hB hD τ hτ s hs hs' => ?_⟩
  have hC : 0 ≤ C₁ * (C₁ + C₂) := by positivity
  have h3 := h₂ r (by linarith) z B hz hB hD τ hτ s hs hs'
  have h4 : 0 ≤ ∫ t in s..(s + 1), ∫ y, ‖deriv (fun s => (z s).2 y) t‖ ∂frameVolume e :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => integral_nonneg fun y => norm_nonneg _
  refine (h₁ r (by linarith) z B hz hB τ hτ s).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_right (by linarith) h4))
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg r)
  linarith [mul_le_mul_of_nonneg_left (add_le_add_right h3 C₁) hC₁.le]

/-- The integrals over windows that move to an end tend to zero. -/
theorem tendsto_integral_add_one {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {E : ℝ}
    (h : ∀ a b, a ≤ b → ∫ t in a..b, f t ≤ E) :
    Tendsto (fun s => ∫ t in s..(s + 1), f t) atBot (𝓝 0) ∧
      Tendsto (fun s => ∫ t in s..(s + 1), f t) atTop (𝓝 0) := by
  have h1 (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have h2 (a b : ℝ) : ∫ t in a..b, f t = (∫ t in 0..b, f t) - ∫ t in 0..a, f t :=
    (intervalIntegral.integral_interval_sub_left (h1 _ _) (h1 _ _)).symm
  have h3 {a b : ℝ} (hab : a ≤ b) : 0 ≤ ∫ t in a..b, f t :=
    intervalIntegral.integral_nonneg hab fun t _ => hf0 t
  have hmono : Monotone fun s => ∫ t in 0..s, f t := fun a b hab => sub_nonneg.1
    ((h3 hab).trans_eq (h2 a b))
  have hE : 0 ≤ E := (h3 le_rfl).trans (h 0 0 le_rfl)
  have ha : BddAbove (range fun s => ∫ t in 0..s, f t) := ⟨E, forall_mem_range.2 fun s => by
    rcases le_total 0 s with h4 | h4
    · exact h 0 s h4
    · rw [intervalIntegral.integral_symm]
      linarith [h3 h4]⟩
  have hb : BddBelow (range fun s => ∫ t in 0..s, f t) := ⟨-E, forall_mem_range.2 fun s => by
    rcases le_total 0 s with h4 | h4
    · linarith [h3 h4]
    · rw [intervalIntegral.integral_symm]
      linarith [h s 0 h4]⟩
  rw [funext fun s => h2 s (s + 1)]
  constructor
  · have h4 := tendsto_atBot_ciInf hmono hb
    simpa using (h4.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)).sub h4
  · have h4 := tendsto_atTop_ciSup hmono ha
    simpa using (h4.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub h4

end SeibergWitten.LargeField
