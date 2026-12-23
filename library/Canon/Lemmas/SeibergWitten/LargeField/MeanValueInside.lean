/-
The mean value inequality inside an open set of a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.CylinderCurvature
import Canon.Lemmas.SeibergWitten.LargeField.InteriorMaximum
import Canon.Lemmas.SeibergWitten.LargeField.MeanValueFamily
import Canon.Lemmas.SeibergWitten.LargeField.SlabIntegral

/-!
# The mean value inequality inside an open set

Let `U` be an open set of a closed three-manifold `Y`. A bounded function on `ℝ × Y` that is not
negative and whose Laplacian is bounded below over `ℝ × U` is bounded over `ℝ × A` by its means, for
each compact subset `A` of `U`. The constant does not depend on the function.

## Main results

* `SeibergWitten.LargeField.exists_le_of_le_metricLaplacian_inside`: the inequality.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- A smooth step with bounded derivatives. -/
theorem exists_step : ∃ (η : ℝ → ℝ) (k : ℝ), 0 ≤ k ∧ ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
    (∀ x, 1 ≤ x → η x = 1) ∧ (∀ x, η x ≠ 0 → 1 / 2 ≤ x) ∧
    ∀ x, |deriv η x| ≤ k ∧ |deriv (deriv η) x| ≤ k := by
  set η : ℝ → ℝ := fun x => Real.smoothTransition (2 * x - 1)
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hη1 (x : ℝ) (hx : 1 ≤ x) : η x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hη0 (x : ℝ) (hx : x ≤ 1 / 2) : η x = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hd (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : deriv η =ᶠ[𝓝 x] fun _ => 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · filter_upwards [Iio_mem_nhds hx] with y hy
      have h : η =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hy] with w hw using hη0 w (by linarith [mem_Iio.1 hw])
      rw [h.deriv_eq, deriv_const]
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      have h : η =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hy] with w hw using hη1 w (mem_Ioi.1 hw).le
      rw [h.deriv_eq, deriv_const]
  have h1 : ContDiff ℝ ∞ (deriv η) := hη.iterate_deriv 1
  have h2 : ContDiff ℝ ∞ (deriv (deriv η)) := hη.iterate_deriv 2
  obtain ⟨k, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (h1.continuous.prodMk h2.continuous).continuousOn
  refine ⟨η, |k|, abs_nonneg k, hη, fun x => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, hη1, fun x hx => ?_, fun x => ?_⟩
  · exact not_lt.1 fun h => hx (hη0 x h.le)
  · by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have h3 := (hk x hx).trans (le_abs_self k)
      exact ⟨(norm_fst_le _).trans h3, (norm_snd_le _).trans h3⟩
    · rw [(hd x hx).deriv_eq, (hd x hx).self_of_nhds, deriv_const, abs_zero]
      exact ⟨abs_nonneg k, abs_nonneg k⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- **The mean value inequality inside an open set.** -/
theorem exists_le_of_le_metricLaplacian_inside {U A : Set Y} (hU : IsOpen U) (hA : IsCompact A)
    (hAU : A ⊆ U) : ∃ C, 0 < C ∧ ∀ h : ℝ → Y → ℝ, IsSmoothFunctionFamily h → (∀ t y, 0 ≤ h t y) →
      (∃ S, ∀ t y, h t y ≤ S) → ∀ B E : ℝ, 0 ≤ B →
      (∀ t, ∀ y ∈ U, -B ≤ metricLaplacian he h t y) →
      (∀ s, ∫ t in s..(s + 1), ∫ y, h t y ∂frameVolume e ≤ E) →
      ∀ t, ∀ y ∈ A, h t y ≤ C * (E + B) := by
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := exists_hasMeanValue (W := ℝ) (fun _ => he) (isFrameFamily_const he)
    isCompact_singleton 0 0
  replace H := H 0 rfl
  obtain ⟨ψ', hψ's, hψ'01, hψ'1, L, -, hLU, hψ'0⟩ := exists_cutoff (Y := Y) (O := univ ×ˢ U)
    (A := {(0 : ℝ)} ×ˢ A) (isOpen_univ.prod hU) (isCompact_singleton.prod hA)
    (prod_mono (subset_univ _) hAU)
  obtain ⟨η, k, hk, hη, hη01, hη1, hη0, hηk⟩ := exists_step
  set ψ : ℝ → Y → ℝ := fun _ => ψ' 0
  have hψ : IsSmoothFunctionFamily ψ := isSmoothFunctionFamily_const (hψ's.contMDiff 0)
  have hψ01 (y : Y) : ψ' 0 y ∈ Icc 0 1 := hψ'01 0 y
  have hψU (y : Y) (hy : ψ' 0 y ≠ 0) : y ∈ U :=
    (hLU (by_contra fun h => hy (hψ'0 (0, y) h))).2
  obtain ⟨P, hP, hψP⟩ : ∃ P, 0 ≤ P ∧ ∀ t y, (∀ i, |pathDeriv e i ψ t y| ≤ P) ∧
      |metricLaplacian he ψ t y| ≤ P := by
    obtain ⟨P, hP, h⟩ := exists_norm_le_of_continuous fun i =>
      ((hψ.pathDeriv he i).contMDiff 0).continuous
    obtain ⟨Q, hQ, h'⟩ := exists_norm_le_of_continuous fun _ : Unit =>
      (continuous_metricLaplacian he hψ).comp (Continuous.prodMk_right (0 : ℝ))
    have h1 (i : Option (Fin 3)) (t : ℝ) (y : Y) :
        pathDeriv e i ψ t y = pathDeriv e i ψ 0 y := by
      cases i with
      | none => exact (deriv_const _ _).trans (deriv_const _ _).symm
      | some i => rfl
    have h2 (t : ℝ) (y : Y) : metricLaplacian he ψ t y = metricLaplacian he ψ 0 y := by
      simp only [metricLaplacian, ψ, pathLaplacian_const]
    refine ⟨P + Q, by positivity, fun t y => ⟨fun i => ?_, ?_⟩⟩
    · rw [h1]
      exact (h i y).trans (by linarith)
    · rw [h2]
      exact (h' () y).trans (by linarith)
  set l := 1 + k * P + 4 * k * P ^ 2
  have hl : 1 ≤ l := by
    have : 0 ≤ k * P + 4 * k * P ^ 2 := by positivity
    simp only [l]
    linarith
  set ε := min (min ρ₀ (1 / 2)) (1 / (128 * C * l + l))
  have hε : 0 < ε := by positivity
  set c := 2 * C * (ε ^ 4)⁻¹ + 2 * C
  refine ⟨2 * c, by positivity, fun h hh h0 ⟨S, hS⟩ B E hB hL hE t₀ y₀ hy₀ => ?_⟩
  set M := {M : ℝ | 0 ≤ M ∧ ∀ t y, ψ' 0 y ^ 4 * h t y ≤ M}
  have hM : M.Nonempty := ⟨|S|, abs_nonneg S, fun t y => by
    calc ψ' 0 y ^ 4 * h t y ≤ 1 * h t y := by
          gcongr
          · exact h0 t y
          · exact pow_le_one₀ (hψ01 y).1 (hψ01 y).2
      _ ≤ |S| := by linarith [hS t y, le_abs_self S]⟩
  have hE0 : 0 ≤ E := (intervalIntegral.integral_nonneg (by linarith) fun t _ =>
    integral_nonneg (h0 t)).trans (hE 0)
  have key (m : ℝ) (hm : m ∈ M) : m / 2 + c * (E + B) ∈ M := by
    have hm0 := hm.1
    refine ⟨by positivity, fun t y => ?_⟩
    rcases (hψ01 y).1.eq_or_lt with h1 | h1
    · rw [← h1]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    set σ := ψ' 0 y
    have hσ1 : σ ≤ 1 := (hψ01 y).2
    set ζ : ℝ → Y → ℝ := fun t x => η (σ⁻¹ * ψ t x)
    have hσψ : IsSmoothFunctionFamily fun t x => σ⁻¹ * ψ t x := hψ.const_smul σ⁻¹
    have hζ : IsSmoothFunctionFamily ζ := hη.contMDiff.comp hσψ
    have ha : 1 ≤ σ⁻¹ := (one_le_inv₀ h1).2 hσ1
    have hζL (t : ℝ) (x : Y) : (∀ i, |pathDeriv e i ζ t x| ≤ l * σ⁻¹) ∧
        |metricLaplacian he ζ t x| ≤ (l * σ⁻¹) ^ 2 := by
      obtain ⟨h2, h3⟩ := hψP t x
      obtain ⟨h4, h5⟩ := hηk (σ⁻¹ * ψ t x)
      have h6 (i : Option (Fin 3)) : pathDeriv e i (fun t x => σ⁻¹ * ψ t x) t x =
          σ⁻¹ * pathDeriv e i ψ t x := congrFun (congrFun (pathDeriv_const_mul σ⁻¹ hψ i) t) x
      constructor
      · intro i
        have h7 : pathDeriv e i ζ t x = deriv η (σ⁻¹ * ψ t x) * (σ⁻¹ * pathDeriv e i ψ t x) :=
          (congrFun (congrFun (pathDeriv_comp hη hσψ i) t) x).trans (by rw [h6])
        rw [h7, abs_mul, abs_mul, abs_of_pos (inv_pos.2 h1)]
        calc |deriv η (σ⁻¹ * ψ t x)| * (σ⁻¹ * |pathDeriv e i ψ t x|) ≤ k * (σ⁻¹ * P) := by
              gcongr
              exact h2 i
          _ = k * P * σ⁻¹ := by ring
          _ ≤ l * σ⁻¹ := by
              gcongr
              linarith [mul_nonneg hk (sq_nonneg P)]
      · have h7 := metricLaplacian_comp he hη hσψ t x
        simp only [h6, metricLaplacian_const_mul he hψ] at h7
        have h8 : ∑ i, (σ⁻¹ * pathDeriv e i ψ t x) ^ 2 ≤ 4 * (σ⁻¹ * P) ^ 2 := by
          refine (Finset.sum_le_card_nsmul _ _ ((σ⁻¹ * P) ^ 2) fun i _ => ?_).trans_eq (by simp)
          rw [← sq_abs, abs_mul, abs_of_pos (inv_pos.2 h1)]
          gcongr
          exact h2 i
        have h9 : 0 ≤ ∑ i, (σ⁻¹ * pathDeriv e i ψ t x) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        refine (congrArg abs h7).trans_le ((abs_add_le _ _).trans ?_)
        rw [abs_mul, abs_mul σ⁻¹, abs_of_pos (inv_pos.2 h1), abs_mul, abs_of_nonneg h9]
        calc |deriv η (σ⁻¹ * ψ t x)| * (σ⁻¹ * |metricLaplacian he ψ t x|) +
              |deriv (deriv η) (σ⁻¹ * ψ t x)| * ∑ i, (σ⁻¹ * pathDeriv e i ψ t x) ^ 2
            ≤ k * (σ⁻¹ * P) + k * (4 * (σ⁻¹ * P) ^ 2) := by gcongr
          _ = k * P * σ⁻¹ + 4 * k * P ^ 2 * σ⁻¹ ^ 2 := by ring
          _ ≤ k * P * σ⁻¹ ^ 2 + 4 * k * P ^ 2 * σ⁻¹ ^ 2 := by
              gcongr
              exact le_self_pow₀ ha two_ne_zero
          _ = (k * P + 4 * k * P ^ 2) * σ⁻¹ ^ 2 := by ring
          _ ≤ l ^ 2 * σ⁻¹ ^ 2 := by
              gcongr
              exact le_trans (by simp only [l]; linarith) (le_self_pow₀ hl two_ne_zero)
          _ = (l * σ⁻¹) ^ 2 := by ring
    have hζψ (p : ℝ × Y) (hp : p ∈ tsupport fun p : ℝ × Y => ζ p.1 p.2) : σ / 2 ≤ ψ' 0 p.2 := by
      refine closure_minimal (t := {p : ℝ × Y | σ / 2 ≤ ψ' 0 p.2}) (fun p hp => ?_)
        (isClosed_le continuous_const ((hψ's.contMDiff 0).continuous.comp continuous_snd)) hp
      have h2 := hη0 _ hp
      rw [inv_mul_eq_div, le_div_iff₀ h1] at h2
      exact (by linarith : σ / 2 ≤ ψ' 0 p.2)
    have hsh {f : ℝ → Y → ℝ} (i : Option (Fin 3)) :
        pathDeriv e i (fun s => f (s + t)) = fun s => pathDeriv e i f (s + t) := by
      cases i with
      | none => exact funext fun s => funext fun x => deriv_comp_add_const (fun s => f s x) t s
      | some i => rfl
    have hsL (s : ℝ) (x : Y) :
        metricLaplacian he (fun s => h (s + t)) s x = metricLaplacian he h (s + t) x := by
      simp only [metricLaplacian, pathLaplacian, hsh]
    have hht : IsSmoothFunctionFamily fun s => h (s + t) :=
      hh.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
    have hεl : ε * l * (128 * C + 1) ≤ 1 := by
      have h2 : ε ≤ 1 / (128 * C * l + l) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    have hε2 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hεσ : ε * σ ≤ ε := mul_le_of_le_one_right hε.le hσ1
    have hI : ∫ s in (0 - ε * σ)..(0 + ε * σ), ∫ x, ζ s x * h (s + t) x ∂frameVolume e ≤ E := by
      have := isLocallyFiniteMeasure_frameVolume he
      have c1 := continuous_integral_frameVolume he hht.continuous
      have c2 := continuous_integral_frameVolume he (hζ.continuous.mul hht.continuous)
      have h2 := hE (0 - ε * σ + t)
      have h3 := intervalIntegral.integral_comp_add_right
        (fun s => ∫ x, h s x ∂frameVolume e) t (a := 0 - ε * σ) (b := 0 - ε * σ + 1)
      rw [add_right_comm, ← h3] at h2
      refine le_trans ?_ ((intervalIntegral.integral_mono_interval (b := 0 + ε * σ) le_rfl
        (by nlinarith) (by linarith) (.of_forall fun s => integral_nonneg (h0 (s + t)))
        (c1.intervalIntegrable _ _)).trans h2)
      refine intervalIntegral.integral_mono_on (by nlinarith) (c2.intervalIntegrable _ _)
        (c1.intervalIntegrable _ _) fun s _ => ?_
      refine integral_mono (integrable_frameVolume he
        ((hζ.continuous.mul hht.continuous).comp (Continuous.prodMk_right s)))
        (integrable_frameVolume he (hht.continuous.comp (Continuous.prodMk_right s))) fun x => ?_
      exact mul_le_of_le_one_left (h0 _ _) (hη01 _).2
    have h2 := H.mul_le (ζ := ζ) (g := fun s => h (s + t)) (M := 16 * m / σ ^ 4) (L := l * σ⁻¹)
      (ρ := ε * σ) (B := B) (K := 0) hC.le hζ hht (fun t x => hη01 _) (fun s => h0 _) hB le_rfl
      (by positivity) (by positivity) (by positivity)
      (hεσ.trans ((min_le_left _ _).trans (min_le_left _ _))) hζL (fun p hp => ?_)
      ⟨le_rfl, le_rfl⟩ y
    · have h3 : ζ 0 y = 1 := hη1 _ (inv_mul_cancel₀ h1.ne').ge
      have h4 : ε * σ * (l * σ⁻¹) = ε * l := by field_simp
      rw [h3, one_mul, zero_add, h4] at h2
      refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ σ ^ 4)).trans ?_
      set I := ∫ s in (0 - ε * σ)..(0 + ε * σ), ∫ x, ζ s x * h (s + t) x ∂frameVolume e
      have h5 : σ ^ 4 * (2 * C * ((((ε * σ) ^ 4)⁻¹ + 0 ^ 2) * I + (ε * σ) ^ 2 * B +
          (ε * l + (ε * l) ^ 2) * (16 * m / σ ^ 4))) = 2 * C * ((ε ^ 4)⁻¹ * I) +
            2 * C * (σ ^ 4 * (ε * σ) ^ 2 * B) + 32 * C * (ε * l + (ε * l) ^ 2) * m := by
        field_simp
        ring
      have h6 : σ ^ 4 * (ε * σ) ^ 2 * B ≤ 1 * 1 * B := by
        gcongr
        · exact pow_le_one₀ h1.le hσ1
        · exact pow_le_one₀ (by positivity) (by linarith)
      have h7 : 32 * C * (ε * l + (ε * l) ^ 2) ≤ 1 / 2 := by
        have h8 : 0 ≤ ε * l := by positivity
        have h9 : 0 ≤ ε * l * C := by positivity
        have h10 : (ε * l) ^ 2 ≤ ε * l := pow_le_of_le_one h8 (by linarith) two_ne_zero
        have h11 := mul_le_mul_of_nonneg_left h10 hC.le
        linarith
      have h8 : (ε ^ 4)⁻¹ * I ≤ (ε ^ 4)⁻¹ * E := by gcongr
      have h9 := mul_le_mul_of_nonneg_right h7 hm0
      have h10 := mul_le_mul_of_nonneg_left h6 hC.le
      have h11 := mul_le_mul_of_nonneg_left h8 hC.le
      have h12 : 0 ≤ C * E := by positivity
      have h13 : 0 ≤ C * ((ε ^ 4)⁻¹ * B) := by positivity
      rw [h5]
      simp only [c]
      linarith
    · have h3 := hζψ p hp
      have h4 := hm.2 (p.1 + t) p.2
      rw [zero_mul, sub_zero, hsL]
      refine ⟨?_, hL _ _ (hψU _ (by linarith))⟩
      rw [le_div_iff₀ (by positivity)]
      have h5 : (σ / 2) ^ 4 ≤ ψ' 0 p.2 ^ 4 := by gcongr
      have h6 := mul_le_mul_of_nonneg_right h5 (h0 (p.1 + t) p.2)
      linarith
  have h1 := sInf_le_of_half_add_mem hM (fun m hm => hm.1) key
  have h2 : h t₀ y₀ ≤ sInf M := le_csInf hM fun m hm => by
    have h3 := hm.2 t₀ y₀
    rwa [hψ'1 (0, y₀) ⟨rfl, hy₀⟩, one_pow, one_mul] at h3
  linarith

end SeibergWitten.LargeField
