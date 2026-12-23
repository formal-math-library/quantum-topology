/-
Solutions with bounded mass in coordinates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LocalThick
import Canon.Lemmas.SeibergWitten.VortexPosition.Trajectory

/-!
# Solutions with bounded mass in coordinates

In coordinates of the product of the line with a three-manifold the first part of a solution with
bounded mass is a nearly holomorphic section, and the mass of its zeros is bounded.

## Main result

* `SeibergWitten.VortexPosition.exists_isVortexSection_of_box`
-/

open EmbeddedContact Manifold MeasureTheory Set
open SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

/-- Integrals over longer intervals. -/
theorem intervalIntegral_le_of_forall {g : ℝ → ℝ} (hg : Continuous g) {E : ℝ}
    (h : ∀ s, ∫ t in s..(s + 1), g t ≤ E) (a : ℝ) (n : ℕ) : ∫ t in a..(a + n), g t ≤ n * E := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable a (a + n))
      (hg.intervalIntegrable (μ := volume) (a + n) (a + n + 1))
    push_cast
    rw [← add_assoc, ← h1, add_mul, one_mul]
    exact add_le_add ih (h _)

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- The mass of a solution, with absolute values. -/
theorem exists_mass_le (E : ℝ) : ∃ K, ∀ r, 0 < r → ∀ z, IsThickPath he u v b E r z → ∀ n : ℕ,
    mass he u v r z n univ ≤ n * K := by
  obtain ⟨κ, hκ, h1⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  refine ⟨2 * (E + 2 * κ * (frameVolume e).real univ), fun r hr z hz n => ?_⟩
  obtain ⟨B, hB⟩ := hz.exists_le
  have hα : Continuous fun p : ℝ × Y => 1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2 :=
    continuous_const.sub (ContMDiff.continuous
      (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath hdir hv hz.smooth)))
  have h2 (s : ℝ) : ∫ t in s..(s + 1), ∫ y, r * |1 - ‖alphaPath he u v z t y‖ ^ 2| ∂frameVolume e ≤
      E + 2 * κ * (frameVolume e).real univ := by
    rw [← one_mul E]
    refine integral_le_of_le_mul_add he (h := fun t y => r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)
      (f := fun t y => r * (1 - ‖alphaPath he u v z t y‖ ^ 2)) (continuous_const.mul hα.abs)
      (continuous_const.mul hα) (by linarith) le_rfl zero_le_one (by positivity) (fun t _ y => ?_)
      (hz.mass_le s)
    have h3 := h1 r hr z B hz.toIsPath (fun t y => (hB t y).1) t y
    rw [norm_sq_spinor_eq hn hv1 t y] at h3
    have h4 : r * (‖alphaPath he u v z t y‖ ^ 2 - 1) ≤ κ := by
      have h5 : ‖alphaPath he u v z t y‖ ^ 2 - 1 ≤ κ / r := by
        linarith [sq_nonneg ‖betaPath he u v z t y‖]
      exact (mul_le_mul_of_nonneg_left h5 hr.le).trans_eq (mul_div_cancel₀ _ hr.ne')
    rcases abs_cases (1 - ‖alphaPath he u v z t y‖ ^ 2) with h | h <;> rw [h.1] <;> linarith
  have h3 := intervalIntegral_le_of_forall (MonopoleFloer.continuous_integral_frameVolume he
    (G := fun p => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|) (continuous_const.mul hα.abs)) h2
    (-n) (2 * n)
  rw [mass]
  simp only [Measure.restrict_univ]
  convert h3 using 1
  · congr 1
    push_cast
    ring
  · push_cast
    ring

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

variable [T2Space Y] {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]}
  {U V : Set (ℂ × ℂ)}
  (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V) (hU : IsOpen U) (hV : IsOpen V)
  (hΦ : IsBox (leftMul he v) V Φ J) (hq : ContDiffOn ℝ ∞ q V)
  (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) {C : ℝ}
  (hJ : IsNearlyStandard J C U)

include hUc hUV hU hV hΦ hq hq1 hJ

/-- **Solutions in coordinates**: the first part of a solution with bounded mass is a vortex
section, and the mass of its zeros is bounded. -/
theorem exists_isVortexSection_of_box (E : ℝ) : ∃ K, ∀ r, K ≤ r → ∀ z,
    IsThickPath he u v b E r z →
    let w := lineCoordinate he u v z Φ q
    let A := lineConnection he u (fun t => (z t).1) Φ q
    IsVortexSection J K r U w A ∧ ∫ p in U, ‖windingForm w A p‖ ≤ K := by
  obtain ⟨κ₁, hκ₁, h₁⟩ :=
    exists_abs_starCurvature_path_le_of_energy (he := he) hdir hn hv hv1 hb |E|
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_norm_antiSelfDual_le_of_integral_le (he := he) hdir hn hv hv1 hb
    hκ₁.le (4 * E)
  obtain ⟨K₁, hK₁⟩ := exists_isVortexSection hdir hn hv hv1 hb hUc hUV hV hΦ hq hq1 hJ (max κ₁ κ₂)
  obtain ⟨M, hM⟩ := exists_mass_le (he := he) hdir hn hv hv1 hb E
  -- the times of the points of the box
  obtain ⟨V', hV', hUV', hVV', hVc⟩ := exists_open_between_and_isCompact_closure hUc hV hUV
  obtain ⟨S, hS⟩ := hVc.exists_bound_of_continuousOn
    (continuous_fst.comp_continuousOn (hΦ.contMDiffOn.continuousOn.mono hVV'))
  obtain ⟨n, hSn⟩ := exists_nat_gt S
  obtain ⟨D, hD, h₃⟩ := exists_integral_norm_boxForm_le (he := he) (u := u) hdir hv hV'
    (hΦ.mono (subset_closure.trans hVV')) hU hUc hUV' n.cast_nonneg isOpen_univ
    (fun p hp => ⟨abs_lt.1 ((hS p (subset_closure hp)).trans_lt hSn), mem_univ _⟩)
    (32 * K₁ ^ 2 + K₁)
  refine ⟨2 * |K₁| + κ₁ + κ₂ + |D * (n * M)| + 1, fun r hr z hz => ?_⟩
  have a₁ := abs_nonneg K₁
  have a₂ := abs_nonneg (D * (n * M))
  have b₁ := le_abs_self K₁
  have b₂ := le_abs_self (D * (n * M))
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨B, hB⟩ := hz.exists_le
  have hB' t y := (hB t y).1
  have hF := h₁ r (by linarith) z B hz.toIsPath hB' fun s =>
    (integral_sum_deriv_sq_le he hr0.le hz.smooth (hz.energy_le s)).trans (by
      rw [sq]
      exact mul_le_mul (le_abs_self E) (le_mul_of_one_le_left hr0.le hr1) hr0.le (abs_nonneg E))
  have hm (t : ℝ) : ∫ s in (t - 2)..(t + 2), ∫ y, r * (1 - ‖alphaPath he u v z s y‖ ^ 2)
      ∂frameVolume e ≤ 4 * E := by
    have h4 := intervalIntegral_le_of_forall (MonopoleFloer.continuous_integral_frameVolume he
      (G := fun p => r * (1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2))
      (continuous_const.mul (continuous_const.sub (ContMDiff.continuous
        (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath hdir hv hz.smooth))))))
      hz.mass_le (t - 2) 4
    have h5 : t - 2 + (4 : ℕ) = t + 2 := by
      push_cast
      ring
    rw [h5] at h4
    exact_mod_cast h4
  have hA := hK₁ r (by linarith) z B hz.toIsPath hB' (fun t y => (hB t y).2)
    (fun t y k => (hF t y k).trans (by gcongr; exact le_max_left _ _)) fun p hp =>
      (h₂ r (by linarith) z B hz.toIsPath hB' hF _ (hm _) _).trans
        (by gcongr; exact le_max_right _ _)
  obtain ⟨τ, hτ⟩ := exists_isWindingForm hdir hn hv hz.smooth
  have hτw (p) (hp : p ∈ U) := hτ Φ q V hV hΦ.contMDiffOn hq hq1 p (hUV (subset_closure hp))
  refine ⟨hA.of_le hr0 (by linarith), ?_⟩
  rw [← setIntegral_congr_fun hU.measurableSet fun p hp => congrArg norm (hτw p hp)]
  refine (h₃ r hr0 z τ hz.smooth (fun p hp => ?_) fun p hp h => ?_).trans
    ((mul_le_mul_of_nonneg_left (hM r hr0 z hz n) hD).trans (by linarith))
  · rw [hτw p hp]
    exact hA.norm_windingForm_le hU hr0 hp
  · rw [hτw p hp]
    refine windingForm_eq_zero hU hA.contDiffOn hA.contDiffOn_form hp ?_
    rw [norm_lineCoordinate hn hv1 (hq1 p (hUV (subset_closure hp)))]
    exact not_lt.1 h

end SeibergWitten.VortexPosition
