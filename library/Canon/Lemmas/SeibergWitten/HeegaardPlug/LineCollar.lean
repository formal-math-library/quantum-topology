/-
Coordinates on a surface near a curve whose points have lines that run into a saddle.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSaddle

/-!
# The collar of a saddle

The lines of the points of a curve `C` of a surface run into a saddle in all directions. Then the
angle about the axis of the saddle and the product of the height and the square of the distance from
the axis are coordinates on the surface near `C`.

## Main result

* `SeibergWitten.HeegaardPlug.IsLineSaddle.exists_isCollar`
-/

open Complex Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Properties of pairs of points near a line that are periodic hold in a strip. -/
theorem exists_strip {w : ℝ} (hw : 0 < w) {Q : ℂ → ℂ → Prop}
    (hQ : ∀ (m n : ℤ) (z z' : ℂ), Q (z + m * w) (z' + n * w) → Q z z')
    (h : ∀ x x' : ℝ, ∀ᶠ p : ℂ × ℂ in 𝓝 (↑x, ↑x'), Q p.1 p.2) :
    ∃ δ > 0, ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ → Q z z' := by
  have h1 := (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (K := Icc 0 w ×ˢ Icc 0 w) (x₀ := (0 : ℝ × ℝ))
    (P := fun y x => Q (x.1 + y.1 * I) (x.2 + y.2 * I)) fun x _ => by
      have h2 : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ =>
          ((p.2.1 + p.1.1 * I, p.2.2 + p.1.2 * I) : ℂ × ℂ) := by fun_prop
      have h3 := h2.tendsto' (0, x) (↑x.1, ↑x.2) (by simp)
      exact h3.eventually (h x.1 x.2)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ, hδ, fun z z' hz hz' => ?_⟩
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hw z.re 0
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hw z'.re 0
  refine hQ m n z z' ?_
  have h3 := h2 (y := (z.im, z'.im)) (by
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt hz hz') (z.re + m • w, z'.re + n • w)
      ⟨⟨hm.1, by simpa using hm.2.le⟩, ⟨hn.1, by simpa using hn.2.le⟩⟩
  have h4 (z : ℂ) (n : ℤ) : ((z.re + n • w : ℝ) : ℂ) + z.im * I = z + n * w := by
    refine Complex.ext ?_ ?_ <;> simp
  rwa [h4, h4] at h3

variable {σ ρ w R : ℝ}

/-- The points of the flat ball have the period `w`. -/
theorem flatPoint_add (hw : w ≠ 0) (z : ℂ) (n : ℤ) :
    flatPoint σ ρ w R (z + n * w) = flatPoint σ ρ w R z := by
  have h1 : (2 * π * ((z + n * w).re : ℝ) / w * I : ℂ) =
      2 * π * z.re / w * I + n * (2 * π * I) := by
    have h2 : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
    have h3 : (z + n * w).re = z.re + n * w := by simp
    rw [h3]
    push_cast
    field_simp
  have h2 : (z + n * w).im = z.im := by simp
  rw [flatPoint, flatPoint, h1, h2, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- The derivative of the points of the flat ball. -/
theorem hasFDerivAt_flatPoint (z : ℂ) : HasFDerivAt (flatPoint σ ρ w R)
    ((reCLM.smulRight (2 * π / w * I * (flatPoint σ ρ w R z).1)).prod
      ((σ * w / (π * ρ ^ 2 * R ^ 2)) • imCLM)) z := by
  have h1 : HasDerivAt (fun x : ℝ => (R * exp (2 * π * x / w * I) : ℂ))
      (2 * π / w * I * (flatPoint σ ρ w R z).1) z.re := by
    have h2 : HasDerivAt (fun x : ℝ => (2 * π * x / w * I : ℂ)) (2 * π / w * I) z.re := by
      simpa using (((hasDerivAt_id z.re).ofReal_comp.const_mul (2 * π : ℂ)).div_const
        (w : ℂ)).mul_const I
    refine (h2.cexp.const_mul (R : ℂ)).congr_deriv ?_
    rw [flatPoint]
    ring
  refine HasFDerivAt.prodMk ?_ ?_
  · exact (HasFDerivAt.comp (g := fun x : ℝ => (R * exp (2 * π * x / w * I) : ℂ)) z
      h1.hasFDerivAt reCLM.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  · refine (((σ * w / (π * ρ ^ 2 * R ^ 2)) • imCLM).hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards with z
    simp
    ring

/-- The points of the flat ball depend smoothly on the parameter. -/
theorem contDiff_flatPoint : ContDiff ℝ ∞ (flatPoint σ ρ w R) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (z.re : ℂ) := ofRealCLM.contDiff.comp reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im := imCLM.contDiff
  unfold flatPoint
  fun_prop

/-- Directions have length one. -/
theorem norm_exp_angle (x w : ℝ) : ‖exp (2 * π * x / w * I)‖ = 1 := by
  have h1 : (2 * π * x / w * I : ℂ) = (2 * π * x / w : ℝ) * I := by push_cast; ring
  rw [h1, norm_exp_ofReal_mul_I]

/-- The points in the plane `y = 0`. -/
theorem flatPoint_ofReal (x : ℝ) :
    flatPoint σ ρ w R x = saddlePoint (exp (2 * π * x / w * I)) 0 R := by
  rw [flatPoint_eq, ofReal_re, ofReal_im, mul_zero, zero_div]

namespace IsLineSaddle

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {e : OpenPartialHomeomorph (S × ℝ) M}
  {f : OpenPartialHomeomorph (ℂ × ℝ) M} {O C : Set S} {r : ℝ}

/-- The lines of the saddle are transverse to the cylinders about its axis. -/
theorem injective_mfderiv (h : IsLineSaddle e f O C r) (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hw : w ≠ 0)
    (hR : R ≠ 0) {z : ℂ} (hz : flatPoint σ ρ w R z ∈ f.source)
    (hz' : f (flatPoint σ ρ w R z) ∈ e.target) : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun z => (e.symm (f (flatPoint σ ρ w R z))).1) z) := by
  set p := flatPoint σ ρ w R z
  have h1 : (f.trans e.symm).MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) := by
    have h1 := h.isSmoothChart.trans h.isSmoothChart_line.symm
    exact ⟨h1.contMDiffOn.mdifferentiableOn (by simp),
      h1.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have h2 := h1.mfderiv_injective (x := p) ⟨hz, hz'⟩
  obtain ⟨k, hk, h3⟩ := h.exists_mfderiv_symm hz hz'
  set L : ℂ × ℝ →L[ℝ] ℂ × ℝ := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun p => e.symm (f p)) p
  have h4 := (hasMFDerivAt_fst _).comp z ((h.mdifferentiableAt_symm hz hz').hasMFDerivAt.comp z
    (hasFDerivAt_flatPoint z).hasMFDerivAt)
  refine (injective_iff_map_eq_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun z => (e.symm (f (flatPoint σ ρ w R z))).1) z)).2 fun v hv => ?_
  have hp : p.1 ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hR) (exp_ne_zero _)
  set D : ℂ × ℝ := (v.re • (2 * π / w * I * p.1), σ * w / (π * ρ ^ 2 * R ^ 2) * v.im)
  have h5 : (L D).1 = 0 := (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h4.mfderiv).symm.trans hv
  set c := (L D).2 / k
  have h6 : L D = L (c • (-p.1, 2 * p.2)) := by
    rw [map_smul, show L (-p.1, 2 * p.2) = (0, k) from h3]
    exact Prod.ext (by simp [h5]) (div_mul_cancel₀ _ hk.ne').symm
  have h7 : D = c • (-p.1, 2 * p.2) := h2 h6
  have h8 : (v.re * (2 * π / w) * I : ℂ) = -c := by
    have h8 : v.re • (2 * π / w * I * p.1) = c • (-p.1) := congrArg Prod.fst h7
    refine mul_right_cancel₀ hp ?_
    rw [real_smul, real_smul] at h8
    linear_combination h8
  have h9 : (v.re * (2 * π / w) * I : ℂ) = (v.re * (2 * π / w) : ℝ) * I := by
    push_cast
    ring
  rw [h9] at h8
  have h10 : c = 0 := by simpa using (congrArg re h8).symm
  have h11 : v.re = 0 := by
    have h11 := congrArg im h8
    simpa [hw, Real.pi_ne_zero] using h11
  have h12 : σ * w / (π * ρ ^ 2 * R ^ 2) * v.im = c * (2 * p.2) := congrArg Prod.snd h7
  rw [h10, zero_mul] at h12
  exact Complex.ext h11 ((mul_eq_zero_iff_left (by positivity)).1 h12)

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] [T2Space M]

/-- **The collar of a zero**: lines that run into a saddle in all directions give coordinates near
the curve of their points. -/
theorem exists_isCollar (h : IsLineSaddle e f O C r)
    (hall : ∀ u : ℂ, ‖u‖ = 1 → ∀ R ∈ Ioo 0 r, f (saddlePoint u 0 R) ∈ e.target) (hσ : σ ≠ 0)
    (hρ : ρ ≠ 0) (hw : 0 < w) : ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
      let P (z : ℂ) : S := (e.symm (f (flatPoint σ ρ w R₀ z))).1
      IsCollar C w δ P ∧ (∀ z, |z.im| < δ →
        flatPoint σ ρ w R₀ z ∈ f.source ∧ f (flatPoint σ ρ w R₀ z) ∈ e.target) ∧
      ∀ z : ℂ, ∀ R, 0 < R → R ≤ R₀ → |z.im| < δ * R ^ 2 → flatPoint σ ρ w R z ∈ f.source ∧
        ∃ s, (P z, s) ∈ e.source ∧ e (P z, s) = f (flatPoint σ ρ w R z) := by
  set R₀ := min (r / 2) 1
  have hR₀ : R₀ ∈ Ioo 0 r := ⟨lt_min (half_pos h.pos) one_pos,
    (min_le_left _ _).trans_lt (half_lt_self h.pos)⟩
  set P : ℂ → S := fun z => (e.symm (f (flatPoint σ ρ w R₀ z))).1
  set U : Set ℂ := {z | flatPoint σ ρ w R₀ z ∈ f.source ∧ f (flatPoint σ ρ w R₀ z) ∈ e.target}
  have hU : IsOpen U := (f.trans e.symm).open_source.preimage contDiff_flatPoint.continuous
  have hUx (x : ℝ) : (x : ℂ) ∈ U := by
    have h1 := saddlePoint_mem_ball (norm_exp_angle x w) hR₀ (A := 0)
      (by rw [abs_zero]; exact mul_pos h.pos (pow_pos hR₀.1 2))
    rw [← flatPoint_ofReal (σ := σ) (ρ := ρ)] at h1
    exact ⟨h.ball_subset h1,
      flatPoint_ofReal (σ := σ) (ρ := ρ) x ▸ hall _ (norm_exp_angle x w) _ hR₀⟩
  have hPU (z : ℂ) (hz : z ∈ U) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z :=
    contMDiffAt_fst.comp z
      ((h.isSmoothChart_line.symm.eventually_contMDiffAt hz.2).self_of_nhds.comp z
        ((h.isSmoothChart.eventually_contMDiffAt hz.1).self_of_nhds.comp z
          contDiff_flatPoint.contMDiff.contMDiffAt))
  have hPi (z : ℂ) (hz : z ∈ U) : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z) :=
    h.injective_mfderiv hσ hρ hw.ne' hR₀.1.ne' hz.1 hz.2
  have hPw (z : ℂ) (n : ℤ) : P (z + n * w) = P z :=
    congrArg (fun p => (e.symm (f p)).1) (flatPoint_add hw.ne' z n)
  have hPe (x x' : ℝ) (hx : P x = P x') : ∃ n : ℤ, (x' : ℂ) = x + n * w := by
    have h1 := hUx x
    have h2 := hUx x'
    simp only [U, mem_ofPred, flatPoint_ofReal] at h1 h2
    simp only [P, flatPoint_ofReal] at hx
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (h.direction_unique (norm_exp_angle x' w)
      (norm_exp_angle x w) hR₀ hR₀ h2.2 h1.2 hx.symm)
    refine ⟨n, ?_⟩
    have h3 : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
    have h4 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    refine mul_left_cancel₀ h4 ?_
    field_simp at hn
    linear_combination (2 * π * I) * hn
  have hPl (x : ℝ) : ∃ N ∈ 𝓝 (x : ℂ), InjOn P N := by
    have h1 : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x) := ⟨hPi _ (hUx x),
      (LinearMap.injective_iff_surjective (f := (show ℂ →L[ℝ] ℂ from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x).toLinearMap)).1 (hPi _ (hUx x))⟩
    obtain ⟨Φ, hx, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (by
        filter_upwards [hU.mem_nhds (hUx x)] with z hz using hPU z hz) h1
    exact ⟨Φ.source, Φ.open_source.mem_nhds hx, Φ.toPartialEquiv.injOn.congr hΦ.symm⟩
  have hQ (m n : ℤ) (z z' : ℂ) (h1 : z + m * w ∈ U ∧ (P (z + m * w) = P (z' + n * w) →
      ∃ k : ℤ, z' + n * w = z + m * w + k * w)) :
      z ∈ U ∧ (P z = P z' → ∃ k : ℤ, z' = z + k * w) := by
    refine ⟨?_, fun h2 => ?_⟩
    · have h2 := h1.1
      simp only [U, mem_ofPred, flatPoint_add hw.ne'] at h2
      exact h2
    · obtain ⟨k, hk⟩ := h1.2 (by rw [hPw, hPw, h2])
      refine ⟨m + k - n, ?_⟩
      push_cast
      linear_combination hk
  have hloc (x x' : ℝ) : ∀ᶠ p : ℂ × ℂ in 𝓝 (↑x, ↑x'), p.1 ∈ U ∧
      (P p.1 = P p.2 → ∃ n : ℤ, p.2 = p.1 + n * w) := by
    have h1 : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝 (↑x, ↑x')) (𝓝 ↑x) := continuous_fst.tendsto _
    have h2 : Tendsto (fun p : ℂ × ℂ => p.2) (𝓝 (↑x, ↑x')) (𝓝 ↑x') := continuous_snd.tendsto _
    refine (h1.eventually (hU.mem_nhds (hUx x))).and ?_
    by_cases hx : P x = P x'
    · obtain ⟨n, hn⟩ := hPe x x' hx
      obtain ⟨N, hN, hN'⟩ := hPl x
      have h3 : Tendsto (fun p : ℂ × ℂ => p.2 - n * w) (𝓝 (↑x, ↑x')) (𝓝 ↑x) := by
        have h3 := h2.sub_const (n * w : ℂ)
        rwa [hn, add_sub_cancel_right, ← hn] at h3
      filter_upwards [h1 hN, h3 hN] with p h4 h5 h6
      refine ⟨n, ?_⟩
      have h7 := hPw (p.2 - n * w) n
      rw [sub_add_cancel] at h7
      have h8 : p.1 = p.2 - n * w := hN' h4 h5 (h6.trans h7)
      rw [h8, sub_add_cancel]
    · have h3 := (((hPU _ (hUx x)).continuousAt.tendsto.comp h1).prodMk_nhds
        ((hPU _ (hUx x')).continuousAt.tendsto.comp h2)).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds hx)
      filter_upwards [h3] with p h4 h5 using (h4 h5).elim
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_strip hw
    (Q := fun z z' => z ∈ U ∧ (P z = P z' → ∃ n : ℤ, z' = z + n * w)) hQ hloc
  set B := σ * w / (π * ρ ^ 2)
  have hδ (z : ℂ) (hz : |z.im| < min δ₁ (r / (|B| + 1))) : |z.im| < δ₁ :=
    hz.trans_le (min_le_left _ _)
  have hsub (p : S) (hp : p ∈ C) : ∃ x : ℝ, P x = p := by
    obtain ⟨u, hu, h2⟩ := h.exists_direction hp
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, exp (θ * I) = u :=
      ⟨arg u, by simpa [hu] using norm_mul_exp_arg_mul_I u⟩
    refine ⟨θ * w / (2 * π), ?_⟩
    have h3 : (2 * π * (θ * w / (2 * π) : ℝ) / w * I : ℂ) = θ * I := by
      have h3 : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
      have h4 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
    simp only [P, flatPoint_ofReal, h3, hθ]
    exact (h2 R₀ hR₀).2
  have hmem (x : ℝ) : P x ∈ C := by
    have h2 := (hUx x).2
    simp only [flatPoint_ofReal] at h2
    simp only [P, flatPoint_ofReal]
    exact h.foot_mem (norm_exp_angle x w) hR₀ h2
  refine ⟨min δ₁ (r / (|B| + 1)), R₀, lt_min hδ₁ (div_pos h.pos (by positivity)), hR₀.1, ?_,
    fun z hz => (h1 z z (hδ z hz) (hδ z hz)).1, fun z R hR hRR hz => ?_⟩
  · refine ⟨fun z hz => (hPU z (h1 z z (hδ z hz) (hδ z hz)).1).contMDiffWithinAt,
      fun z hz => hPi z (h1 z z (hδ z hz) (hδ z hz)).1, fun z z' hz hz' =>
        ⟨(h1 z z' (hδ z hz) (hδ z' hz')).2, ?_⟩, fun z hz => ⟨fun hzC => ?_, fun hz0 => ?_⟩,
      fun p hp => ?_⟩
    · rintro ⟨n, rfl⟩
      exact (hPw z n).symm
    · obtain ⟨x, hx⟩ := hsub _ hzC
      obtain ⟨n, hn⟩ := (h1 x z (by simpa using hδ₁) (hδ z hz)).2 hx
      rw [hn]
      simp
    · rw [← re_add_im z, hz0, ofReal_zero, zero_mul, add_zero]
      exact hmem z.re
    · obtain ⟨x, hx⟩ := hsub p hp
      exact ⟨x, ofReal_im x, hx⟩
  · have hR1 : R ≤ 1 := hRR.trans (min_le_right _ _)
    have hA : |σ * w * z.im / (π * ρ ^ 2)| < r * R ^ 2 := by
      have h2 : σ * w * z.im / (π * ρ ^ 2) = B * z.im := by ring
      have h3 : |z.im| * (|B| + 1) < r * R ^ 2 := by
        have h3 := hz.trans_le (mul_le_mul_of_nonneg_right (min_le_right δ₁ (r / (|B| + 1)))
          (pow_nonneg hR.le 2))
        rwa [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h3
      rw [h2, abs_mul]
      nlinarith [abs_nonneg z.im]
    have hz1 : |z.im| < min δ₁ (r / (|B| + 1)) := hz.trans_le (mul_le_of_le_one_right
      (lt_min hδ₁ (div_pos h.pos (by positivity))).le (pow_le_one₀ hR.le hR1))
    have h2 := (h1 z z (hδ z hz1) (hδ z hz1)).1
    have h3 := h.forall_foot_eq (norm_ne_zero_iff.1 (norm_exp_angle z.re w ▸ one_ne_zero))
      (isPreconnected_Icc (a := R) (b := R₀)) (fun R' hR' => ⟨hR.trans_le hR'.1,
        saddlePoint_mem_ball (norm_exp_angle z.re w) ⟨hR.trans_le hR'.1, hR'.2.trans_lt hR₀.2⟩
          (hA.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hR'.1 2) h.pos.le))⟩)
      (right_mem_Icc.2 hRR) (flatPoint_eq σ ρ w R₀ z ▸ h2.2) R (left_mem_Icc.2 hRR)
    rw [← flatPoint_eq, ← flatPoint_eq] at h3
    have h4 : P z = (e.symm (f (flatPoint σ ρ w R z))).1 := h3.2.symm
    refine ⟨?_, (e.symm (f (flatPoint σ ρ w R z))).2, ?_, ?_⟩
    · rw [flatPoint_eq]
      exact h.ball_subset (saddlePoint_mem_ball (norm_exp_angle z.re w) ⟨hR, hRR.trans_lt hR₀.2⟩ hA)
    · change (P z, (e.symm (f (flatPoint σ ρ w R z))).2) ∈ e.source
      rw [h4]
      exact e.map_target h3.1
    · change e (P z, (e.symm (f (flatPoint σ ρ w R z))).2) = _
      rw [h4]
      exact e.right_inv h3.1

end IsLineSaddle

end SeibergWitten.HeegaardPlug
