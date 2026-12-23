/-
The mass of the spinor of approximate solutions along a surface at late times.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ConnectionDeriv
import Canon.Lemmas.SeibergWitten.PlaneVortex.UniformDecay
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeVortices
import Canon.Lemmas.SeibergWitten.VortexSurface.EndVolume

/-!
# The mass of the spinor at late times

Consider approximate solutions of the Seiberg-Witten equations along a surface. At late times the
surface is near closed orbits. So the vector of the spinor differs from that of the vacuum by a
field whose integral is bounded, while the fields grow.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_integral_norm_le`
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Polynomial FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The vector of a spinor near a spinor of size `ρ`. -/
theorem norm_spinorVector_sub_le {n a : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {φ ψ : ℍ[ℝ]}
    {ρ C S E : ℝ} (hρ : 1 ≤ ρ) (h : ‖φ - ψ‖ ≤ C / ρ) (hψ : ‖ψ‖ ≤ S * ρ)
    (h' : ‖ψ * imQ n * star ψ - imQ a‖ ≤ E) : ‖spinorVector n φ - a‖ ≤ E + C * (2 * S + C) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hC : 0 ≤ C := by simpa [hρ0] using (le_div_iff₀ hρ0).1 ((norm_nonneg _).trans h)
  have hC' : C / ρ ≤ C * ρ := (div_le_self hC hρ).trans (le_mul_of_one_le_right hC hρ)
  have h1 : ‖φ * imQ n * star φ - ψ * imQ n * star ψ‖ ≤ C * (2 * S + C) := by
    have h2 : φ * imQ n * star φ - ψ * imQ n * star ψ =
        (φ - ψ) * imQ n * star φ + ψ * imQ n * star (φ - ψ) := by
      rw [star_sub]
      noncomm_ring
    have h3 : ‖φ‖ ≤ (S + C) * ρ := by linarith [norm_le_norm_add_norm_sub' φ ψ]
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_star, norm_imQ hn, mul_one]
    have h4 := mul_le_mul h h3 (norm_nonneg _) (by positivity)
    have h5 := mul_le_mul hψ h (norm_nonneg _) ((norm_nonneg _).trans hψ)
    refine (add_le_add h4 h5).trans_eq ?_
    field_simp
    ring
  have h2 : ‖imQ (spinorVector n φ - a)‖ ≤ E + C * (2 * S + C) := by
    have h3 : imQ (spinorVector n φ - a) =
        ψ * imQ n * star ψ - imQ a + (φ * imQ n * star φ - ψ * imQ n * star ψ) := by
      rw [← LargeField.imQ_spinorVector n φ]
      refine (map_sub imQCLM _ _).trans ?_
      simp only [imQCLM_apply]
      abel
    rw [h3]
    exact norm_add_le_of_le h' h1
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h2)).2 fun k =>
    (abs_apply_le_norm_imQ _ k).trans h2

/-- The length of a radial vortex. -/
private theorem exists_one_sub_le {κ : ℝ} (hκ : 0 < κ) {m : ℕ} {g : ℂ → ℝ}
    (hg : IsRadialVortex κ m g) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ z, ‖z‖ ^ m * Real.exp (g z) ≤ 1 ∧
      1 - (‖z‖ ^ m * Real.exp (g z)) ^ 2 ≤ C * Real.exp (-(c * ‖z‖)) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_one_sub_norm_sq_le hκ m
  have h1 (z : ℂ) : ‖z ^ m * (Real.exp (g z) : ℂ)‖ = ‖z‖ ^ m * Real.exp (g z) := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨c, m * C, hc, by positivity, fun z => ⟨h1 z ▸ hg.isVortex.norm_le_one z, ?_⟩⟩
  have h2 := h hg.isVortex (monic_X_pow m) (natDegree_X_pow m) (u := fun z => g z)
    (ofRealCLM.contDiff.comp hg.contDiff) (fun z => by simp) z
  rw [h1] at h2
  simpa [mul_assoc, Multiset.map_nsmul, Multiset.sum_nsmul] using h2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {κ ς : ℝ}

/-- The vector of the spinor in a tube, far out. -/
private theorem exists_norm_sub_le_tube {T : LinearTube e} {v b : Y → Fin 3 → ℝ}
    (hT : T.IsAdapted he u v b) (hκ : 0 < κ) (hς : ς = 1 ∨ ς = -1) (m : ℕ) (ν S ε C : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ {S₀ : ℝ} {a : Fin m → ℂ → ℂ},
      IsSheets T.period (ς * ν * T.period) S₀ a → ∀ᶠ ρ in atTop, ∀ g : ℂ → ℂ → ℝ,
      IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ {K : ℝ} {R : Set (ℝ × ℝ × ℂ)}
        {A φ : ℝ → Y → ℍ[ℝ]}, IsNearTubeField he u T κ ν ρ (C / ρ) K R
          (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) A φ →
        ∀ (t : ℝ) (p : ℝ × ℂ), ρ ^ τ ≤ t → (ς * t, p) ∈ R → ‖p.2‖ < T.radius →
          ‖spinorVector (direction he u (T p)) (φ (ς * t) (T p)) -
            (2 * κ * ρ ^ 2) • v (T p)‖ ≤ D * (1 + ρ ^ 2 * Real.exp (-(c * ρ * ‖p.2‖))) := by
  obtain ⟨g₀, hg₀, hr, hg₀v⟩ := exists_isVortex_radial hκ m
  have hg₀ : IsRadialVortex κ m g₀ := ⟨hg₀, hr, hg₀v⟩
  obtain ⟨c, B, hc, hB, h1⟩ := exists_one_sub_le hκ hg₀
  refine ⟨c, 6 * κ * (1 + B) + |C| * (4 * √(2 * κ) + |C|), hc, by positivity, fun {S₀ a} ha => ?_⟩
  filter_upwards [ha.eventually_exists_orbitSpinor hT hκ hς hg₀ S ε hτ one_pos 2,
    eventually_ge_atTop 1] with ρ h2 hρ g hg hgv K R A φ hφ t p ht hR hp
  obtain ⟨z, hz, hφ⟩ := h2 g hg hgv hφ t p ht hR hp
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨h3, h4⟩ := h1 (ρ * p.2)
  rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le] at h3 h4
  have hx : 0 ≤ (ρ * ‖p.2‖) ^ m * Real.exp (g₀ (ρ * p.2)) := by positivity
  generalize (ρ * ‖p.2‖) ^ m * Real.exp (g₀ (ρ * p.2)) = x at hz h3 h4 hx
  rw [← mul_assoc c] at h4
  have h5 : 1 / ρ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hρ)
  have h6 := abs_le.1 hz
  have h7 : |‖z‖ ^ 2 - 1| ≤ 3 * (1 / ρ ^ 2 + B * Real.exp (-(c * ρ * ‖p.2‖))) := by
    have h8 : |‖z‖ - 1| ≤ 1 / ρ ^ 2 + B * Real.exp (-(c * ρ * ‖p.2‖)) := by
      rw [abs_le]
      constructor <;> nlinarith
    have h9 : ‖z‖ ^ 2 - 1 = (‖z‖ + 1) * (‖z‖ - 1) := by ring
    rw [h9, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) h8 (abs_nonneg _) (by norm_num)
  have h8 : ‖(ρ * √(2 * κ)) • orbitSpinor z‖ ≤ 2 * √(2 * κ) * ρ := by
    rw [norm_smul, norm_orbitSpinor, Real.norm_of_nonneg (by positivity)]
    have h9 := mul_le_mul_of_nonneg_left (show ‖z‖ ≤ 2 by linarith)
      (by positivity : 0 ≤ ρ * √(2 * κ))
    linarith
  have h9 : ‖(ρ * √(2 * κ)) • orbitSpinor z * imQ (direction he u (T p)) *
      star ((ρ * √(2 * κ)) • orbitSpinor z) - imQ ((2 * κ * ρ ^ 2) • v (T p))‖ ≤
        2 * κ * ρ ^ 2 * |‖z‖ ^ 2 - 1| := by
    have h10 : orbitSpinor z * imQ ![-1, 0, 0] * star (orbitSpinor z) =
        ‖z‖ ^ 2 • imQ ![1, 0, 0] := by
      rw [← imQ_mul_orbitSpinor, mul_assoc, Quaternion.self_mul_star,
        Quaternion.normSq_eq_norm_mul_self, norm_orbitSpinor, ← sq, Quaternion.mul_coe_eq_smul]
    have h11 : imQ ((2 * κ * ρ ^ 2) • ![1, 0, 0]) = (2 * κ * ρ ^ 2) • imQ ![1, 0, 0] :=
      map_smul imQCLM _ _
    rw [hT.direction_eq p hp, hT.field_eq p hp, h11, Quaternion.star_smul, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, h10, smul_smul, ← sub_smul, norm_smul,
      norm_imQ (by simp), mul_one, Real.norm_eq_abs]
    have h12 : ρ * √(2 * κ) * (ρ * √(2 * κ)) * ‖z‖ ^ 2 - 2 * κ * ρ ^ 2 =
        2 * κ * ρ ^ 2 * (‖z‖ ^ 2 - 1) := by
      linear_combination ρ ^ 2 * ‖z‖ ^ 2 * Real.mul_self_sqrt (by positivity : 0 ≤ 2 * κ)
    rw [h12, abs_mul, abs_of_nonneg (by positivity)]
  refine (norm_spinorVector_sub_le (by simp [hT.direction_eq p hp]) hρ (hφ.trans
    (div_le_div_of_nonneg_right (le_abs_self C) hρ0.le)) h8 h9).trans ?_
  have hE := Real.exp_pos (-(c * ρ * ‖p.2‖))
  generalize Real.exp (-(c * ρ * ‖p.2‖)) = E at h7 hE ⊢
  have h10 : 2 * κ * ρ ^ 2 * |‖z‖ ^ 2 - 1| ≤ 6 * κ * (1 + B * (ρ ^ 2 * E)) := by
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
    field_simp
    ring
  have h11 : 0 ≤ |C| * (4 * √(2 * κ) + |C|) := by positivity
  have h12 : 0 ≤ ρ ^ 2 * E := by positivity
  have h13 : 1 + B * (ρ ^ 2 * E) ≤ (1 + B) * (1 + ρ ^ 2 * E) := by nlinarith
  have h14 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ 6 * κ)
  have h15 := le_mul_of_one_le_right h11 (le_add_of_nonneg_right h12)
  linarith

/-- The vector of a spinor near the vortex. -/
private theorem exists_norm_sub_le_vortex [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B) (hκ : 0 < κ) {f : ℂ → ℝ}
    (hf : IsProfile κ f) {M : ℝ} (hM : 0 ≤ M) (C : ℝ) : ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧
      ∀ ρ : ℝ, 1 ≤ ρ → ∀ t y, ∀ μ ∈ Icc 0 M, ∀ φ : ℍ[ℝ],
        ‖φ - √μ • vortexSpinor κ f ρ σ B t y‖ ≤ C / ρ →
          ‖spinorVector (direction he u y) φ - (2 * κ * ρ ^ 2 * μ) • v t y‖ ≤
            D * (1 + ρ ^ 2 * Real.exp (-(c * ρ * ‖σ t y‖))) := by
  obtain ⟨L, c, hL⟩ := hf.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  have hL0 := hL.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  obtain ⟨S, hS⟩ : ∃ S, S = (√(2 * κ) + √(κ / 2)) * (L ^ 2 * K) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  refine ⟨c, M * (5 * κ * L ^ 4 * K ^ 2) + |C| * (2 * (√M * S) + |C|), hL.pos, by positivity,
    fun ρ hρ t y μ hμ φ hφ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h1 := norm_vortexSpinor_le (κ := κ) hL hK hρ t y
  have h2 := norm_vortexSpinor_mul_sub_le hκ hL hK hρ hn1 hv1 hσ.imQ_mul hσ.imQ_mul_spinor t y
  rw [← hS] at h1
  rw [← mul_assoc c] at h2
  generalize vortexSpinor κ f ρ σ B t y = ψ at hφ h1 h2
  have h3 : ‖√μ • ψ‖ ≤ √M * S * ρ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg μ), mul_assoc]
    exact mul_le_mul (Real.sqrt_le_sqrt hμ.2) h1 (norm_nonneg _) (Real.sqrt_nonneg M)
  have h4 : ‖√μ • ψ * imQ (direction he u y) * star (√μ • ψ) -
      imQ ((2 * κ * ρ ^ 2 * μ) • v t y)‖ ≤
        M * (5 * κ * L ^ 4 * K ^ 2 * ρ ^ 2 * Real.exp (-(c * ρ * ‖σ t y‖))) := by
    have h5 : imQ ((2 * κ * ρ ^ 2 * μ) • v t y) = μ • (2 * κ * ρ ^ 2) • imQ (v t y) := by
      rw [smul_smul, mul_comm μ]
      exact map_smul imQCLM _ _
    rw [h5, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      Real.mul_self_sqrt hμ.1, ← smul_sub, norm_smul, Real.norm_of_nonneg hμ.1]
    exact mul_le_mul hμ.2 h2 (norm_nonneg _) hM
  refine (norm_spinorVector_sub_le (hn1 y) hρ (hφ.trans
    (div_le_div_of_nonneg_right (le_abs_self C) hρ0.le)) h3 h4).trans ?_
  have hE : 0 ≤ ρ ^ 2 * Real.exp (-(c * ρ * ‖σ t y‖)) := by positivity
  have h5 := mul_nonneg (by positivity : 0 ≤ |C| * (2 * (√M * S) + |C|)) hE
  have h6 : 0 ≤ M * (5 * κ * L ^ 4 * K ^ 2) := by positivity
  linarith

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- The distance from the core of a tube, continued to the manifold. -/
private theorem exists_radius (T : LinearTube e) : ∃ (s : Y → ℝ) (C : ℝ),
    (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → s (T p) = ‖p.2‖) ∧
      ∀ a, 0 < a → Integrable (fun y => Real.exp (-(a * s y))) (frameVolume e) ∧
        ∫ y, Real.exp (-(a * s y)) ∂frameVolume e ≤ C / a ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  have hr := T.radius_pos
  set s : Y → ℝ := fun y => T.radius + T.extend (fun p => ‖p.2‖ - T.radius) y with hs
  have h1 (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : s (T p) = ‖p.2‖ := by
    simp only [hs, T.extend_apply (f := fun p => ‖p.2‖ - T.radius) (fun _ _ => rfl) hp]
    ring
  have h2 (y : Y) (hy : y ∉ T.image T.radius) : s y = T.radius := by
    simp only [hs, T.extend_eq_zero hy, add_zero]
  have h3 (a : ℝ) (ha : a ≤ T.radius) : {y | s y < a} = T.image a := by
    ext y
    by_cases hy : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [T.apply_mem_image hp ha, mem_ofPred_eq, h1 p hp]
    · exact iff_of_false (fun h => ha.not_gt (h2 y hy ▸ h))
        fun h => hy (image_mono (fun p hp => lt_of_lt_of_le hp ha) h)
  have h0 (y : Y) : 0 ≤ s y := by
    by_cases hy : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := hy
      exact (h1 p hp).symm ▸ norm_nonneg _
    · exact (h2 y hy).symm ▸ hr.le
  have h4 : Measurable s := by
    refine measurable_of_Iio fun a => ?_
    rcases le_or_gt a T.radius with ha | ha
    · exact (congrArg MeasurableSet (h3 a ha)).mpr (T.isOpen_image he ha).measurableSet
    · refine MeasurableSet.univ.congr (eq_univ_of_forall fun y => ?_).symm
      by_cases hy : y ∈ T.image T.radius
      · obtain ⟨p, hp, rfl⟩ := hy
        exact (h1 p hp).trans_lt (lt_trans hp ha)
      · exact (h2 y hy).trans_lt ha
  obtain ⟨V, hV⟩ : ∃ V, V = (frameVolume e).real univ := ⟨_, rfl⟩
  have h5 (a : ℝ) (ha : 0 < a) : (frameVolume e).real {y | s y < a} ≤
      (T.period * Real.pi + V / T.radius ^ 2) * a ^ 2 := by
    rcases le_or_gt a T.radius with har | har
    · have h6 := T.integral_image he (f := fun _ => 1) continuous_const har
      simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
        sub_zero, measureReal_def, Complex.volume_ball] at h6
      rw [h3 a har, measureReal_def, h6, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal ha.le, ENNReal.coe_toReal, NNReal.coe_real_pi, add_mul, mul_assoc,
        mul_comm Real.pi]
      exact le_add_of_nonneg_right (by rw [hV]; positivity)
    · refine (measureReal_mono (subset_univ _)).trans ?_
      rw [← hV, add_mul, div_mul_eq_mul_div]
      refine le_add_of_nonneg_of_le (by have := T.period_pos; positivity) ?_
      rw [le_div_iff₀ (by positivity)]
      gcongr
      exact hV ▸ measureReal_nonneg
  refine ⟨s, 2 * (T.period * Real.pi + V / T.radius ^ 2), h1, fun a ha => ⟨?_,
    integral_exp_neg_le h4 h0 ha h5⟩⟩
  refine .of_bound (by fun_prop) 1 (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [h0 y]

/-- The mass of the spinor at one end. -/
private theorem exists_integral_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsTransverseSection he u v σ) (hs : IsSteady e σ)
    (hσ' : IsNormalSection he u v Ω σ P B) (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f)
    {μ : ℝ → Y → ℝ} {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ t y, μ t y ∈ Icc 0 M) {ι : Type*} [Finite ι]
    {T : ι → LinearTube e} (hT : ∀ i t, (T i).IsAdapted he u (v t) 0)
    (hμT : ∀ i t (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → μ t (T i p) = 1) {m : ι → ℕ} {ν : ι → ℝ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} (hς : ς = 1 ∨ ς = -1) {S₀ : ℝ}
    (ha : ∀ i, 1 < m i → IsSheets (T i).period (ς * ν i * (T i).period) S₀ (a i)) (S ε C : ℝ)
    {τ : ℝ} (hτ : 0 < τ) : ∃ C', ∀ᶠ ρ in atTop, ∀ {K : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {E : Set Y},
      (∀ i, 1 < m i → ∃ g,
        IsNearPotential κ ρ (T i).period (ς * ν i * (T i).period) S ε (sheetPolynomial ρ (a i)) g ∧
        IsEndVortex κ ρ S (sheetPolynomial ρ (a i)) g ∧
        IsNearTubeField he u (T i) κ (ν i) ρ (C / ρ) K
          {q | S < ς * q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius}
          (fun b => sheetPolynomial ρ (a i) (ς * b)) (fun b => g (ς * b)) A φ) →
      MeasurableSet E → ∀ t, ρ ^ τ ≤ t →
      (∀ y ∈ E, (∀ i, 1 < m i → y ∉ (T i).image ((T i).radius / 2)) →
        ‖φ (ς * t) y - √(μ (ς * t) y) • vortexSpinor κ f ρ σ B (ς * t) y‖ ≤ C / ρ) →
      ∫ y in E, ‖spinorVector (direction he u y) (φ (ς * t) y) -
        (2 * κ * ρ ^ 2 * μ (ς * t) y) • v (ς * t) y‖ ∂frameVolume e ≤ C' := by
  cases nonempty_fintype ι
  have := isFiniteMeasure_frameVolume he
  obtain ⟨c, D, hc, hD, h1⟩ := exists_norm_sub_le_vortex hn hn1 hv.toHasBoundedDerivs hv1 hσ' hκ hf
    hM C
  obtain ⟨I, δ, hI, hδ, h2⟩ := hσ.exists_integral_exp_le hs hv hn1 hv1 hc
  choose c' D' hc' hD' h3 using fun i => exists_norm_sub_le_tube (hT i 0) hκ hς (m i) (ν i) S ε C hτ
  choose s J hsT hJ using fun i => exists_radius (he := he) (T i)
  obtain ⟨V, hV⟩ : ∃ V, V = (frameVolume e).real univ := ⟨_, rfl⟩
  have hςς (t : ℝ) : ς * (ς * t) = t := by obtain rfl | rfl := hς <;> ring
  refine ⟨D * (V + I) + ∑ i, D' i * (V + J i / c' i ^ 2), ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop hτ).eventually_gt_atTop S,
    (tendsto_pow_mul_exp_neg_mul_rpow hτ hδ 1).eventually_le_const one_pos,
    eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => h3 i (ha i hi)]
      with ρ hρ hρS hρδ h3 K A φ E hA hE t ht hφ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have ht' : |ς * t| = t := by
    have h4 : 0 ≤ t := (Real.rpow_nonneg hρ0.le τ).trans ht
    obtain rfl | rfl := hς <;> simp [abs_of_nonneg h4]
  -- the bound
  set G : Y → ℝ := fun y => D * (1 + ρ ^ 2 * Real.exp (-(c * ρ * ‖σ (ς * t) y‖))) +
    ∑ i, D' i * (1 + ρ ^ 2 * Real.exp (-(c' i * ρ * s i y))) with hG
  have hG1 (y : Y) : 0 ≤ D * (1 + ρ ^ 2 * Real.exp (-(c * ρ * ‖σ (ς * t) y‖))) := by positivity
  have hG2 (y : Y) (i : ι) : 0 ≤ D' i * (1 + ρ ^ 2 * Real.exp (-(c' i * ρ * s i y))) := by
    have := hD' i
    positivity
  have hle (y : Y) (hy : y ∈ E) : ‖spinorVector (direction he u y) (φ (ς * t) y) -
      (2 * κ * ρ ^ 2 * μ (ς * t) y) • v (ς * t) y‖ ≤ G y := by
    by_cases h4 : ∀ i, 1 < m i → y ∉ (T i).image ((T i).radius / 2)
    · exact (h1 ρ hρ (ς * t) y _ (hμ _ _) _ (hφ y hy h4)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hG2 y i))
    · push Not at h4
      obtain ⟨i, hi, p, hp : ‖p.2‖ < (T i).radius / 2, rfl⟩ := h4
      have hr := (T i).radius_pos
      obtain ⟨g, hg, hgv, hgA⟩ := hA i hi
      have h5 := h3 i hi g hg hgv hgA t p ht ⟨(hρS.trans_le ht).trans_eq (hςς t).symm,
        by linarith⟩ (by linarith)
      rw [(hT i 0).field_eq p (by linarith), ← (hT i (ς * t)).field_eq p (by linarith),
        ← hsT i p (by linarith)] at h5
      rw [hμT i _ p (by linarith), mul_one]
      exact h5.trans ((Finset.single_le_sum (f := fun j => D' j * (1 + ρ ^ 2 *
        Real.exp (-(c' j * ρ * s j (T i p))))) (fun j _ => hG2 _ j) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left (hG1 _)))
  -- its integral
  have hσc : Continuous (σ (ς * t)) :=
    hσ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have i1 : Integrable (fun y => Real.exp (-(c * ρ * ‖σ (ς * t) y‖))) (frameVolume e) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have i2 (i : ι) := hJ i (c' i * ρ) (mul_pos (hc' i) hρ0)
  have i3 : Integrable (fun y => D * (1 + ρ ^ 2 * Real.exp (-(c * ρ * ‖σ (ς * t) y‖))))
      (frameVolume e) := ((integrable_const 1).add (i1.const_mul _)).const_mul D
  have i4 (i : ι) : Integrable (fun y => D' i * (1 + ρ ^ 2 * Real.exp (-(c' i * ρ * s i y))))
      (frameVolume e) := ((integrable_const 1).add ((i2 i).1.const_mul _)).const_mul (D' i)
  have i5 : Integrable G (frameVolume e) := i3.add (integrable_finsetSum _ fun i _ => i4 i)
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) i5.integrableOn
    (ae_restrict_of_forall_mem hE hle)).trans ((setIntegral_le_integral i5 (.of_forall fun y =>
      add_nonneg (hG1 y) (Finset.sum_nonneg fun i _ => hG2 y i))).trans ?_)
  rw [hG, integral_add i3 (integrable_finsetSum _ fun i _ => i4 i), integral_finsetSum _
    fun i _ => i4 i]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · rw [integral_const_mul, integral_add (integrable_const 1) (i1.const_mul _), integral_const_mul]
    have h4 := h2 ρ (ς * t) hρ0 (by
      rw [pow_one, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hρδ
      rw [ht']
      exact hρδ.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hδ.le)))
    rw [le_div_iff₀' (by positivity)] at h4
    exact mul_le_mul_of_nonneg_left (add_le_add (le_of_eq (by simp [hV])) h4) hD
  · rw [integral_const_mul, integral_add (integrable_const 1) ((i2 i).1.const_mul _),
      integral_const_mul]
    have h4 := (i2 i).2
    have h5 := hc' i
    rw [le_div_iff₀' (by positivity)] at h4
    refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq (by simp [hV])) ?_) (hD' i)
    exact (le_div_iff₀ (by positivity)).2 (le_of_eq_of_le (by ring) h4)

/-- **The mass of the spinor** of approximate solutions along a surface is bounded at late times. -/
theorem StillSet.HasSurface.exists_integral_norm_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {J : Type*} {N : StillSet he u J}
    {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {ι : Type*} [Finite ι] {T : ι → LinearTube e}
    {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
    {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f)
    {S l r ε₀ ε K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} (hr : ∀ i, 2 * r ≤ (T i).radius)
    (hσ : IsTransverseSection he u v σ) (hs : IsSteady e σ) (hσ' : IsNormalSection he u v
      (simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) σ P B)
    {τ : ℝ} (hτ : 0 < τ) (C : ℝ) : ∃ C' ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ A φ : ℝ → Y → ℍ[ℝ],
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r (C / ρ) ε₀ ε K f σ P B a a' A φ →
      ∀ t, ρ ^ τ ≤ |t| → ∫ y in (interior N.carrier)ᶜ, ‖spinorVector (direction he u y) (φ t y) -
        (2 * κ * ρ ^ 2 * μ t y) • v t y‖ ∂frameVolume e ≤ C' := by
  obtain ⟨S₀, hS₀⟩ := h.exists_isSheets fun i => (h.disjoint_domain i).mono_left subset_union_left
  obtain ⟨M, hM⟩ := h.isSteady_length.exists_norm_le []
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  have hμ' (t : ℝ) (y : Y) : μ t y ∈ Icc 0 |M| :=
    ⟨hc.le.trans (hμ t y), (le_abs_self _).trans ((hM t y).trans (le_abs_self M))⟩
  have h1 := exists_integral_le (ς := -1) hn hn1 h.isSteady_field h.dotProduct_self hσ hs hσ' hκ hf
    (abs_nonneg M) hμ' h.isAdapted h.length_eq_one (.inr rfl) (fun i hi => (hS₀ i).1 hi) S ε C hτ
  have h2 := exists_integral_le (ς := 1) hn hn1 h.isSteady_field h.dotProduct_self hσ hs hσ' hκ hf
    (abs_nonneg M) hμ' h.isAdapted h.length_eq_one (.inl rfl) (fun i hi => (hS₀ i).2.1 hi) S ε C hτ
  obtain ⟨C₁, h1⟩ := h1
  obtain ⟨C₂, h2⟩ := h2
  obtain ⟨ρ₀, h3⟩ := eventually_atTop.1 ((h1.and h2).and
    ((tendsto_rpow_atTop hτ).eventually_ge_atTop |S + l|))
  have himage (i : ι) (y : Y) (hy : y ∉ (T i).image ((T i).radius / 2)) :
      y ∉ (T i).image r ∧ y ∉ (T i).image (1 / 2 * (T i).radius) :=
    ⟨fun h => hy (image_mono (fun p hp => lt_of_lt_of_le hp
      (show r ≤ (T i).radius / 2 by linarith [hr i])) h), by rwa [one_div, inv_mul_eq_div]⟩
  refine ⟨max C₁ C₂, ρ₀, fun ρ hρ A φ hφ t ht => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h3 ρ hρ
  have h4 := abs_le.1 (h3.trans ht)
  have hE := (isOpen_interior (s := N.carrier)).measurableSet.compl
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht h4
    refine le_trans (le_of_eq_of_le ?_ (h2 (K := K) (A := A) (φ := φ) (fun i hi => ?_) hE t ht
      fun y hy hy' => ?_)) (le_max_right _ _)
    · simp only [one_mul]
    · obtain ⟨g, h5, h6, h7⟩ := hφ.exists_right i hi
      exact ⟨g, by simpa using h5, h6, by simpa using h7⟩
    · rw [one_mul]
      exact (hφ.norm_sub_le (t, y) (fun i => ⟨fun hk => (himage i y (hy' i ((hS₀ i).2.2 hk).2.1)).1,
        fun _ h => by linarith, fun hm _ => (himage i y (hy' i hm)).2⟩) hy).2
  · rw [abs_of_nonpos h0] at ht h4
    refine le_trans (le_of_eq_of_le ?_ (h1 (K := K) (A := A) (φ := φ) (fun i hi => ?_) hE (-t) ht
      fun y hy hy' => ?_)) (le_max_left _ _)
    · simp only [neg_mul_neg, one_mul]
    · obtain ⟨g, h5, h6, h7⟩ := hφ.exists_left i hi
      exact ⟨g, by simpa using h5, h6,
        by simpa only [ofReal_neg, ofReal_one, neg_one_mul, lt_neg (a := S)] using h7⟩
    · rw [neg_mul_neg, one_mul]
      exact (hφ.norm_sub_le (t, y) (fun i => ⟨fun hk => (himage i y (hy' i ((hS₀ i).2.2 hk).1)).1,
        fun hm _ => (himage i y (hy' i hm)).2, fun _ h => by linarith⟩) hy).2

end SeibergWitten.VortexEnd
