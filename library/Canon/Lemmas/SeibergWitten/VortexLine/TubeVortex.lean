/-
Solutions near vortices along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.GaugeOfTube
import Canon.Lemmas.SeibergWitten.VortexLine.TubeDegree
import Canon.Lemmas.SeibergWitten.VortexLine.TubeGauge

/-!
# The gauge of a vortex along a closed orbit

If the spinor of a solution has nearly the length of a radial vortex in a tube about a closed orbit,
then the solution is near this vortex in a suitable gauge.

## Main results

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_forall_gauge`: this statement.
-/

open Complex Set Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexSurface StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}

/-- Complex multiplication of the parts `α` in a tube. -/
theorem spinorSMul_eq_smul {q φ : ℍ[ℝ]} {c w : ℂ} {N j k : ℝ} (hq : q = ⟨0, 0, j, k⟩)
    (hφ : φ = ⟨0, 0, w.re, -w.im⟩) (h : c * ⟨j, -k⟩ = N * w) :
    spinorSMul ![-1, 0, 0] c q = N • φ := by
  have h1 := congrArg re h
  have h2 := congrArg im h
  have h3 : q.re = 0 ∧ q.imI = 0 ∧ q.imJ = j ∧ q.imK = k := by simp [hq]
  have h4 : φ.re = 0 ∧ φ.imI = 0 ∧ φ.imJ = w.re ∧ φ.imK = -w.im := by simp [hφ]
  simp at h1 h2
  ext <;> simp [spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, h3, h4] <;> linarith

/-- **The gauge transformation near a vortex along a closed orbit.** -/
theorem LinearTube.IsAdapted.exists_forall_gauge {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (hκ : 0 < κ) {d : ℕ} {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hP : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (K : ℝ) {η δ : ℝ} (hη : 0 < η)
    (hηT : 2 * η ≤ T.radius) (hδ : 0 < δ) : ∃ ε ρ₀ : ℝ, 0 < ε ∧ ∀ ρ r : ℝ, ρ₀ ≤ ρ →
      r = 2 * κ * ρ ^ 2 → ∀ x, IsBoundedSolution he u v b K r x →
      (∀ p : ℝ × ℂ, ‖p.2‖ < 2 * η →
        |‖alphaPath he u v (fun _ => x) 0 (T p)‖ - (ρ * ‖p.2‖) ^ d * Real.exp (g (ρ * p.2))| ≤ ε) →
      ∃ c : ℝ × ℂ → ℂ, ContDiffOn ℝ ∞ c {p | ‖p.2‖ < 2 * η} ∧
        (∀ t z, c (t + T.period, z) = c (t, z)) ∧ (∀ p, ‖p.2‖ < 2 * η → ‖c p‖ = 1) ∧
        (∀ p, η ≤ ‖p.2‖ → ‖p.2‖ < 2 * η → spinorSMul (direction he u (T p)) (c p)
          (alphaPath he u v (fun _ => x) 0 (T p)) = ‖alphaPath he u v (fun _ => x) 0 (T p)‖ •
            orbitSpinor ((p.2 / ‖p.2‖) ^ d)) ∧
        ∀ γ ∈ gaugeGroup Y, (∀ p, ‖p.2‖ < 2 * η → γ (T p) = c p) → ∀ p : ℝ × ℂ, ‖p.2‖ < 2 * η →
          ‖extendedSection (0, gaugeField he u γ (x.1, √r • x.2)) (T p) -
            pairValue !₂[ρ * realConnection g (ρ * p.2),
              ρ * √(2 * κ) * ((ρ * p.2) ^ d * Real.exp (g (ρ * p.2)))] 0‖ ≤ δ * ρ := by
  obtain ⟨K', hK'⟩ := hT.exists_isTubeSolution hκ hdir K
  obtain ⟨N, hN⟩ : ∃ N, ∀ t, |T.rotation t| ≤ N := by
    obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T.period)
      T.contDiff_rotation.continuous.continuousOn
    refine ⟨N, fun t => ?_⟩
    obtain ⟨s, hs, h⟩ := Function.Periodic.exists_mem_Ico₀ T.rotation_add T.period_pos t
    rw [h]
    exact hN s ⟨hs.1, hs.2.le⟩
  set δ' := δ / (2 * (2 + √(2 * κ)))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨ε, ρ₀, hε, hρ₀, h⟩ := VortexLine.exists_forall_gauge hκ hg hP |K'| T.period_pos
    T.contDiff_rotation.continuous T.contDiff_shear.continuous T.rotation_add T.shear_add hη hδ'
  refine ⟨ε, max (max ρ₀ 1) ((N + 2 * √(2 * κ) * (1 + |K'|)) / δ), hε,
    fun ρ r hρ hr x hx hxα => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ2, hρ1⟩, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  have hsol := (hK' ρ r hρ1 hr x hx.isPath hx.norm_alpha_sq_le hx.norm_beta_sq_le
    hx.gradientNorm_alpha_sq_le hx.gradientNorm_beta_le).mono (d' := 2 * η * ρ) hρ0
      (le_abs_self K') (abs_nonneg K') (mul_le_mul_of_nonneg_right hηT hρ0.le)
  have hz {z : ℂ} (hz : ‖z‖ < 2 * η * ρ) : ‖z / ρ‖ < 2 * η := by
    rwa [norm_div, norm_real, Real.norm_of_nonneg hρ0.le, div_lt_iff₀ hρ0]
  obtain ⟨c, hc, hcl, h1⟩ := h ρ hρ2 _ _ _ _ hsol (fun t z h2 => by
    have h3 := T.apply_add_int_mul (p := (t, z / ρ)) 1 ((hz h2).trans_le hηT)
    rw [Int.cast_one, one_mul] at h3
    simp only [lineForm, planeForm, firstSection, h3, T.rotation_add, and_self]) fun t z h2 => by
      rw [← (hT.norm_letters (x := x) hρ0
        (h2.trans_le (mul_le_mul_of_nonneg_right hηT hρ0.le))).1]
      have h3 := hxα (t, z / ρ) (hz h2)
      rwa [mul_div_cancel₀ _ hρ', norm_div, norm_real, Real.norm_of_nonneg hρ0.le,
        mul_div_cancel₀ _ hρ0.ne'] at h3
  have hz' {z : ℂ} (h : ‖z‖ < 2 * η) : ‖(ρ * z : ℂ)‖ < 2 * η * ρ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, mul_comm]
    exact mul_lt_mul_of_pos_right h hρ0
  refine ⟨fun p => c p.1 (ρ * p.2), ?_, fun t z => hcl _ _, fun p hp => (h1 p.1 _ (hz' hp)).1,
    fun p hp hp' => ?_, fun γ hγ hγc p hp => ?_⟩
  · exact hc.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      fun p hp => hz' hp
  · have h2 := (h1 p.1 _ (hz' hp')).2.1 (by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, mul_comm]
      exact mul_le_mul_of_nonneg_left hp hρ0.le)
    have h3 : T (p.1, ρ * p.2 / ρ) = T p := by rw [mul_div_cancel_left₀ _ hρ']
    have h4 := (hT.norm_letters (x := x) (t := p.1) hρ0
      ((hz' hp').trans_le (mul_le_mul_of_nonneg_right hηT hρ0.le))).1
    rw [h3] at h4
    have h5 : (ρ * p.2 : ℂ) / ‖(ρ * p.2 : ℂ)‖ = p.2 / ‖p.2‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, ofReal_mul, mul_div_mul_left _ _ hρ']
    rw [← h4, h5, firstSection, h3] at h2
    rw [hT.direction_eq p (hp'.trans_le hηT)]
    exact spinorSMul_eq_smul (hT.alphaPath_eq (hp'.trans_le hηT) x) rfl h2
  · set w := gaugeField he u γ (x.1, √r • x.2)
    have h2 := T.norm_extendedSection_sub_le hρ0 w p.1 (ρ * p.2) (realConnection g (ρ * p.2))
      (ρ * √(2 * κ) * ((ρ * p.2) ^ d * Real.exp (g (ρ * p.2))))
    rw [mul_div_cancel_left₀ _ hρ'] at h2
    refine h2.trans ?_
    obtain ⟨h3, -, h4, h5, h6⟩ := h1 p.1 _ (hz' hp)
    have hz1 : ‖(ρ * p.2 : ℂ) / ρ‖ < T.radius := by
      rw [mul_div_cancel_left₀ _ hρ']
      linarith
    have h7 : |T.lineForm w ρ p.1 (ρ * p.2)| ≤ δ' * ρ := by
      have h8 := LinearTube.lineForm_gaugeField (he := he) (u := u) (x := x) hγ hρ0 hηT hγc
        (hz' hp) (t := p.1)
      rw [← h8, norm_real] at h6
      exact h6
    have h8 : ‖T.planeForm w ρ p.1 (ρ * p.2) - realConnection g (ρ * p.2)‖ ≤ δ' := by
      have h9 := LinearTube.planeForm_gaugeField (he := he) (u := u) (x := x) hγ hρ0 hηT hγc
        (hz' hp) (t := p.1)
      rw [← h9] at h5
      exact h5
    have hr1 : √r = ρ * √(2 * κ) := by
      rw [hr, Real.sqrt_mul' _ (sq_nonneg ρ), Real.sqrt_sq hρ0.le, mul_comm]
    have hγ1 : γ (T (p.1, ρ * p.2 / ρ)) = c p.1 (ρ * p.2) := by
      rw [mul_div_cancel_left₀ _ hρ']
      exact hγc p hp
    have h9 : ‖T.firstSection w ρ p.1 (ρ * p.2) -
        ρ * √(2 * κ) * ((ρ * p.2) ^ d * Real.exp (g (ρ * p.2)))‖ ≤ √(2 * κ) * δ' * ρ := by
      have h10 : T.firstSection (x.1, √r • x.2) ρ p.1 (ρ * p.2) =
          √r * T.firstSection x ρ p.1 (ρ * p.2) := by
        apply Complex.ext <;> simp [firstSection]
      rw [hT.firstSection_gaugeField hz1, hγ1, h10, hr1]
      have h11 : c p.1 (ρ * p.2) * ((ρ * √(2 * κ) : ℝ) * T.firstSection x ρ p.1 (ρ * p.2)) -
          ρ * √(2 * κ) * ((ρ * p.2) ^ d * Real.exp (g (ρ * p.2))) = (ρ * √(2 * κ) : ℝ) *
            (c p.1 (ρ * p.2) * T.firstSection x ρ p.1 (ρ * p.2) -
              ((ρ * p.2) ^ d * Real.exp (g (ρ * p.2)))) := by
        push_cast
        ring
      rw [h11, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ρ * √(2 * κ))
      linarith
    have h10 : ‖T.secondSection w ρ p.1 (ρ * p.2)‖ / ρ ≤ √(2 * κ) * (1 + |K'|) := by
      have h10 : T.secondSection (x.1, √r • x.2) ρ p.1 (ρ * p.2) =
          √r * T.secondSection x ρ p.1 (ρ * p.2) := by
        apply Complex.ext <;> simp [secondSection] <;> ring
      have h11 : ‖T.secondSection x ρ p.1 (ρ * p.2)‖ ≤ 1 + |K'| := by
        have h12 := hsol.norm_second_sq_le p.1 _ (hz' hp)
        have h13 : |K'| / ρ ^ 2 ≤ |K'| := div_le_self (abs_nonneg K') (one_le_pow₀ hρ1)
        refine abs_le_of_sq_le_sq' (h12.trans ?_) (by positivity) |>.2
        have h14 : |K'| * (1 - ‖T.firstSection x ρ p.1 (ρ * p.2)‖ ^ 2 + |K'| / ρ ^ 2) ≤
            |K'| * (1 + |K'|) := mul_le_mul_of_nonneg_left
          (by linarith [sq_nonneg ‖T.firstSection x ρ p.1 (ρ * p.2)‖]) (abs_nonneg K')
        nlinarith [abs_nonneg K']
      rw [hT.secondSection_gaugeField hz1, hγ1, h10, hr1, norm_mul, h3, one_mul, norm_mul,
        norm_real, Real.norm_of_nonneg (by positivity), mul_assoc, mul_div_cancel_left₀ _ hρ0.ne']
      exact mul_le_mul_of_nonneg_left h11 (Real.sqrt_nonneg _)
    have h11 : |T.lineForm w ρ p.1 (ρ * p.2) + T.rotation p.1 / 2| ≤ δ' * ρ + N / 2 := by
      refine (abs_add_le _ _).trans (add_le_add h7 ?_)
      rw [abs_div, abs_two]
      linarith [hN p.1]
    have h12 : δ' * (2 + √(2 * κ)) = δ / 2 := by
      simp only [δ']
      field_simp
    have h13 := mul_le_mul_of_nonneg_left h8 hρ0.le
    rw [div_le_iff₀ hδ] at hρ3
    nlinarith

end SeibergWitten.VortexLine
