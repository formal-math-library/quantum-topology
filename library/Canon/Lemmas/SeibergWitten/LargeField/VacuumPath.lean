/-
Vacua along a path of frames and fields.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.Solution
import Canon.Lemmas.SeibergWitten.LargeField.VacuumFrame

/-!
# Vacua along a path of frames and fields

The frames of a three-manifold and a field without divergence depend smoothly on the time, and near
the zeros of the field they change by constant factors only.  Then a smooth family of quaternions
turns and scales the field at one time to the field at the other times.  So it takes the vacua at
one time to vacua at the other times, if the connections are changed by a smooth family of one-forms
that vanish near the zeros.

## Main results

* `SeibergWitten.LargeField.exists_mul_mul_star_eq`: a moving vector is turned and scaled.
* `SeibergWitten.LargeField.exists_isVacuumAt_mul`: the vacua.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

/-- The part of the velocity `p` of a vector `q` that is not radial, as a rotation. -/
theorem add_mul_sub_mul_eq {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) (h0 : q ≠ 0) :
    p + q * ((-(1 / 4) * (‖q‖ ^ 2)⁻¹) • (p * q - q * p)) -
      (-(1 / 4) * (‖q‖ ^ 2)⁻¹) • (p * q - q * p) * q = (⟪q, p⟫ / ‖q‖ ^ 2) • q := by
  have h1 : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  refine smul_right_injective _ h1 ?_
  simp only [mul_smul_comm, smul_mul_assoc]
  simp only [smul_sub, smul_add, smul_smul]
  rw [mul_left_comm, mul_inv_cancel₀ h1, mul_div_cancel₀ _ h1, mul_one, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', hq, Quaternion.inner_def]
  ext <;> simp [hp, hq] <;> ring

/-- A path of unit quaternions that turns with the velocity of a moving vector. -/
theorem hasDerivAt_smul_star_mul {V r : ℝ → ℍ[ℝ]} {V' : ℍ[ℝ]} {s : ℝ} (h : (V s).re = 0)
    (h0 : V s ≠ 0) (hV : HasDerivAt V V' s) (hV' : V'.re = 0)
    (hr : HasDerivAt r ((-(1 / 4) * (‖V s‖ ^ 2)⁻¹) • (V' * V s - V s * V') * r s) s) :
    HasDerivAt (fun s => ‖V s‖⁻¹ • (star (r s) * (V s * r s))) 0 s := by
  have h1 := add_mul_sub_mul_eq hV' h h0
  have h2 : ((-(1 / 4) * (‖V s‖ ^ 2)⁻¹) • (V' * V s - V s * V')).re = 0 := by
    simp [h, hV', mul_comm]
  set γ := (-(1 / 4) * (‖V s‖ ^ 2)⁻¹) • (V' * V s - V s * V')
  have h3 : ‖V s‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h4 := (hV.norm_sq.sqrt (pow_ne_zero 2 h3)).fun_inv (by simpa using h0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h4
  have h5 : V' * r s + V s * (γ * r s) =
      γ * (V s * r s) + (⟪V s, V'⟫ / ‖V s‖ ^ 2) • (V s * r s) := by
    rw [← smul_mul_assoc, ← h1]
    noncomm_ring
  refine (h4.fun_smul (FarTopology.InstantonClosed.hasDerivAt_star_mul h2 hr
    ((hV.fun_mul hr).congr_deriv h5))).congr_deriv ?_
  rw [mul_smul_comm, smul_smul, ← add_smul]
  convert zero_smul ℝ _
  field_simp
  ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **A moving vector is turned** by a smooth family of unit quaternions. -/
theorem exists_unit_smul_mul_mul_star {V : ℝ → Y → ℍ[ℝ]} (hV : IsSmoothFunctionFamily V)
    (hre : ∀ s y, (V s y).re = 0) {t : ℝ} (h0 : ∀ s y, V t y ≠ 0 → V s y ≠ 0) {m : ℝ → Y → ℝ}
    (hm : IsSmoothFunctionFamily m)
    (h : ∀ y, V t y = 0 → ∀ᶠ z in 𝓝 y, ∀ s, V s z = m s z • V t z) :
    ∃ r : ℝ → Y → ℍ[ℝ], IsSmoothFunctionFamily r ∧ (∀ y, r t y = 1) ∧
      (∀ s y, ‖V t y‖ • V s y = ‖V s y‖ • (r s y * V t y * star (r s y))) ∧
      ∀ y, V t y = 0 → ∀ᶠ z in 𝓝 y, ∀ s, r s z = 1 := by
  set V' : ℝ → Y → ℍ[ℝ] := fun s y => deriv (fun s => V s y) s
  have hV' : IsSmoothFunctionFamily V' := hV.deriv
  have hVV (s : ℝ) (y : Y) : HasDerivAt (fun s => V s y) (V' s y) s :=
    (hV.differentiableAt y s).hasDerivAt
  have hre' (s : ℝ) (y : Y) : (V' s y).re = 0 := by
    have h1 (q : ℍ[ℝ]) : innerSL ℝ 1 q = q.re := by simp [Quaternion.inner_def]
    rw [← h1]
    refine ((innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt s (hVV s y)).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact (h1 _).trans (hre s y)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → Y → ℍ[ℝ], ∀ s y, γ s y =
      (-(1 / 4) * (‖V s y‖ ^ 2)⁻¹) • (V' s y * V s y - V s y * V' s y) := ⟨_, fun _ _ => rfl⟩
  have hγ0 (y : Y) (hy : V t y = 0) : ∀ᶠ z in 𝓝 y, ∀ s, γ s z = 0 := by
    filter_upwards [h y hy] with z hz s
    have h2 : V' s z = deriv (fun s => m s z) s • V t z := (hVV s z).unique
      (((hm.differentiableAt z s).hasDerivAt.smul_const (V t z)).congr_of_eventuallyEq
        (.of_forall hz))
    rw [hγ, h2, hz s, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (m s z), sub_self, smul_zero]
  have hγs : IsSmoothFunctionFamily γ := by
    have hmul {f g : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f)
        (hg : IsSmoothFunctionFamily g) : IsSmoothFunctionFamily fun s y => f s y * g s y :=
      isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf hg
    rintro ⟨s, y⟩
    by_cases hy : V t y = 0
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hγ0 y hy)] with p hp using hp p.1
    · exact ((contMDiffAt_const.mul ((((contDiff_norm_sq ℝ).comp_contMDiff hV).contMDiffAt).inv₀
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 s y hy))))).smul
          ((hmul hV' hV).sub (hmul hV hV')).contMDiffAt).congr_of_eventuallyEq
            (.of_forall fun p => hγ p.1 p.2)
  obtain ⟨r, hr, hr0, hr1, hr'⟩ := FarTopology.InstantonClosed.exists_unitSolution
    (c := fun s y => γ (s + t) y) (ContMDiff.comp (g := fun p : ℝ × Y => γ p.1 p.2) hγs
      ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd))
    fun s y => by simp [hγ, hre, hre', mul_comm]
  have hrd (s : ℝ) (y : Y) : HasDerivAt (fun s => r (s - t) y) (γ s y * r (s - t) y) s := by
    have := (hr' (s - t) y).comp_sub_const s t
    rwa [sub_add_cancel] at this
  refine ⟨fun s y => r (s - t) y, ContMDiff.comp (g := fun p : ℝ × Y => r p.1 p.2) hr
    ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd), fun y => by simp [hr0],
      fun s y => ?_, fun y hy => (hγ0 y hy).mono fun z hz s => ?_⟩
  · by_cases hy : V t y = 0
    · simp [hy, (h y hy).self_of_nhds s]
    have h1 (s : ℝ) := hasDerivAt_smul_star_mul (hre s y) (h0 s y hy) (hVV s y) (hre' s y)
      (by simpa only [hγ] using hrd s y)
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) s t
    have h3 : r (s - t) y * star (r (s - t) y) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hr1, one_mul,
        Quaternion.coe_one]
    have h4 : ‖V s y‖ ≠ 0 := norm_ne_zero_iff.2 (h0 s y hy)
    rw [sub_self, hr0, star_one, one_mul, mul_one, inv_smul_eq_iff₀ h4] at h2
    have h5 : V s y = r (s - t) y * (star (r (s - t) y) * (V s y * r (s - t) y)) *
        star (r (s - t) y) := by
      rw [← mul_assoc, h3, one_mul, mul_assoc, h3, mul_one]
    conv_lhs => rw [h5, h2]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy), mul_one]
  · have h1 (s : ℝ) : HasDerivAt (fun s => r (s - t) z) 0 s := by simpa [hz] using hrd s z
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) s t
    simpa [hr0] using h2

/-- **A moving vector is turned and scaled** by a smooth family of quaternions. -/
theorem exists_mul_mul_star_eq {V : ℝ → Y → ℍ[ℝ]} (hV : IsSmoothFunctionFamily V)
    (hre : ∀ s y, (V s y).re = 0) {t : ℝ} (h0 : ∀ s y, V t y ≠ 0 → V s y ≠ 0) {m : ℝ → Y → ℝ}
    (hm : IsSmoothFunctionFamily m)
    (h : ∀ y, V t y = 0 → ∀ᶠ z in 𝓝 y, ∀ s, 0 < m s z ∧ V s z = m s z ^ 2 • V t z) :
    ∃ g : ℝ → Y → ℍ[ℝ], IsSmoothFunctionFamily g ∧ (∀ y, V t y ≠ 0 → g t y = 1) ∧
      (∀ s y, g s y * V t y * star (g s y) = V s y) ∧
      ∀ y, V t y = 0 → ∀ᶠ z in 𝓝 y, ∀ s, g s z = (m s z : ℍ[ℝ]) := by
  classical
  obtain ⟨r, hr, hrt, hrV, hr0⟩ := exists_unit_smul_mul_mul_star hV hre h0
    (m := fun s y => m s y ^ 2) (ContMDiff.pow hm 2) fun y hy =>
      (h y hy).mono fun z hz s => (hz s).2
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Y → ℍ[ℝ], ∀ s y, g s y =
      if V t y = 0 then (m s y : ℍ[ℝ]) else √(‖V s y‖ / ‖V t y‖) • r s y := ⟨_, fun _ _ => rfl⟩
  have h1 (c : ℝ) : (c : ℍ[ℝ]) = c • 1 := Algebra.algebraMap_eq_smul_one c
  have hg0 (y : Y) (hy : V t y = 0) : ∀ᶠ z in 𝓝 y, ∀ s, g s z = (m s z : ℍ[ℝ]) := by
    filter_upwards [h y hy, hr0 y hy] with z h2 h3 s
    rw [hg]
    split_ifs with h4
    · rfl
    rw [(h2 s).2, norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h4), norm_pow,
      Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, abs_of_pos (h2 s).1, h3, h1]
  refine ⟨g, ?_, fun y hy => ?_, fun s y => ?_, hg0⟩
  · rintro ⟨s, y⟩
    by_cases hy : V t y = 0
    · have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p : ℝ × Y => m p.1 p.2 • (1 : ℍ[ℝ])) (s, y) := (ContMDiff.smul hm contMDiff_const) _
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hg0 y hy)] with p hp
      rw [hp, h1]
    · have h2 {W : ℝ → Y → ℍ[ℝ]} (hW : IsSmoothFunctionFamily W) (h : W s y ≠ 0) : ContMDiffAt
          (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun p : ℝ × Y => ‖W p.1 p.2‖) (s, y) :=
        ContDiffAt.comp_contMDiffAt (f := fun p : ℝ × Y => W p.1 p.2) (x := (s, y))
          (contDiffAt_norm ℝ h) (hW (s, y))
      have h3 := div_pos (norm_pos_iff.2 (h0 s y hy)) (norm_pos_iff.2 hy)
      have h4 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
          (fun p : ℝ × Y => √(‖V p.1 p.2‖ / ‖V t p.2‖)) (s, y) :=
        ContDiffAt.comp_contMDiffAt (f := fun p : ℝ × Y => ‖V p.1 p.2‖ / ‖V t p.2‖) (x := (s, y))
          (Real.contDiffAt_sqrt h3.ne') ((h2 hV (h0 s y hy)).div₀
            (h2 (isSmoothFunctionFamily_const (hV.contMDiff t)) hy) (norm_ne_zero_iff.2 hy))
      refine (h4.smul (hr (s, y))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually
        ((hV.contMDiff t).continuous.continuousAt.eventually_ne hy)] with p hp
      exact (hg _ _).trans (if_neg hp)
  · rw [hg, if_neg hy, hrt, div_self (norm_ne_zero_iff.2 hy), Real.sqrt_one, one_smul]
  · by_cases hy : V t y = 0
    · simp [hy, ((h y hy).self_of_nhds s).2]
    have h2 := norm_ne_zero_iff.2 hy
    rw [hg, if_neg hy, Quaternion.star_smul, smul_mul_assoc, smul_mul_smul_comm,
      Real.mul_self_sqrt (by positivity), div_eq_inv_mul, mul_smul, ← hrV, inv_smul_smul₀ h2]

variable {f : ℝ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {hf : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f s) univ} {t : ℝ}
  (hA : ∀ i j, IsSmoothFunctionFamily fun s y => frameMatrix (hf t) (f s) y i j)
  {v : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)

include hA hv

/-- The changes of the connections of the vacua are smooth. -/
theorem isSmoothFunctionFamily_spinorMapForm {g : ℝ → Y → ℍ[ℝ]} (hg : IsSmoothFunctionFamily g)
    (k : Fin 3) : IsSmoothFunctionFamily fun s y =>
      spinorMapForm (hf t) (hf s) (g s) (v t) (v s) y k := by
  have hE : IsFrameFamily f := ⟨f t, hf t, hA⟩
  have hmul {p q : ℝ → Y → ℍ[ℝ]} (hp : IsSmoothFunctionFamily p) (hq : IsSmoothFunctionFamily q) :
      IsSmoothFunctionFamily fun s y => p s y * q s y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hp hq
  have h1 : IsSmoothFunctionFamily fun s y => spinorMapDeriv (hf t) (hf s) (g s) y k :=
    (hE.frameDeriv hg k).add (((hmul (hE.spinCoeff hf k) hg).sub (hmul hg (.sum fun j =>
      (hA k j).smul (isSmoothFunctionFamily_const (contMDiff_spinCoeff j))))).const_smul (1 / 2))
  have h2 : IsSmoothFunctionFamily fun s y => ‖g s y‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp_contMDiff hg
  have h3 (j : Fin 3) : IsSmoothFunctionFamily fun (_ : ℝ) =>
      frameCurl (hf t) (fun i y => v t y i) j := isSmoothFunctionFamily_const
    (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi (hf t) (hv.contMDiff t)) j)
  exact (((isSmoothFunctionFamily_bilin (innerSL ℝ) h1 (hmul hg (isSmoothFunctionFamily_const
    (imQCLM.contMDiff.comp (hv.contMDiff t))))).const_smul 2).add (h2.smul (.sum fun j =>
      (hA k j).smul (h3 j)))).sub (contMDiff_pi_space.1 (hE.frameCurl (he := hf) hv) k)

/-- **The vacua of a path of frames and fields**, which changes near the zeros of the fields by
constant factors only. -/
theorem exists_isVacuumAt_mul {u : ℝ → (x : Y) → TangentSpace (𝓡 3) x}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (hf t) (u t)))
    (hn : ∀ y, direction (hf t) (u t) y ⬝ᵥ direction (hf t) (u t) y = 1)
    (hu : ∀ s, direction (hf s) (u s) = direction (hf t) (u t))
    (hdiv : ∀ s y, FrameHodge.codifferential (hf s) (fun i y => v s y i) y = 0)
    (h0 : ∀ s y, v t y ≠ 0 → v s y ≠ 0) (h : ∀ y, v t y = 0 → ∃ μ : ℝ → ℝ, ∀ᶠ z in 𝓝 y, ∀ s,
      0 < μ s ∧ frameMatrix (hf t) (f s) z = μ s • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
        v s z = μ s ^ 2 • v t z) :
    ∃ (g : ℝ → Y → ℍ[ℝ]) (c : ℝ → Y → Fin 3 → ℝ), IsSmoothFunctionFamily g ∧
      IsSmoothFunctionFamily c ∧ (∀ y, g t y = 1) ∧ (∀ y, v t y = 0 → ∀ᶠ z in 𝓝 y,
        ∀ s, c s z = 0 ∧ g s z = (frameMatrix (hf t) (f s) z 0 0 : ℍ[ℝ])) ∧
      ∀ y, v t y ≠ 0 → ∀ x, IsVacuumAt (hf t) (u t) (v t) x y → ∀ s, IsVacuumAt (hf s) (u s) (v s)
        (fun y => frameMatrix (hf t) (f s) y *ᵥ x.1 y + c s y, fun y => g s y * x.2 y) y := by
  have hV : IsSmoothFunctionFamily fun s y => imQ (v s y) := hv.clm_comp imQCLM
  obtain ⟨g, hg, hgt, hgv, hg0⟩ := exists_mul_mul_star_eq hV (fun _ _ => imQ_re _)
    (m := fun s y => frameMatrix (hf t) (f s) y 0 0) (t := t)
    (fun s y hy => imQ_eq_zero.not.2 (h0 s y (imQ_eq_zero.not.1 hy))) (hA 0 0) fun y hy => by
      obtain ⟨μ, hμ⟩ := h y (imQ_eq_zero.1 hy)
      filter_upwards [hμ] with z hz s
      obtain ⟨h1, h2, h3⟩ := hz s
      simp only [h2, h3, ← imQCLM_apply, map_smul]
      simpa using h1
  have hF (k : Fin 3) := isSmoothFunctionFamily_spinorMapForm hA hv hg k
  have hc0 (y : Y) (hy : v t y = 0) : ∀ᶠ z in 𝓝 y, ∀ s k,
      spinorMapForm (hf t) (hf s) (g s) (v t) (v s) z k = 0 := by
    obtain ⟨μ, hμ⟩ := h y hy
    filter_upwards [hμ.eventually_nhds, (hg0 y (imQ_eq_zero.2 hy)).eventually_nhds] with z h1 h2 s k
    refine spinorMapForm_eq_zero (hv.contMDiff t) (μ := μ s) (h1.mono fun z hz => (hz s).2.1) ?_
      (h1.mono fun z hz => (hz s).2.2) k
    filter_upwards [h1, h2] with z h1 h2
    rw [h2, (h1 s).2.1]
    simp
  obtain ⟨c, hc⟩ : ∃ c : ℝ → Y → Fin 3 → ℝ, ∀ s y k, c s y k = ‖imQ (v s y)‖⁻¹ *
      spinorMapForm (hf t) (hf s) (g s) (v t) (v s) y k := ⟨_, fun _ _ _ => rfl⟩
  have hcs : IsSmoothFunctionFamily c := by
    refine contMDiff_pi_space.2 fun k => ?_
    rintro ⟨s, y⟩
    by_cases hy : v t y = 0
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hc0 y hy)] with p hp
      rw [hc, hp, mul_zero]
    · have h1 := imQ_eq_zero.not.2 (h0 s y hy)
      have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun p : ℝ × Y => ‖imQ (v p.1 p.2)‖) (s, y) :=
        ContDiffAt.comp_contMDiffAt (f := fun p : ℝ × Y => imQ (v p.1 p.2)) (x := (s, y))
          (contDiffAt_norm ℝ h1) (hV (s, y))
      exact ((h2.inv₀ (norm_ne_zero_iff.2 h1)).mul (hF k (s, y))).congr_of_eventuallyEq
        (.of_forall fun p => hc p.1 p.2 k)
  refine ⟨g, c, hg, hcs, fun y => ?_, fun y hy => ?_, fun y hy x hx s => ?_⟩
  · by_cases hy : v t y = 0
    · rw [(hg0 y (imQ_eq_zero.2 hy)).self_of_nhds, ← Quaternion.coe_one]
      exact congrArg _ (((hf t).coeff_self (mem_univ y) 0 0).trans (if_pos rfl))
    · exact hgt y (imQ_eq_zero.not.2 hy)
  · filter_upwards [hc0 y hy, hg0 y (imQ_eq_zero.2 hy)] with z h1 h2 s
    exact ⟨funext fun k => by rw [hc, h1, mul_zero, Pi.zero_apply], h2 s⟩
  · refine hx.mul hdir hn (hu s) (hg.contMDiff s) (.of_forall (hgv s)) (h0 s y hy)
      (hv.contMDiff s).continuous (hdiv t) (hdiv s) (hcs.contMDiff s) ?_
    filter_upwards [(hv.contMDiff s).continuous.continuousAt.eventually_ne (h0 s y hy)] with z hz k
    rw [hc, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 (imQ_eq_zero.not.2 hz))]

end SeibergWitten.LargeField
