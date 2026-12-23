/-
The explicit field near the ray of a perturbation with a line of zeros across it.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialVortex
import Canon.Lemmas.SeibergWitten.ZeroLine.HarmonicPair
import Canon.Lemmas.SeibergWitten.ZeroLine.RayProfile
import Canon.Lemmas.SeibergWitten.ZeroLine.VacuumPair

/-!
# The explicit field near the ray

Where the component of the perturbation along the line is positive, the solutions have a vortex on
the line. Near this ray the explicit field along the zeros of a section is close to a radial vortex
in the planes across the line.

## Main results

* `SeibergWitten.ZeroLine.IsFlatLine.parts_eq`: the section and the correction of the explicit
  field.
* `SeibergWitten.ZeroLine.norm_spinor_sub_le`: the spinor near the ray.
* `SeibergWitten.ZeroLine.norm_form_sub_le`: the connection near the ray.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.ZeroLine

variable {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {μ : ℂ} {g : ℂ → ℝ} {C δ L ρ : ℝ}

section Spinor

/-- The length of the section. -/
theorem norm_section_sq (hw : IsFlatFrame v n 1 (imQ m) w) (hμ : μ ≠ 0) {c L : ℝ} {W : ℂ}
    (hL0 : 0 < L) (hL : L ^ 2 = c ^ 2 + 4 * ‖W‖ ^ 2) :
    ‖partsSpinor m n w (conj W * μ / (‖μ‖ ^ 2 * L : ℝ))
      (((L - c) / (2 * ‖μ‖ ^ 2 * L) : ℝ) * μ)‖ ^ 2 = (L - c) / (2 * ‖μ‖ ^ 2 * L) := by
  have h1 := norm_pos_iff.2 hμ
  rw [norm_partsSpinor_sq hw, norm_div, norm_mul, norm_mul, norm_conj, norm_real, norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖μ‖ ^ 2 * L), mul_pow (‖_‖) (‖μ‖), Real.norm_eq_abs,
    sq_abs]
  have h2 : ‖W‖ ^ 2 = (L ^ 2 - c ^ 2) / 4 := by linarith
  rw [div_pow, mul_pow, h2]
  field_simp
  ring

/-- The length of the correction. -/
theorem norm_correction_sq (hw : IsFlatFrame v n 1 (imQ m) w) {c L : ℝ} {W : ℂ}
    (hL0 : 0 < L) (hL : L ^ 2 = c ^ 2 + 4 * ‖W‖ ^ 2) :
    ‖partsSpinor m n w (-(2 * conj W * μ / L)) (((L + c) / L : ℝ) * μ)‖ ≤ 2 * ‖μ‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 : c ≤ L := by
    refine abs_le_of_sq_le_sq' ?_ hL0.le |>.2
    nlinarith [sq_nonneg ‖W‖]
  rw [norm_partsSpinor_sq hw, norm_neg, norm_div, norm_mul, norm_mul, norm_mul, norm_conj,
    norm_real, norm_real, Real.norm_of_nonneg hL0.le, mul_pow (‖_‖) (‖μ‖), Real.norm_eq_abs,
    sq_abs, Complex.norm_ofNat]
  have h2 : ‖W‖ ^ 2 = (L ^ 2 - c ^ 2) / 4 := by linarith
  have h3 : (2 * ‖W‖ * ‖μ‖ / L) ^ 2 + ((L + c) / L) ^ 2 * ‖μ‖ ^ 2 =
      2 * ‖μ‖ ^ 2 * ((L + c) / L) := by
    rw [div_pow, mul_pow, mul_pow, h2]
    field_simp
    ring
  rw [h3]
  have h4 : (L + c) / L ≤ 2 := by
    rw [div_le_iff₀ hL0]
    linarith
  nlinarith [sq_nonneg ‖μ‖]

/-- **The spinor of the vortex near the ray.** -/
theorem norm_spinor_sub_le (hw : IsFlatFrame v n 1 (imQ m) w) (hg : IsProfile (1 / 2) g)
    (hC : HasRadialBounds g C δ) (hμ : μ ≠ 0) {ζ W : ℂ} (hM : 8 * (‖μ‖ * ‖ζ‖) ^ 2 ≤ 1)
    (hL : L = √(1 + 4 * (‖μ‖ * ‖ζ‖) ^ 2)) (hρ : 0 < ρ) (hW : W = μ * conj ζ) {σ B : ℍ[ℝ]}
    (hσ : σ = partsSpinor m n w (conj W * μ / (‖μ‖ ^ 2 * L : ℝ))
      (((L - 1) / (2 * ‖μ‖ ^ 2 * L) : ℝ) * μ))
    (hB : B = partsSpinor m n w (-(2 * conj W * μ / L)) (((L + 1) / L : ℝ) * μ)) :
    ‖√L • ((ρ ^ 2 * √(2 * (1 / 2)) * Real.exp (g (ρ * ‖σ‖ : ℝ))) • σ +
      (√(1 / 2 / 2) * (1 - (ρ * ‖σ‖ * Real.exp (g (ρ * ‖σ‖ : ℝ))) ^ 2) *
        Real.exp (-g (ρ * ‖σ‖ : ℝ))) • B) -
      partsSpinor m n w (ρ * profileSection g (ρ * ζ)) (betaSection μ g (ρ * ζ))‖ ≤
        22 * C ^ 2 * ‖μ‖ ^ 2 * ‖ζ‖ * (1 + ρ * ‖ζ‖) := by
  have hμ0 := norm_pos_iff.2 hμ
  have h1 : L ^ 2 = 1 ^ 2 + 4 * ‖W‖ ^ 2 := by
    rw [hL, Real.sq_sqrt (by positivity), hW, norm_mul, norm_conj, one_pow]
  have h2 : 1 ≤ L := by
    rw [hL]
    exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (‖μ‖ * ‖ζ‖)])
  have hL0 : 0 < L := by linarith
  have h3 := norm_section_sq hw hμ hL0 h1
  rw [← hσ] at h3
  have h4 : √(2 * (1 / 2)) = (1 : ℝ) := by norm_num
  have h5 : √(1 / 2 / 2) = (1 / 2 : ℝ) := by
    rw [show (1 / 2 / 2 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h6 : g (ρ * ζ) = g (ρ * ‖ζ‖ : ℝ) := hg.eq_of_norm_eq _ _ (by simp)
  have h7 : conj W * μ = ‖μ‖ ^ 2 * ζ := by
    rw [hW, map_mul, conj_conj]
    linear_combination ζ * conj_mul' μ
  rw [h4, h5, profileSection, betaSection, h6]
  have hs := norm_nonneg σ
  have h8 (a b : ℝ) : √L • (a • σ + b • B) =
      partsSpinor m n w ((√L * (a / L - 2 * b * ‖μ‖ ^ 2 / L) : ℝ) * ζ)
        ((√L * (a * (L - 1) / (2 * ‖μ‖ ^ 2 * L) + b * (L + 1) / L) : ℝ) * μ) := by
    have hμ1 : (‖μ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ0.ne'
    have hL1 : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL0.ne'
    rw [hσ, hB, ← partsSpinor_smul, ← partsSpinor_smul, ← partsSpinor_add, ← partsSpinor_smul,
      mul_assoc 2 (conj W), h7]
    congr 1
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
  rw [h8]
  clear h8 hσ hB
  generalize ‖σ‖ = s at *
  rcases eq_or_ne ζ 0 with rfl | hζ
  · have h9 : L = 1 := by simpa using hL
    have h10 : s = 0 := by simpa [h9] using h3
    simp only [h9, h10, mul_zero, Real.sqrt_one, norm_zero, zero_mul, ofReal_zero]
    rw [sub_eq_zero.2]
    · simp
    · congr 1
      push_cast
      ring
  have hy := norm_pos_iff.2 hζ
  have h9 : s ^ 2 * (L * (L + 1)) = 2 * ‖ζ‖ ^ 2 := by
    have h10 : L ^ 2 = 1 + 4 * (‖μ‖ * ‖ζ‖) ^ 2 := by rw [hL, Real.sq_sqrt (by positivity)]
    rw [h3]
    field_simp
    linarith
  have h10 := abs_profile_sub_le hg hC hy hM hL hs h9 hρ
  have h11 := abs_inv_profile_sub_le hg hC hy hM hL hs h9 hρ
  have h12 : Real.exp (g (ρ * s : ℝ)) =
      Real.exp (-g (ρ * s : ℝ)) * Real.exp (g (ρ * s : ℝ)) ^ 2 := by
    rw [pow_two, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h13 : √L * (ρ ^ 2 * 1 * Real.exp (g (ρ * s : ℝ)) * (L - 1) / (2 * ‖μ‖ ^ 2 * L) +
      1 / 2 * (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * Real.exp (-g (ρ * s : ℝ)) *
        (L + 1) / L) = √L * (Real.exp (-g (ρ * s : ℝ)) *
          (1 - (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * ((L - 1) / (2 * L)))) := by
    have h14 : (L - 1) / (2 * ‖μ‖ ^ 2 * L) = s ^ 2 := h3.symm
    rw [mul_div_assoc, h14]
    nth_rw 1 [h12]
    field_simp
    ring
  rw [h13, ← partsSpinor_sub]
  refine (norm_partsSpinor_le hw _ _).trans ?_
  have h14 : ((√L * (ρ ^ 2 * 1 * Real.exp (g (ρ * s : ℝ)) / L - 2 * (1 / 2 *
      (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * Real.exp (-g (ρ * s : ℝ))) *
        ‖μ‖ ^ 2 / L) : ℝ) : ℂ) * ζ - ρ * (ρ * ζ * Real.exp (g (ρ * ‖ζ‖ : ℝ))) =
      (√L * (ρ ^ 2 * Real.exp (g (ρ * s : ℝ)) / L -
        (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * Real.exp (-g (ρ * s : ℝ)) * ‖μ‖ ^ 2 / L) -
          ρ ^ 2 * Real.exp (g (ρ * ‖ζ‖ : ℝ)) : ℝ) * ζ := by
    push_cast
    ring
  have h15 (a b : ℝ) : (a : ℂ) * μ - μ * b = (a - b : ℝ) * μ := by
    push_cast
    ring
  rw [h14, h15, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h16 := mul_le_mul_of_nonneg_right h10 hy.le
  have h17 := mul_le_mul_of_nonneg_right h11 hμ0.le
  refine (add_le_add h16 h17).trans ?_
  have h18 : ‖μ‖ * ‖ζ‖ ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    linarith [sq_nonneg (‖μ‖ * ‖ζ‖)]
  have h19 := mul_le_mul_of_nonneg_left h18
    (show 0 ≤ 7 * C ^ 2 * ‖μ‖ ^ 2 * ‖ζ‖ * (1 + ρ * ‖ζ‖) by positivity)
  linarith

end Spinor

section Form

/-- The factor of the vacuum near the ray. -/
theorem hasDerivAt_factor {M x L h : ℝ} (hM : 0 < M) (hx : 0 < x) (hL : L = √(1 + 4 * M ^ 2 * x))
    (hh : h = √(2 * M ^ 2 / (L - 1))) :
    HasDerivAt (fun x => √(2 * M ^ 2 / (√(1 + 4 * M ^ 2 * x) - 1)))
      (-(h * M ^ 2 / (L * (L - 1)))) x := by
  have h0 : 0 < 4 * M ^ 2 * x := by positivity
  have h1 : 1 < L := by
    rw [hL]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have h2 : HasDerivAt (fun x => 1 + 4 * M ^ 2 * x) (4 * M ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (4 * M ^ 2)).const_add 1
  have h3 := (h2.sqrt (by positivity)).sub_const 1
  rw [← hL] at h3
  have h5 : 0 < 2 * M ^ 2 / (L - 1) := div_pos (by positivity) (by linarith)
  have h4 := ((hasDerivAt_const x (2 * M ^ 2)).fun_div h3 (by rw [← hL]; linarith)).sqrt
    (by rw [← hL]; exact h5.ne')
  refine h4.congr_deriv ?_
  have h6 : h ^ 2 = 2 * M ^ 2 / (L - 1) := by rw [hh, Real.sq_sqrt h5.le]
  have h7 : 0 < h := by rw [hh]; exact Real.sqrt_pos.2 h5
  have h8 : L - 1 ≠ 0 := by linarith
  have h9 : L ≠ 0 := by linarith
  rw [← hL, ← hh]
  field_simp
  rw [h6]
  field_simp
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {p : ℝ × ℂ}
  {c : ℝ → ℝ} {F : Y → Fin 3 → ℝ} {v' : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ} {P σ B : ℝ → Y → ℍ[ℝ]}
  {t : ℝ}

/-- **The section and the correction** of the explicit field, in flat coordinates. -/
theorem IsFlatLine.parts_eq (hF : IsFlatLine he u v m n w D f μ c F) {p : ℝ × ℂ} (hp : p ∈ D)
    {l L : ℝ} {v' : Fin 3 → ℝ} (hl : 0 < l) (hFl : F (f p) = l • v') (hv' : v' ⬝ᵥ v' = 1)
    (hL : L = √(c p.1 ^ 2 + 4 * ‖acrossField c μ p‖ ^ 2)) :
    l = L ∧ ‖μ‖⁻¹ • alphaPart v' n (-(imQ m * w * lineValue n (μ / ‖μ‖))) =
        partsSpinor m n w (conj (acrossField c μ p) * μ / (‖μ‖ ^ 2 * L : ℝ))
          (((L - c p.1) / (2 * ‖μ‖ ^ 2 * L) : ℝ) * μ) ∧
      (2 * ‖μ‖) • betaPart v' n (-(imQ m * w * lineValue n (μ / ‖μ‖))) =
        partsSpinor m n w (-(2 * conj (acrossField c μ p) * μ / L))
          (((L + c p.1) / L : ℝ) * μ) := by
  have hμ : (‖μ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hF.rate_ne_zero)
  obtain ⟨h1, h2, h3⟩ := parts_of_field hF.isFlatFrame hF.isFlatRegion.dotProduct_plane
    hF.isFlatRegion.dotProduct_eq_zero (b := μ / ‖μ‖) hl
    ((hF.field_apply p hp).symm.trans hFl) hv'
  have h4 : ‖2 * I * acrossField c μ p‖ ^ 2 = 4 * ‖acrossField c μ p‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, mul_pow]
    norm_num
  rw [h4, ← hL] at h1
  have hl0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 (h1 ▸ hl.ne')
  have h5 : I * conj (2 * I * acrossField c μ p) = 2 * conj (acrossField c μ p) := by
    have h6 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    simp only [map_mul, conj_I, h6]
    linear_combination (-2 * conj (acrossField c μ p)) * I_mul_I
  rw [h5, h1] at h2 h3
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, ← partsSpinor_smul]
    congr 1 <;> push_cast <;> field_simp
  · rw [h3, ← partsSpinor_smul]
    congr 1 <;> push_cast <;> field_simp

/-- The connection of a vacuum with the parts `h z` and `μ / h`, for a function `h` of `|z|`. -/
theorem harmonicForm_radial {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}
    (hf : IsFlatRegion e v m D f) (hn : ∀ q ∈ D, direction he u (f q) = n)
    (hw : IsFlatFrame v n 1 (imQ m) w) {ψ : ℝ → Y → ℍ[ℝ]} {μ : ℂ} {p : ℝ × ℂ} (hp : p ∈ D)
    {h : ℝ → ℝ} {h' : ℝ} (hμ : μ ≠ 0) (hh : HasDerivAt h h' (‖p.2‖ ^ 2)) (h0 : h (‖p.2‖ ^ 2) ≠ 0)
    (hψ : ∀ᶠ q in 𝓝 p, ∀ s, ψ s (f q) =
      partsSpinor m n w (h (‖q.2‖ ^ 2) * q.2) (μ / h (‖q.2‖ ^ 2))) :
    -(1 / 2 : ℝ) • star (harmonicForm he u ψ t (f p)) =
      imQ m * lineValue v (2 * I * (h' / h (‖p.2‖ ^ 2) : ℝ) * p.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => ‖q.2‖ ^ 2)
      ((2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => (h (‖q.2‖ ^ 2) : ℂ) * q.2) _ p :=
    (ofRealCLM.hasFDerivAt.comp p (hh.comp_hasFDerivAt p h1)).mul hasFDerivAt_snd
  have h2 : HasDerivAt (fun x => (h x)⁻¹) (-h' / h (‖p.2‖ ^ 2) ^ 2) (‖p.2‖ ^ 2) := hh.fun_inv h0
  have h6 : HasFDerivAt (fun q : ℝ × ℂ => (h (‖q.2‖ ^ 2))⁻¹)
      ((-h' / h (‖p.2‖ ^ 2) ^ 2) • (2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun x => (h x)⁻¹) p h2 h1
  have h4 : HasFDerivAt (fun q : ℝ × ℂ => μ * ((h (‖q.2‖ ^ 2))⁻¹ : ℝ)) _ p :=
    (ofRealCLM.hasFDerivAt.comp p h6).const_mul μ
  have h5 : ∀ᶠ q in 𝓝 p, ∀ s, ψ s (f q) = w * lineValue n (h (‖q.2‖ ^ 2) * q.2) -
      imQ m * (w * lineValue n (μ * ((h (‖q.2‖ ^ 2))⁻¹ : ℝ))) :=
    hψ.mono fun q hq s => by rw [hq, partsSpinor, ofReal_inv, div_eq_mul_inv]
  have hc : (h (‖p.2‖ ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  have h7 : (p.2.re : ℂ) + p.2.im * I = p.2 := re_add_im p.2
  have h8 : (p.2.re : ℂ) - p.2.im * I = conj p.2 := by apply Complex.ext <;> simp
  have h9 := harmonicForm_eq hf hn hw hp h3.differentiableAt h4.differentiableAt h5
    (D₁ := 2 * μ * h' * conj p.2 / h (‖p.2‖ ^ 2) ^ 2) (D₂ := 2 * h' * p.2 ^ 2)
    (by
      rw [h3.fderiv, h4.fderiv, ← h8]
      simp
      ring)
    (by
      rw [h3.fderiv, h4.fderiv]
      simp
      linear_combination (-(2 * h' * p.2)) * h7 - h (‖p.2‖ ^ 2) * I_mul_I) t
  have h2' : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  clear h1 h2 h3 h4 h5 h6 hh hψ
  generalize h (‖p.2‖ ^ 2) = a at *
  have h10 : ((‖(a : ℂ) * p.2‖ ^ 2 + ‖μ * (a⁻¹ : ℝ)‖ ^ 2 : ℝ) : ℂ) =
      a ^ 2 * (p.2 * conj p.2) + μ * conj μ / a ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ofReal_add, ← mul_conj, ← mul_conj]
    simp
    field_simp
  have h11 : (a : ℂ) ^ 2 * (p.2 * conj p.2) + μ * conj μ / a ^ 2 ≠ 0 := by
    have h12 := norm_pos_iff.2 (mul_ne_zero hμ (ofReal_ne_zero.2 (inv_ne_zero h0)))
    rw [← h10, ofReal_ne_zero]
    positivity
  have h12 : I * (μ * (a⁻¹ : ℝ) * conj (2 * h' * p.2 ^ 2) -
      conj (a * p.2) * (2 * μ * h' * conj p.2 / a ^ 2)) = 0 := by
    simp only [map_mul, map_pow, conj_ofReal, h2', ofReal_inv]
    field_simp
    ring
  have h13 : -(I * (conj (a * p.2) * (2 * h' * p.2 ^ 2) +
      μ * (a⁻¹ : ℝ) * conj (2 * μ * h' * conj p.2 / a ^ 2))) =
        -(2 * I * (h' / a : ℝ) * p.2) * (a ^ 2 * (p.2 * conj p.2) + μ * conj μ / a ^ 2) := by
    simp only [map_mul, map_pow, map_div₀, conj_ofReal, h2', ofReal_inv, ofReal_div, conj_conj]
    field_simp
  have h14 : lineValue v 0 = 0 := by simp [lineValue]
  rw [h9, h10, h12, h13, mul_div_cancel_right₀ _ h11, zero_div, h14, zero_sub, lineValue_neg,
    mul_neg, neg_neg]

/-- The length of a multiple of the normal vector. -/
theorem norm_imQ_mul_lineValue (hw : IsFlatFrame v n 1 (imQ m) w) (a : ℂ) :
    ‖imQ m * lineValue v a‖ = ‖a‖ := by
  have h := hw.norm_lineValue_sub_sq 0 a
  have h0 : lineValue v 0 = 0 := by simp [lineValue]
  rw [star_one, mul_one, h0, zero_sub, norm_neg, norm_zero, zero_pow two_ne_zero, zero_add] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Spinors depend smoothly on their parts. -/
theorem contDiff_partsSpinor {k : WithTop ℕ∞} :
    ContDiff ℝ k fun x : ℂ × ℂ => partsSpinor m n w x.1 x.2 :=
  let T : ℂ × ℂ →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun x => partsSpinor m n w x.1 x.2
      map_add' := fun x y => partsSpinor_add _ _ _ _
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← partsSpinor_smul, ← real_smul, ← real_smul]
        rfl }
  T.toContinuousLinearMap.contDiff

theorem contDiffAt_partsSpinor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {k : WithTop ℕ∞} {α β : E → ℂ} (hα : ContDiffAt ℝ k α x) (hβ : ContDiffAt ℝ k β x) :
    ContDiffAt ℝ k (fun q => partsSpinor m n w (α q) (β q)) x :=
  ContDiffAt.comp (g := fun x : ℂ × ℂ => partsSpinor m n w x.1 x.2) (f := fun q => (α q, β q)) x
    contDiff_partsSpinor.contDiffAt (hα.prodMk hβ)

/-- The logarithm of the length of the perturbation near the ray. -/
theorem norm_fderiv_log_le (M : ℝ) (p : ℝ × ℂ) :
    DifferentiableAt ℝ (fun q : ℝ × ℂ => Real.log √(1 + 4 * (M * ‖q.2‖) ^ 2)) p ∧
      ‖fderiv ℝ (fun q : ℝ × ℂ => Real.log √(1 + 4 * (M * ‖q.2‖) ^ 2)) p‖ ≤
        4 * M ^ 2 * ‖p.2‖ := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => ‖q.2‖ ^ 2)
      ((2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h0 : 1 ≤ 1 + 4 * M ^ 2 * ‖p.2‖ ^ 2 := le_add_of_nonneg_right (by positivity)
  have h2 := ((h1.const_mul (4 * M ^ 2)).const_add 1).log (zero_lt_one.trans_le h0).ne'
  have h3 : (fun q : ℝ × ℂ => Real.log √(1 + 4 * (M * ‖q.2‖) ^ 2)) =
      fun q => (1 / 2 : ℝ) * Real.log (1 + 4 * M ^ 2 * ‖q.2‖ ^ 2) := by
    funext q
    rw [Real.log_sqrt (by positivity), mul_pow, mul_assoc 4]
    ring
  rw [h3]
  refine ⟨(h2.const_mul (1 / 2)).differentiableAt, ?_⟩
  rw [(h2.const_mul (1 / 2)).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h4 : |⟪p.2, x.2⟫| ≤ ‖p.2‖ * ‖x‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, norm_mul, Real.norm_eq_abs]
  have h5 : |(1 + 4 * M ^ 2 * ‖p.2‖ ^ 2)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ h0
  rw [abs_of_nonneg (sq_nonneg M), abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h6 : 0 ≤ 4 * M ^ 2 * (2 * |⟪p.2, x.2⟫|) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h5 h6, mul_le_mul_of_nonneg_left h4
    (show 0 ≤ 4 * M ^ 2 by positivity)]

/-- The factor that turns the section into the vacuum. -/
theorem factor_eq {M L s k : ℝ} (hM : 0 < M) (hL : 1 < L) (hs : 0 ≤ s)
    (h : s ^ 2 = (L - 1) / (2 * M ^ 2 * L)) (hk : k = √(2 * M ^ 2 / (L - 1))) :
    0 < k ∧ k ^ 2 * (L - 1) = 2 * M ^ 2 ∧ √L / s = L * k := by
  have h1 : 0 < L - 1 := sub_pos.2 hL
  have h2 : 0 < L := by linarith
  have h3 : k ^ 2 * (L - 1) = 2 * M ^ 2 := by
    rw [hk, Real.sq_sqrt (by positivity)]
    field_simp
  have h4 : 0 < k := by rw [hk]; positivity
  have h5 : 0 < s := hs.lt_of_ne' fun h0 => by
    rw [h0, zero_pow two_ne_zero, eq_comm] at h
    exact (div_pos h1 (by positivity)).ne' h
  refine ⟨h4, h3, ?_⟩
  rw [div_eq_iff h5.ne', Real.sqrt_eq_iff_mul_self_eq h2.le (by positivity)]
  have h6 : s ^ 2 * (2 * M ^ 2 * L) = L - 1 := by
    rw [h]
    field_simp
  have h7 : L * k * s * (L * k * s) * (L - 1) = L * (L - 1) := by
    calc L * k * s * (L * k * s) * (L - 1) = L * (s ^ 2 * (k ^ 2 * (L - 1) * L)) := by ring
      _ = L * (L - 1) := by rw [h3, h6]
  exact mul_right_cancel₀ h1.ne' h7.symm

/-- The connection of the vortex at its zeros near the ray. -/
theorem form_eq_zero (hf : IsFlatRegion e v m D f) (hg : IsProfile (1 / 2) g) (hp : p ∈ D)
    (h0 : p.2 = 0) (hv1 : v' t (f p) ⬝ᵥ v' t (f p) = 1) (hP : P t (f p) = 0) {L : ℝ × ℂ → ℝ}
    (hL : L = fun q => √(1 + 4 * (‖μ‖ * ‖q.2‖) ^ 2))
    (hl : ∀ᶠ q in 𝓝 p, ∀ s, l s (f q) = L q)
    (hσ : ∀ᶠ q in 𝓝 p, ∀ s, ‖σ s (f q)‖ ^ 2 * (L q * (L q + 1)) = 2 * ‖q.2‖ ^ 2) :
    vortexForm he u v' g ρ P σ t (f p) + strengthForm e v' l t (f p) = 0 := by
  have h1 : strengthForm e v' l t (f p) = 0 := by
    obtain ⟨h8, h9⟩ := norm_fderiv_log_le ‖μ‖ p
    subst hL
    have h10 := hf.norm_strengthForm_le (he := he) hp hv1 hl h8
    rw [h0, norm_zero, mul_zero] at h9
    exact norm_le_zero_iff.1 (by linarith)
  have hL0 (q : ℝ × ℂ) : 0 < L q := by
    simp only [hL]
    exact Real.sqrt_pos.2 (by positivity)
  have hd : ContDiffAt ℝ 1 L p := by
    rw [hL]
    simp only [mul_pow]
    exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul
      ((contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_snd)))).sqrt
        (show 1 + 4 * (‖μ‖ ^ 2 * ‖p.2‖ ^ 2) ≠ 0 by positivity)
  have h2 : σ t (f p) = 0 := by
    have h3 := hσ.self_of_nhds t
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h3
    have h4 := mul_pos (hL0 p) (by linarith [hL0 p] : 0 < L p + 1)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h3).resolve_right h4.ne'))
  -- the profile is a smooth function of the coordinates
  have h3 : pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t (f p) = 0 := by
    let J (q : ℝ × ℂ) : ℂ := ((ρ * √(2 / (L q * (L q + 1))) : ℝ) : ℂ) * q.2
    have h4 : ∀ᶠ q in 𝓝 p, ∀ s, g (ρ * ‖σ s (f q)‖ : ℝ) = g (J q) := by
      filter_upwards [hσ] with q hq s
      refine hg.eq_of_norm_eq _ _ ?_
      have h5 : ‖σ s (f q)‖ = √(2 / (L q * (L q + 1))) * ‖q.2‖ := by
        have h6 := hL0 q
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, eq_div_iff (by positivity)]
        exact hq s
      rw [h5, ← mul_assoc, ofReal_mul, norm_mul, norm_mul, norm_real ‖q.2‖, norm_norm]
    have h5 : DifferentiableAt ℝ J p := by
      have h6 := hL0 p
      have h7 : ContDiffAt ℝ 1 (fun q => ρ * √(2 / (L q * (L q + 1)))) p :=
        contDiffAt_const.mul ((contDiffAt_const.div (hd.mul (hd.add contDiffAt_const))
          (mul_pos h6 (by linarith : 0 < L p + 1)).ne').sqrt
            (div_pos two_pos (mul_pos h6 (by linarith : 0 < L p + 1))).ne')
      exact ((ofRealCLM.contDiff.contDiffAt.comp p h7).mul contDiffAt_snd).differentiableAt
        one_ne_zero
    have h6 := (hg.contDiff.differentiable (by simp) (J p)).hasFDerivAt.comp p h5.hasFDerivAt
    have h7 : fderiv ℝ g (J p) = 0 := by
      ext x
      rw [hg.fderiv_eq]
      simp [J, h0]
    have h8 := hf.norm_pathGradient_le (he := he) (t := t) (g := fun s z => g (ρ * ‖σ s z‖ : ℝ))
      (G := fun q => g (J q)) hp h4 h6.differentiableAt
    have h9 : fderiv ℝ (fun q => g (J q)) p = 0 := by
      rw [show (fun q => g (J q)) = g ∘ J from rfl, h6.fderiv, h7, ContinuousLinearMap.zero_comp]
    rw [h9, norm_zero, mul_zero] at h8
    exact norm_le_zero_iff.1 h8
  rw [h1, vortexForm, h3, h2, hP]
  simp

/-- **The connection of the vortex near the ray**, off the line. -/
theorem norm_form_sub_le (hf : IsFlatRegion e v m D f) (hn : ∀ q ∈ D, direction he u (f q) = n)
    (hw : IsFlatFrame v n 1 (imQ m) w) (hg : IsProfile (1 / 2) g)
    (hC : HasRadialBounds g C δ) (hμ : μ ≠ 0) (hp : p ∈ D) (h0 : p.2 ≠ 0)
    (hM : 8 * (‖μ‖ * ‖p.2‖) ^ 2 ≤ 1) (hρ : 0 < ρ) (hv1 : v' t (f p) ⬝ᵥ v' t (f p) = 1)
    (hσv : imQ (v' t (f p)) * σ t (f p) = σ t (f p) * imQ n) (hP : P t (f p) = 0) {L : ℝ × ℂ → ℝ}
    (hL : L = fun q => √(1 + 4 * (‖μ‖ * ‖q.2‖) ^ 2))
    (hl : ∀ᶠ q in 𝓝 p, ∀ s, l s (f q) = L q)
    (hσ : ∀ᶠ q in 𝓝 p, ∀ s, σ s (f q) =
      partsSpinor m n w (q.2 / L q) (((L q - 1) / (2 * ‖μ‖ ^ 2 * L q) : ℝ) * μ)) :
    ‖-(1 / 2 : ℝ) • star (vortexForm he u v' g ρ P σ t (f p) + strengthForm e v' l t (f p)) +
      imQ m * lineValue v (ρ * realConnection g (ρ * p.2))‖ ≤ 13 * C * ‖μ‖ ^ 2 * ‖p.2‖ := by
  have hμ0 := norm_pos_iff.2 hμ
  have hy := norm_pos_iff.2 h0
  -- the length of the section
  have hL2 (q : ℝ × ℂ) : 0 < L q ∧ L q ^ 2 = 1 ^ 2 + 4 * ‖μ * conj q.2‖ ^ 2 := by
    simp only [hL]
    rw [Real.sq_sqrt (by positivity), norm_mul, norm_conj]
    exact ⟨Real.sqrt_pos.2 (by positivity), by ring⟩
  have hL1 {q : ℝ × ℂ} (hq : q.2 ≠ 0) : 1 < L q := by
    simp only [hL]
    have := norm_pos_iff.2 hq
    exact Real.lt_sqrt_of_sq_lt (by nlinarith [pow_pos (mul_pos hμ0 this) 2])
  have hd : ContDiffAt ℝ 1 L p := by
    rw [hL]
    exact (contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_const.mul
      (contDiffAt_snd.norm ℝ h0)).pow 2))).sqrt (by positivity)
  have hσ1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => σ q.1 q.2)
      (t, f p) := by
    refine hf.mdifferentiableAt_of_steady (he := he) hp hσ (ContDiffAt.differentiableAt (n := 1)
      (contDiffAt_partsSpinor ?_ ?_) one_ne_zero) t
    · simp only [div_eq_mul_inv]
      exact contDiffAt_snd.mul ((ofRealCLM.contDiff.contDiffAt.comp p hd).inv
        (ofReal_ne_zero.2 (hL2 p).1.ne'))
    · exact (ofRealCLM.contDiff.contDiffAt.comp p ((hd.sub contDiffAt_const).div
        (contDiffAt_const.mul hd) (mul_pos (mul_pos two_pos (pow_pos hμ0 2)) (hL2 p).1).ne')).mul
          contDiffAt_const
  have hl1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × Y => l q.1 q.2)
      (t, f p) :=
    hf.mdifferentiableAt_of_steady (he := he) hp hl (hd.differentiableAt one_ne_zero) t
  have hlp := hl.self_of_nhds t
  have hσp := hσ.self_of_nhds t
  have hs (q : ℝ × ℂ) : ‖partsSpinor m n w (q.2 / L q)
      (((L q - 1) / (2 * ‖μ‖ ^ 2 * L q) : ℝ) * μ)‖ ^ 2 = (L q - 1) / (2 * ‖μ‖ ^ 2 * L q) := by
    have h1 : (‖μ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ0.ne'
    have h2 : (L q : ℂ) ≠ 0 := ofReal_ne_zero.2 (hL2 q).1.ne'
    have h3 : conj (μ * conj q.2) * μ / (‖μ‖ ^ 2 * L q : ℝ) = q.2 / L q := by
      rw [map_mul, conj_conj]
      push_cast
      field_simp
      linear_combination q.2 * conj_mul' μ
    rw [← h3]
    exact norm_section_sq hw hμ (hL2 q).1 (hL2 q).2
  have hsp := hs p
  rw [← hσp] at hsp
  have hs0 : σ t (f p) ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow two_ne_zero, eq_comm] at hsp
    have := div_pos (sub_pos.2 (hL1 h0)) (mul_pos (mul_pos two_pos (pow_pos hμ0 2)) (hL2 p).1)
    exact this.ne' hsp
  have hnp := hn p hp
  have h1 := vacuumForm_add_strengthForm hl1 (by rw [hlp]; exact (hL2 p).1) hσ1
    (by rw [hnp]; exact hσv) hs0
  have h2 := vortexForm_eq_smul (he := he) (u := u) (v' := v') hg hρ hσ1 hs0 hP
  have hLx (q : ℝ × ℂ) : √(1 + 4 * ‖μ‖ ^ 2 * ‖q.2‖ ^ 2) = L q := by
    rw [hL, mul_assoc, ← mul_pow]
  have h3 := harmonicForm_radial (t := t) hf hn hw hp hμ
    (hasDerivAt_factor hμ0 (pow_pos hy 2) (hLx p).symm rfl)
    (by
      simp only [hLx]
      exact (factor_eq hμ0 (hL1 h0) (norm_nonneg _) hsp rfl).1.ne')
    (ψ := fun s z => (√(l s z) / ‖σ s z‖) • σ s z) (by
      filter_upwards [hl, hσ, continuousAt_snd.eventually_ne h0] with q hq hq' hq0 s
      have h4 := hs q
      obtain ⟨k1, k2, k3⟩ := factor_eq hμ0 (hL1 hq0) (norm_nonneg _) h4 rfl
      simp only [hLx]
      rw [hq, hq', k3, ← partsSpinor_smul]
      generalize √(2 * ‖μ‖ ^ 2 / (L q - 1)) = k at *
      have k4 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 k1.ne'
      have k5 : (L q : ℂ) ≠ 0 := ofReal_ne_zero.2 (hL2 q).1.ne'
      have k6 : (‖μ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ0.ne'
      have k7 : (k : ℂ) ^ 2 * (L q - 1) = 2 * ‖μ‖ ^ 2 := by exact_mod_cast k2
      congr 1
      · push_cast
        field_simp
      · push_cast
        field_simp
        linear_combination k7)
  simp only [hLx] at h3
  have hL1p := hL1 h0
  obtain ⟨k1, k2, -⟩ := factor_eq hμ0 hL1p (norm_nonneg _) hsp rfl
  have hsL : ‖σ t (f p)‖ ^ 2 * (L p * (L p + 1)) = 2 * ‖p.2‖ ^ 2 := by
    have h4 := (hL2 p).2
    rw [norm_mul, norm_conj] at h4
    rw [hsp]
    have := (hL2 p).1
    field_simp
    linarith
  have h4 := abs_slope_sub_le hg hC hy hM (congrFun hL p) (norm_nonneg _) hsL hρ
  obtain ⟨h5, h6⟩ := sq_mul_slope_mem hg (by norm_num) hC (mul_pos hρ (norm_pos_iff.2 hs0)).le
  have h7 : ‖strengthForm e v' l t (f p)‖ ≤ 12 * ‖μ‖ ^ 2 * ‖p.2‖ := by
    obtain ⟨h8, h9⟩ := norm_fderiv_log_le ‖μ‖ p
    subst hL
    linarith [hf.norm_strengthForm_le (he := he) hp hv1 hl h8]
  rw [h2, eq_sub_of_add_eq h1]
  generalize harmonicForm he u _ t (f p) = H at *
  generalize strengthForm e v' l t (f p) = Z at *
  have hr : realConnection g (ρ * p.2) =
      -(I * (VortexSurface.slope g (ρ * ‖p.2‖) * (ρ * p.2))) := by
    rw [hg.realConnection_eq, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
  set η := -((ρ * ‖σ t (f p)‖) ^ 2 * VortexSurface.slope g (ρ * ‖σ t (f p)‖)) with hη
  have h8 (r : ℝ) (a : ℂ) : r • (imQ m * lineValue v a) = imQ m * lineValue v (r * a) := by
    rw [← mul_smul_comm, ← lineValue_smul, real_smul]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 2 * I * (-(√(2 * ‖μ‖ ^ 2 / (L p - 1)) * ‖μ‖ ^ 2 /
    (L p * (L p - 1))) / √(2 * ‖μ‖ ^ 2 / (L p - 1)) : ℝ) * p.2 := ⟨_, rfl⟩
  rw [← ha] at h3
  have h9 : -(1 / 2 : ℝ) • star (η • (H - Z) + Z) +
      imQ m * lineValue v (ρ * realConnection g (ρ * p.2)) =
        imQ m * lineValue v (η * a + ρ * realConnection g (ρ * p.2)) - ((1 - η) / 2) • star Z := by
    rw [lineValue_add, mul_add, ← h8 η, ← h3]
    simp only [star_add, star_sub, Quaternion.star_smul]
    module
  have h10 : η * a + ρ * realConnection g (ρ * p.2) =
      -(I * ((η * ((L p + 1) / (2 * L p)) +
        (ρ * ‖p.2‖) ^ 2 * VortexSurface.slope g (ρ * ‖p.2‖)) / ‖p.2‖ ^ 2 : ℝ) * p.2) := by
    have h11 : -(√(2 * ‖μ‖ ^ 2 / (L p - 1)) * ‖μ‖ ^ 2 / (L p * (L p - 1))) /
        √(2 * ‖μ‖ ^ 2 / (L p - 1)) = -((L p + 1) / (4 * L p * ‖p.2‖ ^ 2)) := by
      have h12 := (hL2 p).2
      have h13 := (hL2 p).1
      have h14 : L p - 1 ≠ 0 := (sub_pos.2 hL1p).ne'
      rw [norm_mul, norm_conj] at h12
      field_simp
      linarith
    have h12 : (L p : ℂ) ≠ 0 := ofReal_ne_zero.2 (hL2 p).1.ne'
    have h13 : (‖p.2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    rw [ha, h11, hr]
    push_cast
    field_simp
    ring
  have h11 : ‖η * a + ρ * realConnection g (ρ * p.2)‖ ≤ 7 * C * ‖μ‖ ^ 2 * ‖p.2‖ := by
    rw [h10, norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg ‖p.2‖), div_mul_eq_mul_div, div_le_iff₀ (pow_pos hy 2)]
    linarith [mul_le_mul_of_nonneg_right h4 hy.le]
  rw [h9]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_imQ_mul_lineValue hw, norm_smul, norm_star, Real.norm_eq_abs]
  have h12 : |(1 - η) / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have h13 := mul_le_mul h12 h7 (norm_nonneg Z) (by norm_num)
  have h14 := mul_le_mul_of_nonneg_right hC.one_le (show 0 ≤ ‖μ‖ ^ 2 * ‖p.2‖ by positivity)
  linarith

end Form

end SeibergWitten.ZeroLine
