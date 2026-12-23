/-
Gauge transformations and distances in the letters of a linear tube.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.SeibergWitten.VortexLine.FromManifold
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator

/-!
# Gauge transformations in a tube

A gauge transformation of a three-manifold acts in a linear tube on the fields `s`, `q`, `α`, `b` of
`VortexLine.TubeSolution` as one expects.

## Main results

* `SeibergWitten.VortexLine.LinearTube.planeForm_gaugeField`,
  `SeibergWitten.VortexLine.LinearTube.lineForm_gaugeField`: the connection.
* `SeibergWitten.VortexLine.LinearTube.IsAdapted.firstSection_gaugeField`,
  `SeibergWitten.VortexLine.LinearTube.IsAdapted.secondSection_gaugeField`: the spinor.
* `SeibergWitten.VortexLine.LinearTube.norm_extendedSection_sub_le`: the distance of a pair from a
  pair on the plane.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e}
  {x : MonopoleFloer.Field Y} {g : Y → ℂ} {c : ℝ → ℂ → ℂ} {d ρ t : ℝ} {z : ℂ}

section

variable (hg : g ∈ gaugeGroup Y) (hρ : 0 < ρ) (hd : d ≤ T.radius)
  (hgc : ∀ p : ℝ × ℂ, ‖p.2‖ < d → g (T p) = c p.1 (ρ * p.2)) (hz : ‖z‖ < d * ρ)

include hg hρ hd hgc hz

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of a gauge transformation in a tube. -/
theorem I_mul_im_inv_mul_frameDeriv (k : Fin 3) :
    I * (((g (T (t, z / ρ)))⁻¹ * frameDeriv e k g (T (t, z / ρ))).im : ℂ) =
      conj (c t z) * ((T.field k (t, z / ρ)).1 • deriv (fun t => c t z) t +
        ρ • fderiv ℝ (c t) z (T.field k (t, z / ρ)).2) := by
  have hp : ‖(z / ρ : ℂ)‖ < d := by
    rwa [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀ hρ]
  have hp' : ‖((t, z / ρ) : ℝ × ℂ).2‖ < T.radius := hp.trans_le hd
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have h1 : (fun p => g (T p)) =ᶠ[𝓝 (t, z / ρ)] fun p => c p.1 (ρ * p.2) := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with p hp
    exact hgc p hp
  have h2 : DifferentiableAt ℝ (fun p => g (T p)) (t, z / ρ) :=
    ((hg.1.mdifferentiableAt (by simp)).comp _
      ((contMDiffAt hp').mdifferentiableAt (by simp))).differentiableAt
  have h3 := (fderiv_scaled hρ.ne' (h1.differentiableAt_iff.1 h2)).2
  have h4 := re_conj_mul_frameDeriv (e := e) hg.1 hg.2 k (T (t, z / ρ))
  have h5 (w : ℂ) (hw : w.re = 0) : I * (w.im : ℂ) = w := Complex.ext (by simp [hw]) (by simp)
  rw [inv_eq_conj hg, h5 _ h4, frameDeriv_apply (hg.1.mdifferentiableAt (by simp)) hp' k,
    h1.fderiv_eq, ← Prod.mk.eta (p := T.field k _), h3, hgc _ hp]
  simp only [mul_div_cancel₀ _ hρ']

/-- The gauge transform of the connection along the plane. -/
theorem planeForm_gaugeField : T.planeForm (gaugeField he u g x) ρ t z =
    T.planeForm x ρ t z - 2 * I * conj (c t z) * wirtingerBar (c t) z := by
  have h1 := I_mul_im_inv_mul_frameDeriv hg hρ hd hgc hz (t := t) 1
  have h2 := I_mul_im_inv_mul_frameDeriv hg hρ hd hgc hz (t := t) 2
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have e1 : T.field 1 (t, z / ρ) = (0, 1) := rfl
  have e2 : T.field 2 (t, z / ρ) = (0, I) := rfl
  simp only [e1, e2, zero_smul, zero_add, real_smul] at h1 h2
  simp only [planeForm, gaugeField, wirtingerBar, ofReal_sub, ofReal_mul, ofReal_ofNat]
  generalize ((g (T (t, z / ρ)))⁻¹ * frameDeriv e 1 g (T (t, z / ρ))).im = θ at h1 ⊢
  generalize ((g (T (t, z / ρ)))⁻¹ * frameDeriv e 2 g (T (t, z / ρ))).im = θ' at h2 ⊢
  field_simp
  linear_combination -2 * I * h1 + 2 * h2 + 2 * θ * I_sq +
    2 * conj (c t z) * ρ * fderiv ℝ (c t) z I * I_sq

/-- The gauge transform of the connection along the line. -/
theorem lineForm_gaugeField : (T.lineForm (gaugeField he u g x) ρ t z : ℂ) =
    T.lineForm x ρ t z - I * conj (c t z) * (deriv (fun t => c t z) t +
      fderiv ℝ (c t) z (flow (T.rotation t) (T.shear t) z)) := by
  have h1 := I_mul_im_inv_mul_frameDeriv hg hρ hd hgc hz (t := t) 0
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have e1 : T.field 0 (t, z / ρ) = (1, flow (T.rotation t) (T.shear t) (z / ρ)) := rfl
  have e2 : ρ • flow (T.rotation t) (T.shear t) (z / ρ) = flow (T.rotation t) (T.shear t) z := by
    rw [← flow_ofReal_mul, mul_div_cancel₀ _ hρ']
  simp only [e1, one_smul, ← map_smul, e2] at h1
  simp only [lineForm, gaugeField, ofReal_neg, ofReal_div, ofReal_add, ofReal_sub, ofReal_mul,
    ofReal_ofNat]
  generalize ((g (T (t, z / ρ)))⁻¹ * frameDeriv e 0 g (T (t, z / ρ))).im = θ at h1 ⊢
  linear_combination -I * h1 + θ * I_sq

end

/-- The gauge transform of the part `α` of the spinor. -/
theorem IsAdapted.firstSection_gaugeField (hT : T.IsAdapted he u v b) (hz : ‖z / ρ‖ < T.radius) :
    T.firstSection (gaugeField he u g x) ρ t z =
      g (T (t, z / ρ)) * T.firstSection x ρ t z := by
  simp only [firstSection, gaugeField, hT.direction_eq (t, z / ρ) hz]
  apply Complex.ext <;> simp [spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The gauge transform of the part `β` of the spinor. -/
theorem IsAdapted.secondSection_gaugeField (hT : T.IsAdapted he u v b) (hz : ‖z / ρ‖ < T.radius) :
    T.secondSection (gaugeField he u g x) ρ t z =
      g (T (t, z / ρ)) * T.secondSection x ρ t z := by
  simp only [secondSection, gaugeField, hT.direction_eq (t, z / ρ) hz]
  apply Complex.ext <;> simp [spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The distance of a pair from a pair on the plane, in the letters of the tube. -/
theorem norm_extendedSection_sub_le (hρ : 0 < ρ) (w : MonopoleFloer.Field Y) (t : ℝ) (z q a : ℂ) :
    ‖extendedSection (0, w) (T (t, z / ρ)) - pairValue !₂[ρ * q, a] 0‖ ≤
      |T.lineForm w ρ t z + T.rotation t / 2| + ρ * ‖T.planeForm w ρ t z - q‖ +
        ‖T.firstSection w ρ t z - a‖ + ‖T.secondSection w ρ t z‖ / ρ := by
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have key (φ : ℍ[ℝ]) : ‖φ‖ ≤ ‖firstValue φ‖ + ‖secondValue φ‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [← norm_sq_values]
    nlinarith [norm_nonneg (firstValue φ), norm_nonneg (secondValue φ)]
  set V := extendedSection (0, w) (T (t, z / ρ)) - pairValue !₂[ρ * q, a] 0
  have h1 := key V.fst
  have h2 := key V.snd
  have h3 : ‖V‖ ≤ ‖V.fst‖ + ‖V.snd‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg V.fst, norm_nonneg V.snd]
  have e1 : secondValue V.fst = -((T.lineForm w ρ t z + T.rotation t / 2 : ℝ) * I) := by
    apply Complex.ext <;> simp [V, extendedSection_apply, pairValue_components, lineForm, imQ_re,
      imQ_imI, secondValue_apply]
    ring
  have e2 : conj (firstValue V.fst) = -(ρ * (T.planeForm w ρ t z - q)) := by
    have : (ρ : ℂ) * T.planeForm w ρ t z =
        -((w.1 (T (t, z / ρ)) 1 + I * w.1 (T (t, z / ρ)) 2) / 2) := by
      rw [planeForm]
      field_simp
    rw [mul_sub, this]
    apply Complex.ext <;> simp [V, extendedSection_apply, pairValue_components, imQ_imJ, imQ_imK,
      firstValue_apply]
    all_goals ring
  have e3 : secondValue V.snd = T.secondSection w ρ t z / ρ := by
    rw [secondSection, mul_div_cancel_left₀ _ hρ']
    apply Complex.ext <;> simp [V, extendedSection_apply, pairValue_components, secondValue_apply]
  have e4 : conj (firstValue V.snd) = conj (T.firstSection w ρ t z - a) := by
    apply Complex.ext <;> simp [V, extendedSection_apply, pairValue_components, firstSection,
      firstValue_apply]
  rw [← norm_conj, e2, e1, norm_neg, norm_neg, norm_mul, norm_mul, norm_I, mul_one, norm_real,
    norm_real, Real.norm_of_nonneg hρ.le, Real.norm_eq_abs] at h1
  rw [← norm_conj, e4, norm_conj, e3, norm_div, norm_real, Real.norm_of_nonneg hρ.le] at h2
  linarith

end SeibergWitten.VortexLine.LinearTube
