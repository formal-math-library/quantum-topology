/-
The part of a spinor along the field near a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.RayPart
import Canon.Lemmas.SeibergWitten.MovingField.Coordinates
import Canon.Lemmas.SeibergWitten.MovingPath.Basic

/-!
# The part of a spinor along the field near a flat ray

In flat coordinates near a zero of the field, the part of a spinor along the field is a multiple of
an explicit vacuum. So its zeros are those of a function on `ℂ × ℂ`.

## Main results

* `SeibergWitten.FlatRay.norm_sq_alphaPart_eq`: the length of this part.
* `SeibergWitten.FlatRay.norm_sq_alphaField_eq`: the same for a path of connections and spinors.
* `SeibergWitten.FlatRay.alphaField_eq_zero_iff`: its zeros in the coordinates of a small scale.
-/

open Complex SeibergWitten.LargeField
open SeibergWitten.MovingField SeibergWitten.MovingPath SeibergWitten.SpinorFlow
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.FlatRay

/-- **The part of a spinor along the field** near a flat ray, in terms of its parts in the
coordinates. -/
theorem norm_sq_alphaPart_eq {v m n d : Fin 3 → ℝ} {w φ : ℍ[ℝ]}
    (hw : IsFlatFrame v n 1 (imQ m) w) (hm : m ⬝ᵥ m = 1) (h0 : v ⬝ᵥ m = 0) {k : ℝ → ℝ} {p : ℂ × ℂ}
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hd : d ⬝ᵥ d = 1)
    (h : k p.1.im • v + ((1 - deriv k p.1.im) * p.2.re) • m - p.2.im • (v ⨯₃ m) = ρ • d)
    (hk : 0 < rayLength k p + rayFst k p) {α β : ℂ × ℂ → ℂ}
    (hα : spinorInner n φ w = √(2 * κ) * α p)
    (hβ : spinorInner n φ (-(imQ m * w)) = √(2 * κ) * β p) :
    ‖alphaPart d n φ‖ ^ 2 = 2 * κ * (rayLength k p * ‖rayPart k α β p‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := norm_sq_rayVacuum hk
  have h3 := norm_sq_add_norm_sq_eq_rayLength h1 h2
  set s := rayVacuumFst k p
  set t := rayVacuumSnd k p
  have hW : raySnd k p = (-p.2.im / 2 : ℝ) + (-((1 - deriv k p.1.im) * p.2.re) / 2 : ℝ) * I := by
    apply Complex.ext <;> simp [raySnd] <;> ring
  set a := k p.1.im
  set b := (1 - deriv k p.1.im) * p.2.re
  have hv := hw.direction
  have h4 : rayLength k p = ρ := by
    have h5 : ρ ^ 2 = a ^ 2 + b ^ 2 + p.2.im ^ 2 := by
      have h6 := congrArg (fun x => x ⬝ᵥ x) h
      simp only [smul_dotProduct, dotProduct_smul, hd] at h6
      rw [smul_eq_mul, smul_eq_mul, mul_one, ← pow_two] at h6
      rw [← h6]
      simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at *
      linear_combination (a ^ 2 + p.2.im ^ 2 * (m 0 * m 0 + m 1 * m 1 + m 2 * m 2)) * hv +
        (b ^ 2 + p.2.im ^ 2) * hm +
          (2 * a * b - p.2.im ^ 2 * (v 0 * m 0 + v 1 * m 1 + v 2 * m 2)) * h0
    rw [rayLength, hW, ← Real.sqrt_sq hρ.le, h5, rayFst, Complex.sq_norm, normSq_add_mul_I]
    congr 1
    ring
  have h5 (q : ℍ[ℝ]) : spinorInner n (alphaPart d n φ) q =
      (spinorInner n φ q + I * spinorInner n (imQ d * φ) q) / 2 := by
    rw [← spinorForm_apply, alphaPart, map_smul, map_sub, spinorForm_apply, spinorForm_apply,
      (spinorInner_mul_imQ hw.spinorDirection _ q).1, real_smul]
    push_cast
    ring
  have h6 (q : ℍ[ℝ]) : ρ * spinorInner n (imQ d * φ) q = a * spinorInner n (imQ v * φ) q +
      b * spinorInner n (imQ m * φ) q - p.2.im * spinorInner n (imQ v * (imQ m * φ)) q := by
    have h7 := congrArg (fun x : Fin 3 → ℝ => spinorForm q n (imQCLM x * φ)) h
    simp only [map_add, map_sub, map_smul, add_mul, sub_mul, smul_mul_assoc, imQCLM_apply,
      spinorForm_apply, real_smul] at h7
    rw [← h7, ← mul_assoc (imQ v), imQ_mul_imQ_eq, h0]
    simp
  have h7 := hw.spinorInner_imQ_mul φ
  have h8 := hw.spinorInner_imQ_mul (imQ m * φ)
  have h9 : rayPart k α β p = (conj s * α p + conj t * β p) / (ρ : ℝ) := by
    rw [← h4, ← h3]
    rfl
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hs : (ρ + a : ℂ) = 2 * (conj s * s) := by
    rw [conj_mul', ← h4, ← h3]
    have h10 : a = ‖s‖ ^ 2 - ‖t‖ ^ 2 := h1.symm
    rw [h10]
    push_cast
    ring
  have ht : (ρ - a : ℂ) = 2 * (conj t * t) := by
    rw [conj_mul', ← h4, ← h3]
    have h10 : a = ‖s‖ ^ 2 - ‖t‖ ^ 2 := h1.symm
    rw [h10]
    push_cast
    ring
  have hst : (-p.2.im - b * I : ℂ) = 2 * (conj s * t) := by
    rw [h2, hW]
    push_cast
    ring
  have hts : (-p.2.im + b * I : ℂ) = 2 * (conj t * s) := by
    have h10 := congrArg conj hst
    simp only [map_sub, map_neg, map_mul, conj_ofReal, conj_I, conj_conj, map_ofNat] at h10
    linear_combination h10
  have h10 : (spinorInner n φ w + I * spinorInner n (imQ d * φ) w) / 2 =
      √(2 * κ) * (s * rayPart k α β p) := by
    have h12 := h6 w
    rw [h7.1, h8.1, h7.2.2.1, hα, hβ] at h12
    rw [h9, hα, mul_div_assoc', mul_div_assoc', div_eq_div_iff two_ne_zero hρ']
    linear_combination I * h12 + √(2 * κ) * α p * hs + √(2 * κ) * β p * hts +
      (-a * √(2 * κ) * α p + p.2.im * √(2 * κ) * β p) * I_sq
  have h11 : (spinorInner n φ (-(imQ m * w)) + I * spinorInner n (imQ d * φ) (-(imQ m * w))) / 2 =
      √(2 * κ) * (t * rayPart k α β p) := by
    have h12 := h6 (-(imQ m * w))
    rw [h7.2.1, h8.2.1, h7.2.2.2, hα, hβ] at h12
    rw [h9, hβ, mul_div_assoc', mul_div_assoc', div_eq_div_iff two_ne_zero hρ']
    linear_combination I * h12 + √(2 * κ) * β p * ht + √(2 * κ) * α p * hst +
      (a * √(2 * κ) * β p + p.2.im * √(2 * κ) * α p) * I_sq
  rw [hw.norm_sq_eq_add, h5, h5, h10, h11, h4, ← h3.trans h4]
  simp only [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- **The part along the field** of a path of connections and spinors, in flat coordinates. -/
theorem norm_sq_alphaField_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y}
    {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f) (hw : IsFlatFrame v n 1 (imQ m) w) {κ : ℝ}
    (hκ : 0 < κ) {k : ℝ → ℝ} {p : ℂ × ℂ} (hk : 0 < k p.1.im)
    (hn : direction he u (f (p.1.im, p.2)) = n) {d : ℝ → Y → Fin 3 → ℝ}
    (hd : d p.1.re (f (p.1.im, p.2)) ⬝ᵥ d p.1.re (f (p.1.im, p.2)) = 1)
    (hρ : ∃ ρ : ℝ, 0 < ρ ∧ k p.1.im • v + ((1 - deriv k p.1.im) * p.2.re) • m -
      p.2.im • (v ⨯₃ m) = ρ • d p.1.re (f (p.1.im, p.2))) (z : ℝ → MonopoleFloer.Field Y) :
    ‖alphaField he u d z p.1.re (f (p.1.im, p.2))‖ ^ 2 = 2 * κ * (rayLength k p *
      ‖rayPart k (coordinatePart κ n w f z) (coordinatePart κ n (-(imQ m * w)) f z) p‖ ^ 2) := by
  obtain ⟨ρ, hρ, h⟩ := hρ
  have h1 (w' : ℍ[ℝ]) : spinorInner n ((z p.1.re).2 (f (p.1.im, p.2))) w' =
      √(2 * κ) * coordinatePart κ n w' f z p :=
    (mul_div_cancel₀ _ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity)))).symm
  rw [alphaField, hn]
  exact norm_sq_alphaPart_eq hw hf.dotProduct_plane hf.dotProduct_eq_zero hκ hρ hd h
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hk) (h1 w) (h1 _)

/-- **The zeros of the part along the field** near a flat zero of the field, in the coordinates of a
small scale. -/
theorem alphaField_eq_zero_iff {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y}
    {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f) (hw : IsFlatFrame v n 1 (imQ m) w)
    (hn : ∀ q ∈ D, direction he u (f q) = n) {c : ℝ} (hc : 0 < c) {d : ℝ → Y → Fin 3 → ℝ}
    (hd : ∀ t, ∀ p ∈ D, 0 < p.1 → d t (f p) ⬝ᵥ d t (f p) = 1 ∧ ∃ ρ : ℝ, 0 < ρ ∧
      (c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m) = ρ • d t (f p))
    {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) {t : ℝ} {p : ℝ × ℂ} (hp : p ∈ D) (hp0 : 0 < p.1)
    (z : ℝ → MonopoleFloer.Field Y) :
    alphaField he u d z t (f p) = 0 ↔ rayPart (fun t => c * l ^ 2 * t ^ 3)
      (zoomSection 0 l (coordinatePart κ n w f z))
      (zoomSection 0 l (coordinatePart κ n (-(imQ m * w)) f z)) (l⁻¹ • (t + p.1 * I, p.2)) = 0 := by
  set k : ℝ → ℝ := fun t => c * t ^ 3 with hk
  have h1 (x : ℝ) : deriv k x = 3 * c * x ^ 2 := by
    simp only [hk, deriv_const_mul_field, deriv_pow_field]
    push_cast
    ring
  have h2 : zoomProfile (0 : ℂ).im l k = fun t => c * l ^ 2 * t ^ 3 := by
    funext x
    rw [zoomProfile, hk, zero_im, zero_add]
    field_simp
  have h3 := rayPart_zoom (k := k) hl 0 (coordinatePart κ n w f z)
    (coordinatePart κ n (-(imQ m * w)) f z) (l⁻¹ • ((t + p.1 * I, p.2) : ℂ × ℂ))
  rw [h2, smul_inv_smul₀ hl.ne', Prod.mk_zero_zero, zero_add] at h3
  have hkp : 0 < k p.1 := by positivity
  obtain ⟨h4, h5⟩ := hd t p hp hp0
  have h6 := norm_sq_alphaField_eq (he := he) (u := u) (k := k) (p := (t + p.1 * I, p.2)) hf hw hκ
    (d := d) (by simpa using hkp) (by simpa using hn p hp) (by simpa using h4)
    (by simpa [h1] using h5) z
  have h7 : 0 < rayLength k (t + p.1 * I, p.2) := Real.sqrt_pos.2 (by
    have h8 : rayFst k (t + p.1 * I, p.2) = k p.1 := by simp [rayFst]
    rw [h8]
    positivity)
  have h8 : ((t : ℂ) + p.1 * I).re = t ∧ ((t : ℂ) + p.1 * I).im = p.1 := by simp
  simp only [h8] at h6
  rw [h3, ← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, h6]
  simp [hκ.ne', h7.ne']

end SeibergWitten.FlatRay
