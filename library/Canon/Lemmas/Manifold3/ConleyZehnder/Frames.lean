/-
The Conley–Zehnder index in another frame and from another starting point.
-/
import Canon.Lemmas.Manifold3.ConleyZehnder.Arcs

/-!
# The Conley–Zehnder index and changes of frame

A path of plane linear maps is read in another complex frame by dividing by a path of complex
numbers.  This takes twice the number of turns of that path from the index.  A family of paths in
frames of any size has one index.

## Main results

* `Manifold3.conleyZehnderIndex_of_mul_eq`: the index in another frame.
* `Manifold3.conleyZehnderIndex_eq_of_family`: the index is constant in families.
-/

open Set Complex Real

noncomputable section

namespace Manifold3

variable {Φ Ψ : ℝ → ℂ →L[ℝ] ℂ} {T : ℝ} {v : ℂ}

/-- Positive factors do not change the turns. -/
theorem turns_smul_path (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hne : ∀ t ∈ Icc 0 T, Φ t v ≠ 0) {r : ℝ → ℝ} (hr : ∀ t ∈ Icc 0 T, 0 < r t) :
    turns (fun t => r t • Φ t) T v = turns Φ T v := by
  obtain ⟨φ, hφ, e⟩ := exists_argument hT hc hne
  rw [turns_eq hT hφ fun t ht => ?_, turns_eq hT hφ e]
  obtain ⟨s, hs, es⟩ := e t ht
  exact ⟨r t * s, mul_pos (hr t ht) hs, by
    rw [smul_apply, es, Complex.real_smul]
    push_cast
    ring⟩

/-- Positive factors do not change the index. -/
theorem conleyZehnderIndex_smul_path (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (Φ t)) {r : ℝ → ℝ} (hr : ∀ t ∈ Icc 0 T, 0 < r t) :
    conleyZehnderIndex (fun t => r t • Φ t) T = conleyZehnderIndex Φ T := by
  have h : turns (fun t => r t • Φ t) T '' Metric.sphere 0 1 = turns Φ T '' Metric.sphere 0 1 :=
    image_congr fun v hv => turns_smul_path hT hc (fun t ht h0 =>
      ne_zero_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hv)
        (hinj t ht (h0.trans (map_zero _).symm))) hr
  rw [conleyZehnderIndex, conleyZehnderIndex, h]

/-- **Change of frame.**  In a frame that makes `m` turns with respect to the first one, with
coordinates `c t` in it, the index is smaller by `2m`. -/
theorem conleyZehnderIndex_of_mul_eq (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (Φ t)) {c : ℝ → ℂ} {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 T))
    (hcD : ∀ t ∈ Icc 0 T, ∃ r : ℝ, 0 < r ∧ c t = (r : ℂ) * exp (D t * I)) {m : ℤ}
    (hm : D T - D 0 = m * (2 * π)) (hΨ : ∀ t ∈ Icc 0 T, ∀ v, c t * Ψ t v = Φ t (c 0 * v)) :
    conleyZehnderIndex Ψ T = conleyZehnderIndex Φ T - 2 * m := by
  have hne : ∀ {v : ℂ}, v ≠ 0 → ∀ t ∈ Icc 0 T, Φ t v ≠ 0 := fun hv t ht h0 =>
    hv (hinj t ht (h0.trans (map_zero _).symm))
  have hc0 : c 0 ≠ 0 := by
    obtain ⟨r, hr, e⟩ := hcD 0 (left_mem_Icc.2 hT)
    rw [e]
    exact mul_ne_zero (mod_cast hr.ne') (Complex.exp_ne_zero _)
  have key : ∀ {v : ℂ}, v ≠ 0 → turns Ψ T v = turns Φ T (c 0 * v) - m := fun {v} hv => by
    obtain ⟨φ, hφ, e⟩ := exists_argument hT hc (hne (mul_ne_zero hc0 hv))
    rw [turns_eq hT (φ := fun t => φ t - D t) (hφ.sub hD) fun t ht => ?_, turns_eq hT hφ e]
    · field_simp
      linarith
    obtain ⟨s, hs, es⟩ := e t ht
    obtain ⟨r, hr, er⟩ := hcD t ht
    refine ⟨s / r, div_pos hs hr, ?_⟩
    have hr' : (r : ℂ) ≠ 0 := mod_cast hr.ne'
    have h := hΨ t ht v
    rw [es, er] at h
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, div_mul_div_comm,
      eq_div_iff (mul_ne_zero hr' (Complex.exp_ne_zero _)), ← h]
    ring
  have himage : turns Ψ T '' Metric.sphere 0 1 =
      OrderIso.subRight (m : ℝ) '' (turns Φ T '' Metric.sphere 0 1) := by
    have hmem : ∀ {v : ℂ}, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : ℂ) 1 := fun hv =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv)
    have hv0 : ∀ {v : ℂ}, v ∈ Metric.sphere (0 : ℂ) 1 → v ≠ 0 := fun hv =>
      ne_zero_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hv)
    have hsm : ∀ {v : ℂ}, v ≠ 0 → turns Φ T (‖v‖⁻¹ • v) = turns Φ T v := fun hv =>
      turns_smul hT hc (hne hv) (inv_ne_zero (norm_ne_zero_iff.2 hv))
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' := mul_ne_zero hc0 (hv0 hv)
      exact ⟨_, ⟨_, hmem hv', hsm hv'⟩, (key (hv0 hv)).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv' := div_ne_zero (hv0 hv) hc0
      refine ⟨_, hmem hv', ?_⟩
      rw [key (hv0 (hmem hv')), mul_smul_comm, mul_div_cancel₀ _ hc0]
      exact congrArg (· - (m : ℝ)) (turns_smul hT hc (hne (hv0 hv))
        (inv_ne_zero (norm_ne_zero_iff.2 hv')))
  set S := turns Φ T '' Metric.sphere 0 1
  have hS : ∀ x ∈ S, |x - turns Φ T 1| < 1 / 2 := by
    rintro _ ⟨v, hv, rfl⟩
    exact abs_turns_sub_turns_lt hT hc hinj (ne_zero_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hv))
      one_ne_zero
  have hS' : S.Nonempty := ⟨_, 1, by simp, rfl⟩
  have hlo : BddBelow S := ⟨turns Φ T 1 - 1 / 2, fun x hx => by linarith [(abs_lt.1 (hS x hx)).1]⟩
  have hhi : BddAbove S := ⟨turns Φ T 1 + 1 / 2, fun x hx => by linarith [(abs_lt.1 (hS x hx)).2]⟩
  rw [conleyZehnderIndex, conleyZehnderIndex, himage, ← OrderIso.map_csInf' _ hS' hlo,
    ← OrderIso.map_csSup' _ hS' hhi, OrderIso.subRight_apply, OrderIso.subRight_apply,
    Int.floor_sub_intCast, Int.ceil_sub_intCast]
  ring

/-- **Families of paths**: a continuous family of paths from the identity that keep the orientation,
with ends of determinant one without the eigenvalue one, has one index. -/
theorem conleyZehnderIndex_eq_of_family {Ψ : ℝ → ℝ → ℂ →L[ℝ] ℂ} (hT : 0 ≤ T)
    (hc : ContinuousOn (fun p : ℝ × ℝ => Ψ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T))
    (hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, 0 < (Ψ s t).det)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, Ψ s 0 = ContinuousLinearMap.id ℝ ℂ)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, (Ψ s T).det = 1)
    (hnd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Ψ s T v = v → v = 0) :
    conleyZehnderIndex (Ψ 0) T = conleyZehnderIndex (Ψ 1) T := by
  set r : ℝ → ℝ → ℝ := fun s t => (√(Ψ s t).det)⁻¹ with hr
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, 0 < r s t := fun s hs t ht =>
    inv_pos.2 (Real.sqrt_pos.2 (hdet s hs t ht))
  have hone : ∀ {s t : ℝ}, (Ψ s t).det = 1 → r s t • Ψ s t = Ψ s t := fun h => by
    rw [hr]
    dsimp only
    rw [h, Real.sqrt_one, inv_one, one_smul]
  have hslice : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → MapsTo (fun t => (s, t)) (Icc 0 T)
      (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) := fun hs t ht => ⟨hs, ht⟩
  have hcr : ContinuousOn (fun p : ℝ × ℝ => r p.1 p.2 • Ψ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T) :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn hc).sqrt.inv₀ fun p hp =>
      (Real.sqrt_pos.2 (hdet p.1 hp.1 p.2 hp.2)).ne').smul hc
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, conleyZehnderIndex (fun t => r s t • Ψ s t) T =
      conleyZehnderIndex (Ψ s) T := fun s hs =>
    conleyZehnderIndex_smul_path hT (hc.comp (f := fun t => (s, t)) (by fun_prop) (hslice hs))
      (fun t ht => (LinearMap.equivOfDetNeZero (Ψ s t : ℂ →ₗ[ℝ] ℂ)
        (hdet s hs t ht).ne').injective) (hpos s hs)
  rw [← hs 0 (left_mem_Icc.2 zero_le_one), ← hs 1 (right_mem_Icc.2 zero_le_one)]
  refine conleyZehnderIndex_eq_of_homotopy (Ψ := fun s t => r s t • Ψ s t) hT hcr fun s hs =>
    ⟨hcr.comp (f := fun t => (s, t)) (by fun_prop) (hslice hs), fun t ht => ?_, ?_, fun v hv => ?_⟩
  · have h : (r s t • Ψ s t).det = r s t ^ Module.finrank ℝ ℂ * (Ψ s t).det :=
      LinearMap.det_smul (r s t) (Ψ s t : ℂ →ₗ[ℝ] ℂ)
    rw [h, Complex.finrank_real_complex, hr]
    dsimp only
    rw [inv_pow, Real.sq_sqrt (hdet s hs t ht).le, inv_mul_cancel₀ (hdet s hs t ht).ne']
  · exact (hone (by rw [h0 s hs]; exact LinearMap.det_id)).trans (h0 s hs)
  · exact hnd s hs v (by rwa [hone (h1 s hs)] at hv)

end Manifold3

end
