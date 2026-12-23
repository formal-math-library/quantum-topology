/-
The distance of vortices from the vacuum, off thin tubes about their orbits.
-/
import Canon.Lemmas.SeibergWitten.LargeField.NearOrbits
import Canon.Lemmas.SeibergWitten.VortexLine.NearVortices
import Canon.Lemmas.SeibergWitten.VortexLine.VortexNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOfSpinor

/-!
# Vortices and the vacuum

Off thin tubes about the orbits the spinors of pairs near vortices are near the vacuum. So they turn
about the orbits as the vacuum does.

## Main results

* `SeibergWitten.VortexLine.exists_norm_alphaPath_sub_le`: the distance from the vacuum.
* `SeibergWitten.VortexLine.exists_hasTurns_of_norm_sub_lt`: the turns about the orbits.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.PlaneVortex
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

/-- A path makes the same number of turns as one from which its angle is less than a quarter. -/
theorem SmoothEulerStructure.HasTurns.of_exists_norm_sub_lt {f g : ℝ → ℂ} {n : ℤ}
    (hg : SmoothEulerStructure.HasTurns g n) (hf : Continuous f) (hp : ∀ t, f (t + 1) = f t)
    (h : ∀ t, ∃ r : ℝ, ‖f t - r * g t‖ < r * ‖g t‖) : SmoothEulerStructure.HasTurns f n := by
  have h0 := hg.ne_zero
  obtain ⟨ℓ, hℓ, hℓe, hℓp⟩ := hg
  have hgp (t : ℝ) : g (t + 1) = g t := by
    rw [← hℓe, hℓp, exp_add, exp_int_mul_two_pi_mul_I, mul_one, hℓe]
  have hgc : Continuous g := (continuous_exp.comp hℓ).congr hℓe
  have h1 : SmoothEulerStructure.HasTurns (fun t => f t / g t) 0 := by
    refine .of_slitPlane (hf.div hgc h0) (fun t => .inl ?_) fun t => by rw [hp, hgp]
    obtain ⟨r, hr⟩ := h t
    have h2 : ‖f t / g t - r‖ < r := by
      rw [div_sub' (h0 t), mul_comm, norm_div]
      exact (div_lt_iff₀ (norm_pos_iff.2 (h0 t))).2 hr
    have h4 := (abs_lt.1 ((abs_re_le_norm _).trans_lt h2)).1
    rw [sub_re, ofReal_re] at h4
    linarith
  simpa only [zero_add] using (h1.mul ⟨ℓ, hℓ, hℓe, hℓp⟩).congr fun t => div_mul_cancel₀ _ (h0 t)

/-- A path near one that turns makes the same number of turns. -/
theorem SmoothEulerStructure.HasTurns.of_norm_sub_lt {f g : ℝ → ℂ} {n : ℤ}
    (hg : SmoothEulerStructure.HasTurns g n) (hf : Continuous f) (hp : ∀ t, f (t + 1) = f t)
    (h : ∀ t, ‖f t - g t‖ < ‖g t‖) : SmoothEulerStructure.HasTurns f n :=
  hg.of_exists_norm_sub_lt hf hp fun t => ⟨1, by simpa using h t⟩

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ} {g : ℕ → ℂ → ℝ}
  {ι : Type*} [Finite ι] {T : ι → LinearTube e} {x : MonopoleFloer.Field Y}

/-- **Vortices are near the vacuum** off thin tubes about their orbits. -/
theorem exists_norm_alphaPath_sub_le (hκ : 0 < κ) (hg : ∀ d, IsRadialVortex κ d (g d)) (m : ι → ℕ)
    (hu : ∀ y, u y ≠ 0) (hv : ∀ y, v y ⬝ᵥ v y = 1) (hT : ∀ i, (T i).IsAdapted he u v b)
    (hx : IsVacuum he u v (⋃ i, (T i).orbit) x)
    (hxT : ∀ i, ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < (T i).radius →
      x.2 (T i p) = orbitSpinor ((p.2 / ‖p.2‖) ^ m i)) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w, IsNear T κ (fun i => realConnection (g (m i)))
        (fun i z => z ^ m i * Real.exp (g (m i) z)) x δ ρ w →
      ∀ y, (∀ i, y ∉ (T i).image η) →
        ‖((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) y - x.2 y‖ ≤ ε := by
  have h2κ : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  choose R hR using fun i => (hg (m i)).exists_abs_sub_one_le hκ (half_pos hε)
  obtain ⟨K, hK⟩ := (finite_range fun i => R i / η).bddAbove
  refine ⟨ε / 2 * √(2 * κ), max 1 K, by positivity, fun ρ hρ w hw y hy => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_left _ _).trans hρ)
  have hwα := hw.norm_alphaPath_sub_le hκ hρ0 hu hv hT
  rw [mul_div_cancel_right₀ _ h2κ.ne'] at hwα
  by_cases hy' : ∀ i, y ∉ (T i).image ((T i).radius / 4)
  · have := hwα.2 y hy' (hx.imQ_mul y (notMem_iUnion_orbit hy'))
    linarith
  simp only [not_forall, not_not] at hy'
  obtain ⟨i, p, hp, rfl⟩ := hy'
  have hr := (T i).radius_pos
  have hp1 : η ≤ ‖p.2‖ := not_lt.1 fun h => hy i ⟨p, h, rfl⟩
  have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (hη.trans_le hp1)
  have hp2 : ‖p.2‖ < (T i).radius / 4 := hp
  have h1 := hwα.1 i p (by linarith)
  have h2 : R i ≤ ‖(ρ : ℂ) * p.2‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    have h3 := ((hK ⟨i, rfl⟩).trans (le_max_right _ _)).trans hρ
    exact ((div_le_iff₀ hη).1 h3).trans (by gcongr)
  have h3 := hR i _ h2
  have h4 : orbitSpinor ((ρ * p.2) ^ m i * (Real.exp (g (m i) (ρ * p.2)) : ℂ)) - x.2 (T i p) =
      (‖(ρ : ℂ) * p.2‖ ^ m i * Real.exp (g (m i) (ρ * p.2)) - 1) •
        orbitSpinor ((p.2 / ‖p.2‖) ^ m i) := by
    rw [hxT i p hp0 (by linarith), sub_smul, one_smul, smul_orbitSpinor]
    congr 2
    have h5 : (‖p.2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp0)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, div_pow, mul_pow, mul_pow]
    push_cast
    field_simp
  have h5 : ‖orbitSpinor ((ρ * p.2) ^ m i * (Real.exp (g (m i) (ρ * p.2)) : ℂ)) -
      x.2 (T i p)‖ ≤ ε / 2 := by
    rw [h4, norm_smul, norm_orbitSpinor, norm_pow, norm_div, norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hp0), one_pow, mul_one]
    exact h3
  have h6 := norm_add_le (((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) (T i p) -
    orbitSpinor ((ρ * p.2) ^ m i * (Real.exp (g (m i) (ρ * p.2)) : ℂ)))
    (orbitSpinor ((ρ * p.2) ^ m i * (Real.exp (g (m i) (ρ * p.2)) : ℂ)) - x.2 (T i p))
  rw [sub_add_sub_cancel] at h6
  linarith

omit [IsManifold (𝓡 3) ∞ Y] [Finite ι] in
/-- Off thin tubes spinors with the length of vortices are not small. -/
theorem exists_half_le_norm_sq (hκ : 0 < κ) (hg : ∀ d, IsRadialVortex κ d (g d)) (N : ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ (d : ι → ℕ) (a : Y → ℍ[ℝ]), (∀ i, d i ≤ N) →
      HasVortexNorm T g d (1 / 8) ρ a →
      (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → 7 / 8 ≤ ‖a y‖) →
      ∀ y, (∀ i, y ∉ (T i).image η) → 1 / 2 ≤ ‖a y‖ ^ 2 := by
  choose R hR using fun d => (hg d).exists_abs_sub_one_le hκ (ε := 1 / 8) (by norm_num)
  obtain ⟨K, hK⟩ := ((finite_Iic N).image fun d => R d / η).bddAbove
  refine ⟨max 1 K, fun ρ hρ d a hd ha ha' y hy => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_left _ _).trans hρ)
  by_cases hy' : ∀ i, y ∉ (T i).image ((T i).radius / 4)
  · nlinarith [ha' y hy']
  simp only [not_forall, not_not] at hy'
  obtain ⟨i, p, hp, rfl⟩ := hy'
  have hp1 : η ≤ ‖p.2‖ := not_lt.1 fun h => hy i ⟨p, h, rfl⟩
  have hp2 : ‖p.2‖ < (T i).radius / 4 := hp
  have h1 : R (d i) ≤ ‖(ρ : ℂ) * p.2‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    have h3 := ((hK ⟨d i, hd i, rfl⟩).trans (le_max_right _ _)).trans hρ
    exact ((div_le_iff₀ hη).1 h3).trans (by gcongr)
  have h2 := hR _ _ h1
  rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le] at h2
  have h3 := ha i p (by linarith [(T i).radius_pos])
  nlinarith [(abs_le.1 h2).1, (abs_le.1 h3).1]

omit [Finite ι] in
/-- Spinors near a vacuum turn about the orbits as it does. -/
theorem exists_hasTurns_of_norm_sub_lt {m : ι → ℕ} {a : Y → ℍ[ℝ]}
    (ha : Continuous a) (hav : ∀ y, imQ (v y) * a y = a y * imQ (direction he u y))
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hxT : ∀ i, ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < (T i).radius →
      x.2 (T i p) = orbitSpinor ((p.2 / ‖p.2‖) ^ m i)) {i : ι} {s : ℝ} (hs : 0 < s)
    (hs' : s < (T i).radius) (h : ∀ z : ℂ, ‖z‖ = s → ‖a (T i (0, z)) - x.2 (T i (0, z))‖ < 1) :
    ∃ f : ℝ → ℂ, SmoothEulerStructure.HasTurns f (m i) ∧
      ∀ t : ℝ, a (T i (0, s * exp (2 * Real.pi * t * I))) = orbitSpinor (f t) := by
  have hn (t : ℝ) : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
  have hz (t : ℝ) : ‖(s * exp (2 * Real.pi * t * I) : ℂ)‖ = s := by
    rw [norm_mul, hn, mul_one, norm_real, Real.norm_of_nonneg hs.le]
  have hf (t : ℝ) : orbitSpinor (firstValue (a (T i (0, s * exp (2 * Real.pi * t * I))))) =
      a (T i (0, s * exp (2 * Real.pi * t * I))) := by
    have h1 := hav (T i (0, s * exp (2 * Real.pi * t * I)))
    rw [(hT i).field_eq _ (by simpa only [hz] using hs'),
      (hT i).direction_eq _ (by simpa only [hz] using hs')] at h1
    exact orbitSpinor_firstValue h1
  refine ⟨fun t => firstValue (a (T i (0, s * exp (2 * Real.pi * t * I)))), ?_,
    fun t => (hf t).symm⟩
  have hg : SmoothEulerStructure.HasTurns (fun t : ℝ => exp (2 * Real.pi * t * I) ^ m i) (m i) :=
    ⟨fun t => m i * (2 * Real.pi * t * I), by fun_prop, fun t => by rw [exp_nat_mul], fun t => by
      push_cast
      ring⟩
  refine hg.of_norm_sub_lt ?_ (fun t => ?_) fun t => ?_
  · refine firstValue.continuous.comp (ha.comp (continuous_iff_continuousAt.2 fun t => ?_))
    have h1 : ‖((0 : ℝ), (s * exp (2 * Real.pi * t * I) : ℂ)).2‖ < (T i).radius := by
      simpa only [hz] using hs'
    exact (LinearTube.contMDiffAt h1).continuousAt.comp (f := fun t : ℝ =>
      ((0 : ℝ), (s * exp (2 * Real.pi * t * I) : ℂ))) (by fun_prop)
  · have h1 : exp (2 * Real.pi * (t + 1 : ℝ) * I) = exp (2 * Real.pi * t * I) := by
      rw [← exp_periodic (2 * Real.pi * t * I)]
      push_cast
      ring_nf
    simp only [h1]
  · have h1 := h _ (hz t)
    rw [norm_pow, hn, one_pow]
    have h2 := hxT i (0, s * exp (2 * Real.pi * t * I))
      (norm_pos_iff.1 (by simpa only [hz] using hs)) (by simpa only [hz] using hs')
    rw [hz, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hs.ne')] at h2
    rw [h2] at h1
    refine lt_of_le_of_lt (le_of_eq ?_) ((norm_values_le (φ := _)).1.trans_lt h1)
    rw [map_sub]
    exact congrArg (fun c => ‖_ - c‖) (Complex.ext rfl (neg_neg _).symm)

end SeibergWitten.VortexLine
