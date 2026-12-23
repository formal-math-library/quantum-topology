/-
The spinors of ends with many sheets are small only near the sheets.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.PotentialSize
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# Spinors near sheets

In a tube about a closed orbit approximate solutions of the Seiberg-Witten equations are near fields
`P exp g`. Their spinors are small only near the roots of the polynomials.

## Main results

* `SeibergWitten.PlaneVortex.exists_prod_min_le`: the vortices on a plane.
* `SeibergWitten.VortexEnd.exists_prod_min_le_norm_spinor`: the spinors in a tube.
* `SeibergWitten.VortexEnd.HasSheets.exists_min_le_norm_spinor`: the spinors at an end.
-/

open Complex Filter Polynomial SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ}

/-- **A vortex is small** only near its zeros. -/
theorem exists_prod_min_le (hκ : 0 < κ) (m : ℕ) : ∃ c > 0, ∀ (a : Fin m → ℂ) (z : ℂ) (t : ℝ),
    |t - potential κ (∏ i, (X - C (a i))) z| ≤ 1 →
      c * ∏ i, min 1 ‖z - a i‖ ≤ ‖(∏ i, (X - C (a i))).eval z‖ * Real.exp t := by
  obtain ⟨K, hK⟩ := exists_exp_potential_le hκ m
  have hK0 : 0 < K := by
    by_contra! h0
    have h1 := (hK 0 0).1
    have h2 : 0 ≤ Real.exp (potential κ (∏ i : Fin m, (X - C ((0 : Fin m → ℂ) i))) 0) *
        ∏ i : Fin m, (1 + ‖(0 : ℂ) - (0 : Fin m → ℂ) i‖) := by positivity
    nlinarith
  refine ⟨(K * 2 ^ m * Real.exp 1)⁻¹, by positivity, fun a z t ht => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity), eval_prod, norm_prod]
  simp only [eval_sub, eval_X, eval_C]
  set p := potential κ (∏ i, (X - C (a i))) z
  have h1 : (∏ i, min 1 ‖z - a i‖) * ∏ i, (1 + ‖z - a i‖) ≤ 2 ^ m * ∏ i, ‖z - a i‖ := by
    have h2 : (2 : ℝ) ^ m = ∏ _i : Fin m, 2 := by simp
    rw [← Finset.prod_mul_distrib, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
    have h3 := norm_nonneg (z - a i)
    rcases le_total 1 ‖z - a i‖ with h4 | h4
    · rw [min_eq_left h4]
      linarith
    · rw [min_eq_right h4]
      nlinarith
  have h2 : 0 ≤ ∏ i, min 1 ‖z - a i‖ := by positivity
  have h3 : Real.exp p ≤ Real.exp 1 * Real.exp t := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 ht).1])
  calc ∏ i, min 1 ‖z - a i‖
    _ ≤ (∏ i, min 1 ‖z - a i‖) * (K * (Real.exp p * ∏ i, (1 + ‖z - a i‖))) :=
      le_mul_of_one_le_right h2 (hK a z).1
    _ = K * Real.exp p * ((∏ i, min 1 ‖z - a i‖) * ∏ i, (1 + ‖z - a i‖)) := by ring
    _ ≤ K * (Real.exp 1 * Real.exp t) * (2 ^ m * ∏ i, ‖z - a i‖) := by gcongr
    _ = _ := by ring

end SeibergWitten.PlaneVortex

namespace SeibergWitten.VortexEnd

/-- A product of factors all but one of which are not small. -/
private theorem min_mul_prod_le {m : ℕ} {x : Fin m → ℝ} {M δ ρ : ℝ} (hM : 1 ≤ M)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M) (hδ : ∀ i j, i ≠ j → x i < δ → δ ≤ x j) (hρ0 : 0 ≤ ρ)
    (hρ : 1 ≤ ρ * δ) : min 1 (ρ * ∏ i, x i) ≤ M ^ m * ∏ i, min 1 (ρ * x i) := by
  by_cases h : ∃ i, x i < δ
  · obtain ⟨i, hi⟩ := h
    have h1 (j : Fin m) (hj : j ≠ i) : min 1 (ρ * x j) = 1 :=
      min_eq_left (hρ.trans (by gcongr; exact hδ i j hj.symm hi))
    have h2 : ∏ j ∈ Finset.univ.erase i, x j ≤ M ^ m := by
      refine (Finset.prod_le_prod (fun j _ => (hx j).1) fun j _ => (hx j).2).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ hM ((Finset.card_le_univ _).trans_eq (by simp))
    have h3 : 1 ≤ M ^ m := one_le_pow₀ hM
    have h4 := mul_nonneg hρ0 (hx i).1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => min 1 (ρ * x j)) (Finset.mem_univ i),
      Finset.prod_congr rfl fun j hj => h1 j (Finset.ne_of_mem_erase hj), Finset.prod_const_one,
      mul_one]
    rcases le_total 1 (ρ * x i) with h5 | h5
    · rw [min_eq_left h5, mul_one]
      exact (min_le_left _ _).trans h3
    · rw [min_eq_right h5, ← mul_assoc, mul_comm (M ^ m)]
      exact (min_le_right _ _).trans (by gcongr)
  · push Not at h
    have h1 (i : Fin m) : min 1 (ρ * x i) = 1 := min_eq_left (hρ.trans (by gcongr; exact h i))
    simp only [h1, Finset.prod_const_one, mul_one]
    exact (min_le_left _ _).trans (one_le_pow₀ hM)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {κ : ℝ}

/-- **The spinors in a tube** are small only near the roots of the polynomials. -/
theorem exists_prod_min_le_norm_spinor (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hκ : 0 < κ) (m : ℕ) : ∃ c > 0, ∀ {T : LinearTube e} {ν ρ K : ℝ} {R : Set (ℝ × ℝ × ℂ)}
      {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}, 0 ≤ ρ →
      IsNearTubeField he u T κ ν ρ 1 K R P g A φ → ∀ s p, (s, p) ∈ R → ∀ a : Fin m → ℂ,
        P ⟨s, p.1⟩ = ∏ i, (X - C (ρ * a i)) →
        (∀ z, |g ⟨s, p.1⟩ z - potential κ (P ⟨s, p.1⟩) z| ≤ 1) →
          c * (ρ * ∏ i, min 1 (ρ * ‖exp (-(ν * p.1 * I)) * p.2 - a i‖)) ≤ ‖φ s (T p)‖ + 1 := by
  obtain ⟨c, hc, h1⟩ := exists_prod_min_le hκ m
  refine ⟨√(2 * κ) * c, by positivity, fun {T ν ρ K R P g A φ} hρ h s p hp a ha hg => ?_⟩
  obtain ⟨k, θ, -, -, -, -, h2⟩ := h
  have h3 := (h2 s p hp).2
  have h4 : ‖tubeSpinor κ ν k ρ P g s p‖ ≤ ‖φ s (T p)‖ + 1 := by
    rw [← norm_spinorSMul (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 (T p))
      (norm_exp_ofReal_mul_I (θ s (T p)))]
    exact (norm_le_norm_add_norm_sub _ _).trans (by gcongr)
  refine le_trans ?_ h4
  have h5 := h1 (fun i => ρ * a i) (ρ * exp (-(ν * p.1 * I)) * p.2) _ (ha ▸ hg _)
  have h6 (i : Fin m) : ‖ρ * exp (-(ν * p.1 * I)) * p.2 - ρ * a i‖ =
      ρ * ‖exp (-(ν * p.1 * I)) * p.2 - a i‖ := by
    rw [mul_assoc, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hρ]
  have h7 : ‖exp (k * p.1 * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  simp only [h6] at h5
  rw [tubeSpinor, norm_smul, norm_orbitSpinor, Real.norm_of_nonneg (by positivity), norm_mul, h7,
    one_mul, endSection, flatPoint, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ha]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (by positivity))
  ring

/-- **The spinors at an end with many sheets** are small only near the core and the zeros of the
section that is given by the sheets. -/
theorem HasSheets.exists_min_le_norm_spinor
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hκ : 0 < κ) {T : LinearTube e}
    {ν ς S : ℝ} {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ} {a : Fin m → ℂ → ℂ} (ha : HasSheets T ν ς S c a) :
    ∃ S₀, ∀ d > 0, ∀ᶠ c' in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in atTop, ∀ {S' K : ℝ} {g : ℂ → ℂ → ℝ}
      {R : Set (ℝ × ℝ × ℂ)} {A φ : ℝ → Y → ℍ[ℝ]}, S₀ ≤ S' →
      IsNearPotential κ ρ T.period (ς * ν * T.period) S' 1 (sheetPolynomial ρ a) g →
      IsNearTubeField he u T κ ν ρ 1 K R (fun b => sheetPolynomial ρ a (ς * b))
        (fun b => g (ς * b)) A φ → ∀ s p, (s, p) ∈ R → S' < ς * s → d ≤ ‖p.2‖ →
          ‖p.2‖ < T.radius →
            c' * (ρ * min 1 (ρ * ‖endPolynomial T c (ς * s) p‖)) ≤ ‖φ s (T p)‖ + 1 := by
  have hr := T.radius_pos
  obtain ⟨S₀, hS, h1⟩ : ∃ S₀, S ≤ S₀ ∧ ∀ i, ∀ b : ℂ, S₀ < b.re → ‖a i b‖ < T.radius / 12 := by
    have h1 : ∀ᶠ S' in atTop, ∀ i, ∀ b : ℂ, S' < b.re → ‖a i b‖ < T.radius / 12 :=
      eventually_all.2 fun i => by
        have h2 := (ha.isSheets.tendsto i).eventually
          (Metric.ball_mem_nhds 0 (by positivity : 0 < T.radius / 12))
        obtain ⟨S', h3⟩ := eventually_atTop.1 (eventually_comap.1 h2)
        filter_upwards [eventually_ge_atTop S'] with x hx b hb
        simpa using h3 b.re (hx.trans hb.le) b rfl
    obtain ⟨S₀, h2, hS⟩ := (h1.and (eventually_ge_atTop S)).exists
    exact ⟨S₀, hS, h2⟩
  obtain ⟨c₀, hc₀, h2⟩ := exists_prod_min_le_norm_spinor hn1 hκ m
  obtain ⟨c₁, hc₁, h3⟩ := ha.isSheets.exists_le
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 (2 * T.radius) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ le_max_left _ _
  refine ⟨S₀, fun d hd => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (d / (1 + 2 / c₁)) (T.radius / 12) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < c₀ / M ^ m)] with c' hc'
  filter_upwards [eventually_ge_atTop δ⁻¹] with ρ hρ S' K g R A φ hS' hg hA s p hp hs hpd hpr
  have hρ0 : 0 < ρ := (inv_pos.2 hδ0).trans_le hρ
  have hρδ : 1 ≤ ρ * δ := (inv_le_iff_one_le_mul₀ hδ0).1 hρ
  have hb : (ς * ⟨s, p.1⟩ : ℂ) = ⟨ς * s, ς * p.1⟩ := by
    apply Complex.ext <;> simp
  set w := exp (-(ν * p.1 * I)) * p.2 with hw
  have h4 : ‖w‖ = ‖p.2‖ := by
    rw [hw, norm_mul, ← ofReal_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨x, hx⟩ : ∃ x : Fin m → ℝ, ∀ i, x i = ‖w - a i ⟨ς * s, ς * p.1⟩‖ := ⟨_, fun _ => rfl⟩
  have h5 (i : Fin m) : ‖a i ⟨ς * s, ς * p.1⟩‖ < T.radius / 12 := h1 i _ (hS'.trans_lt hs)
  have h6 := h2 hρ0.le hA s p hp (fun i => a i ⟨ς * s, ς * p.1⟩) (by rw [hb]; rfl) fun z => by
    have h7 := hg.norm_le 0 ⟨ς * s, ς * p.1⟩ z (by omega) hs
    simpa [hb, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hρ0.ne')] using h7
  simp only [← hw, ← hx] at h6
  have h7 : min 1 (ρ * ‖endPolynomial T c (ς * s) p‖) ≤ M ^ m * ∏ i, min 1 (ρ * x i) := by
    by_cases hp6 : ‖p.2‖ ≤ T.radius / 6
    · have h8 : T.cutoff (2 * p.2) = 1 := T.cutoff_eq_one (by
        rw [norm_mul, Complex.norm_two]
        linarith)
      have h9 := congrArg norm (ha.eval_eq (ς * s) p.1 p.2 (by linarith))
      have h10 : ‖exp (-(m * ν * p.1 * I))‖ = 1 := by
        rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_mul, ← neg_mul, ← ofReal_neg,
          norm_exp_ofReal_mul_I]
      rw [← hw, norm_mul, h10, one_mul, sheetPolynomial, eval_prod, norm_prod] at h9
      simp only [ofReal_one, one_mul, eval_sub, eval_X, eval_C, ← hx] at h9
      rw [endPolynomial, h8, one_smul, ← h9]
      refine min_mul_prod_le hM1 (fun i => ⟨hx i ▸ norm_nonneg _, ?_⟩) (fun i j hij hi => ?_)
        hρ0.le hρδ
      · rw [hx]
        refine (norm_sub_le _ _).trans ?_
        linarith [h5 i, hM ▸ le_max_right 1 (2 * T.radius)]
      · by_contra! hj
        have h11 := h3 i j hij ⟨ς * s, ς * p.1⟩ (hS.trans_lt (hS'.trans_lt hs))
        have h12 := norm_sub_le_norm_sub_add_norm_sub (a i ⟨ς * s, ς * p.1⟩) w
          (a j ⟨ς * s, ς * p.1⟩)
        have h13 := norm_sub_norm_le w (a i ⟨ς * s, ς * p.1⟩)
        rw [norm_sub_rev _ w, ← hx, ← hx] at h12
        rw [← hx] at h13
        have h14 : ‖a i ⟨ς * s, ς * p.1⟩‖ < 2 * δ / c₁ := by
          rw [lt_div_iff₀ hc₁]
          linarith
        have h15 : δ * (1 + 2 / c₁) ≤ d :=
          (le_div_iff₀ (by positivity)).1 (hδ ▸ min_le_left _ _)
        have h16 : δ * (1 + 2 / c₁) = δ + 2 * δ / c₁ := by ring
        linarith
    · have h8 (i : Fin m) : min 1 (ρ * x i) = 1 := by
        refine min_eq_left (hρδ.trans ?_)
        gcongr
        have h9 := norm_sub_norm_le w (a i ⟨ς * s, ς * p.1⟩)
        rw [← hx] at h9
        linarith [h5 i, hδ ▸ min_le_right (d / (1 + 2 / c₁)) (T.radius / 12)]
      simp only [h8, Finset.prod_const_one, mul_one]
      exact (min_le_left _ _).trans (one_le_pow₀ hM1)
  refine le_trans ?_ h6
  calc _ ≤ c₀ / M ^ m * (ρ * (M ^ m * ∏ i, min 1 (ρ * x i))) := by gcongr; exact hc'.2
    _ = _ := by field_simp

end SeibergWitten.VortexEnd
