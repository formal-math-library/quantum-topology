/-
Vortices along two normal sections of one curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.HarmonicForm
import Canon.Lemmas.SeibergWitten.VortexSurface.ProfileBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexFactors

/-!
# Vortices along two normal sections of one curve

Two normal sections of a holomorphic curve agree up to terms of third order. So the vortices of
width `ρ⁻¹` along them differ by terms of the size `ρ⁻¹`.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_vortex_sub_le`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A function with a decaying derivative, at near radii. -/
private theorem abs_sub_le_of_hasDerivAt {h h' : ℝ → ℝ} {C K r r' : ℝ}
    (hh : ∀ s, 0 < s → HasDerivAt h (h' s) s) (hC : ∀ s, 0 < s → |h' s| ≤ C / (1 + s) ^ 3)
    (hK : 1 ≤ K) (hr : 0 < r) (hr' : r ≤ K * r') :
    |h r' - h r| ≤ C * K ^ 3 / (1 + r) ^ 3 * |r' - r| := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have hr0 : 0 < r' := pos_of_mul_pos_right (hr.trans_le hr') hK0.le
  have hC0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC 1 one_pos)
    exact (div_nonneg_iff.1 h1).elim (·.1) fun h => absurd h.2 (by norm_num)
  refine (convex_uIcc r r').norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h')
    (fun s hs => (hh s ?_).hasDerivWithinAt) (fun s hs => ?_) left_mem_uIcc right_mem_uIcc
  · exact (lt_min hr hr0).trans_le hs.1
  · have h1 : r ≤ K * s := by
      obtain h2 | h2 := min_le_iff.1 hs.1
      · nlinarith
      · exact hr'.trans (mul_le_mul_of_nonneg_left h2 hK0.le)
    have hs0 : 0 < s := (lt_min hr hr0).trans_le hs.1
    refine (hC s hs0).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) hC0
    linarith

/-- The factors in the vortex, at near radii. -/
private theorem exists_abs_factor_sub_le {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f)
    {K : ℝ} (hK : 1 ≤ K) : ∃ C, ∀ ρ a r r' : ℝ, 1 ≤ ρ → 0 < a → r = ρ * a → r ≤ K * r' →
      |r' - r| ≤ ρ * (K * a ^ 3) →
        |r' ^ 2 * slope f r' - r ^ 2 * slope f r| ≤ C * a / ρ ∧
        |r' * Real.exp (f r') - r * Real.exp (f r)| ≤ C / ρ ^ 2 ∧
        |massFactor f r' * Real.exp (-f r') - massFactor f r * Real.exp (-f r)| ≤ C / ρ ^ 2 := by
  obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
  have hC0 := hC.nonneg
  have hC1 := hC.one_le
  have hpow {s : ℝ} (hs : 0 < s) {x D : ℝ} (hx : (1 + s) ^ 4 * x ≤ D * Real.exp (-(δ * s)))
      (hD : 0 ≤ D) : x ≤ D / (1 + s) ^ 4 := by
    rw [le_div_iff₀' (by positivity)]
    exact hx.trans (mul_le_of_le_one_right hD (hC.exp_neg_le_one hs.le))
  have key {h h' : ℝ → ℝ} {D : ℝ} (hh : ∀ s, 0 < s → HasDerivAt h (h' s) s)
      (hD : ∀ s, 0 < s → |h' s| ≤ D / (1 + s) ^ 3) (hD0 : 0 ≤ D) {ρ a r r' : ℝ} (hρ : 1 ≤ ρ)
      (ha : 0 < a) (hr : r = ρ * a) (hr' : r ≤ K * r') (h0 : |r' - r| ≤ ρ * (K * a ^ 3)) :
      |h r' - h r| ≤ D * K ^ 4 / ρ ^ 2 * (r / (1 + r)) ^ 3 := by
    have hρ0 : 0 < ρ := one_pos.trans_le hρ
    have hr0 : 0 < r := hr ▸ mul_pos hρ0 ha
    refine (abs_sub_le_of_hasDerivAt hh hD hK hr0 hr').trans
      ((mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq ?_)
    rw [hr]
    field_simp
  have h4 {s x y D : ℝ} (hs : 0 < s) (hx : x ≤ D / (1 + s) ^ 4) (hy0 : 0 ≤ y) (hy : y ≤ 1 + s)
      (hD : 0 ≤ D) : y * x ≤ D / (1 + s) ^ 3 := by
    refine (mul_le_mul_of_nonneg_left hx hy0).trans ((mul_le_mul_of_nonneg_right hy
      (by positivity)).trans_eq ?_)
    field_simp
  have hmass {s : ℝ} (hs : 0 < s) : massFactor f s ≤ C / (1 + s) ^ 4 :=
    hpow hs (hC.mul_one_sub_le s hs.le) hC0
  have hmass0 {s : ℝ} (hs : 0 < s) : 0 ≤ massFactor f s := hC.one_sub_nonneg s hs.le
  have hmove {s : ℝ} (hs : 0 < s) : |moveFactor f s| ≤ C * C / (1 + s) ^ 4 := by
    rw [moveFactor, abs_mul, Real.abs_exp, mul_div_assoc]
    exact mul_le_mul (hC.exp_le hs.le) (hpow hs (hC.mul_one_add_le s hs.le) hC0) (abs_nonneg _) hC0
  have d1 (s : ℝ) (hs : 0 < s) : HasDerivAt (fun s => s ^ 2 * slope f s)
      (-(κ * s * massFactor f s)) s := by
    simpa only [massFactor, neg_neg] using (hasDerivAt_sq_mul_slope hf hs).fun_neg
  have d2 (s : ℝ) (hs : 0 < s) : HasDerivAt (fun s : ℝ => s * Real.exp (f s)) (moveFactor f s) s :=
    ((hasDerivAt_id s).fun_mul (hasDerivAt_profile hf hs).exp).congr_deriv (by
      simp only [moveFactor, id]; ring)
  have d3 (s : ℝ) (hs : 0 < s) : HasDerivAt (fun s : ℝ => massFactor f s * Real.exp (-f s))
      (-(2 * (s * moveFactor f s) + s * slope f s * (massFactor f s * Real.exp (-f s)))) s := by
    refine ((hasDerivAt_massFactor hf hs).fun_mul
      (hasDerivAt_profile hf hs).fun_neg.exp).congr_deriv ?_
    have h5 : Real.exp (f s) * Real.exp (-f s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (-(2 * s * moveFactor f s)) * h5
  have b1 (s : ℝ) (hs : 0 < s) : |-(κ * s * massFactor f s)| ≤ κ * C / (1 + s) ^ 3 := by
    have h5 := hmass0 hs
    rw [abs_neg, abs_of_nonneg (by positivity), mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h4 hs (hmass hs) hs.le (by linarith) hC0) hκ.le
  have b2 (s : ℝ) (hs : 0 < s) : |moveFactor f s| ≤ C * C / (1 + s) ^ 3 := by
    simpa using h4 hs (hmove hs) zero_le_one (by linarith) (mul_nonneg hC0 hC0)
  have b3 (s : ℝ) (hs : 0 < s) :
      |-(2 * (s * moveFactor f s) + s * slope f s * (massFactor f s * Real.exp (-f s)))| ≤
        (2 * (C * C) + C * (C * C)) / (1 + s) ^ 3 := by
    have h5 := hmass0 hs
    have h6 := h4 hs (hmove hs) hs.le (by linarith) (mul_nonneg hC0 hC0)
    have h7 := hC.radius_mul_slope_le hs.le
    have h8 : massFactor f s * Real.exp (-f s) ≤ C * C / (1 + s) ^ 3 := by
      refine (mul_le_mul (hmass hs) (hC.exp_neg_le s hs.le) (Real.exp_pos _).le
        (by positivity)).trans_eq ?_
      field_simp
    rw [abs_neg, add_div, mul_div_assoc 2, mul_div_assoc C (C * C)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_two, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left h6 zero_le_two
    · rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg (mul_nonneg h5 (Real.exp_pos _).le)]
      exact mul_le_mul h7 h8 (mul_nonneg h5 (Real.exp_pos _).le) hC0
  refine ⟨max (κ * C) (2 * (C * C) + C * (C * C)) * K ^ 4, fun ρ a r r' hρ ha hr hr' h0 => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hr0 : 0 < r := hr ▸ mul_pos hρ0 ha
  have e1 : r / (1 + r) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have e2 : (r / (1 + r)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) e1
  have e3 : (r / (1 + r)) ^ 3 ≤ r := by
    refine (pow_le_of_le_one (by positivity) e1 three_ne_zero).trans ?_
    exact div_le_self hr0.le (by linarith)
  obtain ⟨D, hD⟩ : ∃ D, D = max (κ * C) (2 * (C * C) + C * (C * C)) := ⟨_, rfl⟩
  have hD1 : κ * C ≤ D := hD ▸ le_max_left _ _
  have hD2 : 2 * (C * C) + C * (C * C) ≤ D := hD ▸ le_max_right _ _
  have hCC : C * C ≤ D := by nlinarith [mul_nonneg hC0 hC0, mul_nonneg hC0 (mul_nonneg hC0 hC0)]
  have hD0 : 0 ≤ D := (mul_nonneg hC0 hC0).trans hCC
  rw [← hD]
  refine ⟨?_, ?_, ?_⟩
  · refine (key d1 b1 (by positivity) hρ ha hr hr' h0).trans ?_
    calc κ * C * K ^ 4 / ρ ^ 2 * (r / (1 + r)) ^ 3 ≤ D * K ^ 4 / ρ ^ 2 * r := by gcongr
      _ = D * K ^ 4 * a / ρ := by rw [hr]; field_simp
  · refine (key d2 b2 (by positivity) hρ ha hr hr' h0).trans ?_
    calc C * C * K ^ 4 / ρ ^ 2 * (r / (1 + r)) ^ 3 ≤ D * K ^ 4 / ρ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  · refine (key d3 b3 (by positivity) hρ ha hr hr' h0).trans ?_
    calc (2 * (C * C) + C * (C * C)) * K ^ 4 / ρ ^ 2 * (r / (1 + r)) ^ 3 ≤
          D * K ^ 4 / ρ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [CompactSpace Y] in
/-- The connection of the vacuum does not see positive multiples of the section. -/
private theorem vacuumForm_eq_of_eventually {v v' : ℝ → Y → Fin 3 → ℝ} {σ σ' : ℝ → Y → ℍ[ℝ]} {t : ℝ}
    {y : Y} (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2)
      (t, y))
    (hσ' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ' p.1 p.2)
      (t, y))
    (hσv : imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hσv' : imQ (v' t y) * σ' t y = σ' t y * imQ (direction he u y)) (h0 : σ t y ≠ 0)
    (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), ∃ l : ℝ, 0 < l ∧ σ' p.1 p.2 = l • σ p.1 p.2) :
    vacuumForm he u v' σ' t y = vacuumForm he u v σ t y := by
  have h1 (v : ℝ → Y → Fin 3 → ℝ) : strengthForm e v (fun _ _ => 1) t y = 0 := by
    simp [strengthForm, pathGradient, pathDeriv_const]
  have h0' : σ' t y ≠ 0 := by
    obtain ⟨l, hl, h2⟩ := h.self_of_nhds
    exact h2 ▸ smul_ne_zero hl.ne' h0
  have h2 := vacuumForm_add_strengthForm (μ := fun _ _ => 1) (he := he) (v := v)
    (mdifferentiableAt_const (c := (1 : ℝ))) one_pos hσ hσv h0
  have h3 := vacuumForm_add_strengthForm (μ := fun _ _ => 1) (he := he) (v := v')
    (mdifferentiableAt_const (c := (1 : ℝ))) one_pos hσ' hσv' h0'
  rw [h1, add_zero] at h2 h3
  have h4 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y),
      (√1 / ‖σ' p.1 p.2‖) • σ' p.1 p.2 = (√1 / ‖σ p.1 p.2‖) • σ p.1 p.2 := by
    filter_upwards [h] with p ⟨l, hl, h5⟩
    rw [h5, norm_smul, Real.norm_of_nonneg hl.le, smul_smul]
    congr 1
    field_simp
  rw [h2, h3, harmonicForm, harmonicForm,
    pathDirac_congr (χ := fun s z => (√1 / ‖σ s z‖) • σ s z) rfl h4, h4.self_of_nhds]

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hn hn1

/-- The connection of the vacuum near the curve. -/
private theorem exists_norm_mul_vacuumForm_sub_le {v : ℝ → Y → Fin 3 → ℝ}
    (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B) :
    ∃ C : ℝ, ∀ t y, σ t y ≠ 0 → ‖σ t y‖ * ‖vacuumForm he u v σ t y - P t y‖ ≤ C := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  have hK1 := hK.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  refine ⟨8 * K + 2 * (4 * (K + K * K) + K * K), fun t y h0 => ?_⟩
  have hs0 := norm_pos_iff.2 h0
  have h1 : ‖pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y‖ ≤ 8 * K * ‖σ t y‖ := by
    refine (norm_sum_le_of_le _ (n := fun _ => 2 * (K * ‖σ t y‖)) fun k _ => ?_).trans_eq
      (by simp; ring)
    have h2 := pathDeriv_comp (e := e) (g := fun q : ℍ[ℝ] => ‖q‖ ^ 2)
      (hσ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp))
      (hasStrictFDerivAt_norm_sq _).hasFDerivAt.differentiableAt (unit k)
    have h3 := hK.norm_deriv_le t y (unit k)
    rw [norm_unit, mul_one] at h3
    rw [norm_smul, norm_unit, mul_one, h2, (hasStrictFDerivAt_norm_sq _).hasFDerivAt.fderiv]
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, Real.norm_eq_abs,
      abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have h2 : ‖pathDirac he u P σ t y‖ ≤ 4 * (K + K * K) + K * K := by
    refine (hK.norm_pathDirac_le (M := K + K * K) fun k => ?_).trans ?_
    · have h3 := hK.norm_deriv_le t y (unit k)
      have h4 := (norm_inner_le_norm (𝕜 := ℝ) (P t y) (unit k)).trans_eq
        (by rw [norm_unit, mul_one])
      rw [norm_unit, mul_one] at h3
      refine norm_sub_le_of_le h3 ?_
      rw [norm_smul, norm_mul, norm_mul, norm_imQ (hn1 y), mul_one,
        Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul (by linarith [norm_nonneg ⟪P t y, unit k⟫, hK.norm_form_le t y])
        (hK.norm_le t y) (norm_nonneg _) hK0
    · have := hK.norm_le t y
      gcongr
  have h3 : ‖star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * imQ (v t y) -
      2 * (pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y))‖ ≤
        (8 * K + 2 * (4 * (K + K * K) + K * K)) * ‖σ t y‖ := by
    rw [add_mul]
    refine norm_sub_le_of_le ?_ ?_
    · rwa [norm_mul, norm_star, norm_imQ (hv1 t y), mul_one]
    · have h4 : ‖(2 : ℍ[ℝ])‖ = 2 := (Quaternion.norm_coe 2).trans abs_two
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one, mul_assoc, h4]
      gcongr
  rw [vacuumForm_sub P h0 (hn1 y), norm_smul, norm_star, norm_inv, norm_pow, norm_norm,
    ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  field_simp

/-- **Vortices along two normal sections** that agree up to terms of third order. -/
theorem IsNormalSection.exists_norm_vortex_sub_le {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ}
    (hf : IsProfile κ f) {v v' : ℝ → Y → Fin 3 → ℝ} (hv : HasBoundedDerivs e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hv' : HasBoundedDerivs e v')
    (hv1' : ∀ t y, v' t y ⬝ᵥ v' t y = 1) {Ω Ω' : Set (ℝ × Y)} {σ P B σ' P' B' : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u v Ω σ P B) (hσ' : IsNormalSection he u v' Ω' σ' P' B') (K : ℝ) :
    ∃ C : ℝ, ∀ ρ t y, 1 ≤ ρ →
      (∀ᶠ p : ℝ × Y in 𝓝 (t, y), ∃ l : ℝ, 0 < l ∧ σ' p.1 p.2 = l • σ p.1 p.2) →
      ‖σ t y‖ ≤ K * ‖σ' t y‖ → ‖σ' t y - σ t y‖ ≤ K * ‖σ t y‖ ^ 3 →
      ‖P' t y - P t y‖ ≤ K * ‖σ t y‖ → ‖B' t y - B t y‖ ≤ K * ‖σ t y‖ →
        ‖vortexForm he u v' f ρ P' σ' t y - vortexForm he u v f ρ P σ t y‖ ≤ C / ρ ∧
          ‖vortexSpinor κ f ρ σ' B' t y - vortexSpinor κ f ρ σ B t y‖ ≤ C / ρ := by
  obtain ⟨L, hL⟩ : ∃ L, L = max 1 K := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := hL ▸ le_max_left _ _
  have hKL : K ≤ L := hL ▸ le_max_right _ _
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  obtain ⟨D, hD⟩ := exists_abs_factor_sub_le hκ hf hL1
  obtain ⟨W, hW⟩ := exists_norm_mul_vacuumForm_sub_le hn hn1 hv hv1 hσ
  obtain ⟨M, hM⟩ := hσ.exists_norm_le []
  obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
  have hC0 := hC.nonneg
  refine ⟨max (C * (L * L) + |D| * |W|) (√(2 * κ) * |D| + √(κ / 2) * (|D| * |M| + C * C * (L * L))),
    fun ρ t y hρ h h1 h2 h3 h4 => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hmul {x : ℝ} (hx : 0 ≤ x) : K * x ≤ L * x := mul_le_mul_of_nonneg_right hKL hx
  obtain h0 | h0 := eq_or_ne (σ t y) 0
  · have e1 : σ' t y = 0 := by simpa [h0] using h2
    have e2 : P' t y = P t y := by simpa [h0, sub_eq_zero] using h3
    have e3 : B' t y = B t y := by simpa [h0, sub_eq_zero] using h4
    have e4 : 0 ≤ max (C * (L * L) + |D| * |W|)
        (√(2 * κ) * |D| + √(κ / 2) * (|D| * |M| + C * C * (L * L))) / ρ :=
      div_nonneg (le_max_of_le_left (by positivity)) hρ0.le
    rw [vortexForm_eq hf hρ0 hn hn1 hv.contMDiff hv1 hσ.contMDiff hσ.imQ_mul,
      vortexForm_eq hf hρ0 hn hn1 hv'.contMDiff hv1' hσ'.contMDiff hσ'.imQ_mul, vortexSpinor,
      vortexSpinor]
    simp only [h0, e1, e2, e3]
    simpa using e4
  have ha : 0 < ‖σ t y‖ := norm_pos_iff.2 h0
  have ha' : 0 < ‖σ' t y‖ :=
    pos_of_mul_pos_right (ha.trans_le (h1.trans (hmul (norm_nonneg _)))) hL0
  obtain ⟨d1, d2, d3⟩ := hD ρ ‖σ t y‖ (ρ * ‖σ t y‖) (ρ * ‖σ' t y‖) hρ ha rfl
    ((mul_le_mul_of_nonneg_left (h1.trans (hmul ha'.le)) hρ0.le).trans_eq (by ring)) (by
      rw [← mul_sub, abs_mul, abs_of_pos hρ0]
      exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (h2.trans
        (hmul (by positivity)))) hρ0.le)
  have hr' : 0 ≤ ρ * ‖σ' t y‖ := by positivity
  have hpow {x : ℝ} (hx0 : 0 ≤ x)
      (hx : (1 + ρ * ‖σ' t y‖) ^ 4 * x ≤ C * Real.exp (-(δ * (ρ * ‖σ' t y‖)))) :
      (1 + ρ * ‖σ' t y‖) ^ 2 * x ≤ C := by
    refine le_trans ?_ (hx.trans (mul_le_of_le_one_right hC0 (hC.exp_neg_le_one hr')))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hx0
  have hsize {x : ℍ[ℝ]} (hx : ‖x‖ ≤ K * ‖σ t y‖) : ‖x‖ ≤ L * L * (ρ * ‖σ' t y‖) / ρ := by
    rw [← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ hρ0.ne', mul_assoc]
    exact (hx.trans (hmul ha.le)).trans (mul_le_mul_of_nonneg_left (h1.trans (hmul ha'.le)) hL0)
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) hρ0.le)
    rw [vortexForm_eq hf hρ0 hn hn1 hv.contMDiff hv1 hσ.contMDiff hσ.imQ_mul,
      vortexForm_eq hf hρ0 hn hn1 hv'.contMDiff hv1' hσ'.contMDiff hσ'.imQ_mul]
    have e1 := vacuumForm_eq_of_eventually (v := v) (v' := v') (he := he)
      (hσ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp))
      (hσ'.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)) (hσ.imQ_mul t y)
      (hσ'.imQ_mul t y) h0 h
    simp only [e1]
    obtain ⟨q, hq⟩ : ∃ q, q = (ρ * ‖σ t y‖) ^ 2 * slope f (ρ * ‖σ t y‖) := ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ q, q = (ρ * ‖σ' t y‖) ^ 2 * slope f (ρ * ‖σ' t y‖) := ⟨_, rfl⟩
    rw [← hq, ← hq'] at d1 ⊢
    have e2 : P' t y + -q' • (vacuumForm he u v σ t y - P' t y) -
        (P t y + -q • (vacuumForm he u v σ t y - P t y)) =
          (1 + q') • (P' t y - P t y) - (q' - q) • (vacuumForm he u v σ t y - P t y) := by module
    rw [e2, add_div]
    refine norm_sub_le_of_le ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs]
      have e3 := hpow (abs_nonneg _) (hC.mul_one_add_le _ hr')
      rw [← hq'] at e3
      refine (mul_le_mul_of_nonneg_left (hsize h3) (abs_nonneg _)).trans ?_
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hρ0.le
      nlinarith [abs_nonneg (1 + q'), mul_nonneg hL0 hL0, mul_nonneg hr' (abs_nonneg (1 + q')),
        mul_nonneg (mul_nonneg hr' hr') (abs_nonneg (1 + q'))]
    · rw [norm_smul, Real.norm_eq_abs]
      have e3 : ‖vacuumForm he u v σ t y - P t y‖ ≤ |W| / ‖σ t y‖ := by
        rw [le_div_iff₀' ha]
        exact (hW t y h0).trans (le_abs_self W)
      have e4 : |q' - q| ≤ |D| * ‖σ t y‖ / ρ := d1.trans (by gcongr; exact le_abs_self D)
      refine (mul_le_mul e4 e3 (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) hρ0.le)
    obtain ⟨l, hl, hl1⟩ := h.self_of_nhds
    have hl2 : ‖σ' t y‖ = l * ‖σ t y‖ := by rw [hl1, norm_smul, Real.norm_of_nonneg hl.le]
    obtain ⟨E, hE⟩ : ∃ E, E = ρ * ‖σ t y‖ * Real.exp (f (ρ * ‖σ t y‖ : ℝ)) := ⟨_, rfl⟩
    obtain ⟨E', hE'⟩ : ∃ E, E = ρ * ‖σ' t y‖ * Real.exp (f (ρ * ‖σ' t y‖ : ℝ)) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = massFactor f (ρ * ‖σ t y‖) * Real.exp (-f (ρ * ‖σ t y‖ : ℝ)) :=
      ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b, b = massFactor f (ρ * ‖σ' t y‖) * Real.exp (-f (ρ * ‖σ' t y‖ : ℝ)) :=
      ⟨_, rfl⟩
    have e1 : vortexSpinor κ f ρ σ B t y = (ρ * √(2 * κ) * E) • ‖σ t y‖⁻¹ • σ t y +
        (√(κ / 2) * b) • B t y := by
      rw [vortexSpinor, hE, hb, massFactor, smul_smul, mul_assoc √(κ / 2)]
      congr 2
      field_simp
    have e2 : vortexSpinor κ f ρ σ' B' t y = (ρ * √(2 * κ) * E') • ‖σ t y‖⁻¹ • σ t y +
        (√(κ / 2) * b') • B' t y := by
      rw [vortexSpinor, hE', hb', massFactor, smul_smul, mul_assoc √(κ / 2)]
      congr 1
      nth_rw 2 [hl1]
      rw [smul_smul]
      congr 1
      nth_rw 2 [hl2]
      field_simp
    rw [← hE, ← hE'] at d2
    rw [← hb, ← hb'] at d3
    have e3 : vortexSpinor κ f ρ σ' B' t y - vortexSpinor κ f ρ σ B t y =
        (ρ * √(2 * κ) * (E' - E)) • ‖σ t y‖⁻¹ • σ t y +
          (√(κ / 2)) • ((b' - b) • B t y + b' • (B' t y - B t y)) := by
      rw [e1, e2]
      module
    have e4 : ‖‖σ t y‖⁻¹ • σ t y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
    have e5 : 1 / ρ ^ 2 ≤ 1 / ρ := one_div_le_one_div_of_le hρ0 (by nlinarith)
    have hm := hC.one_sub_nonneg _ hr'
    have hb0 : 0 ≤ b' := hb' ▸ mul_nonneg hm (Real.exp_pos _).le
    have e6 : b' * (ρ * ‖σ' t y‖) ≤ C * C := by
      have e7 := hpow hm (hC.mul_one_sub_le _ hr')
      calc b' * (ρ * ‖σ' t y‖) ≤ massFactor f (ρ * ‖σ' t y‖) * (C * (1 + ρ * ‖σ' t y‖)) *
            (1 + ρ * ‖σ' t y‖) := by
              rw [hb']
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hC.exp_neg_le _ hr') hm)
                (by linarith) hr'
                (mul_nonneg hm (by positivity))
        _ = C * ((1 + ρ * ‖σ' t y‖) ^ 2 * massFactor f (ρ * ‖σ' t y‖)) := by ring
        _ ≤ C * C := mul_le_mul_of_nonneg_left e7 hC0
    rw [e3, add_div]
    refine norm_add_le_of_le ?_ ?_
    · rw [norm_smul, e4, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (d2.trans (div_le_div_of_nonneg_right (le_abs_self D)
        (by positivity))) (by positivity)).trans_eq ?_
      field_simp
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, add_div]
      refine mul_le_mul_of_nonneg_left (norm_add_le_of_le ?_ ?_) (Real.sqrt_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, mul_div_right_comm]
        refine mul_le_mul (d3.trans ?_) ((hM t y).2.2.trans (le_abs_self M)) (norm_nonneg _)
          (by positivity)
        calc D / ρ ^ 2 ≤ |D| * (1 / ρ ^ 2) := by rw [mul_one_div]; gcongr; exact le_abs_self D
          _ ≤ |D| * (1 / ρ) := by gcongr
          _ = |D| / ρ := mul_one_div _ _
      · rw [norm_smul, Real.norm_of_nonneg hb0]
        refine (mul_le_mul_of_nonneg_left (hsize h4) hb0).trans ?_
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hρ0.le
        nlinarith [mul_nonneg hL0 hL0]

end SeibergWitten.VortexSurface
