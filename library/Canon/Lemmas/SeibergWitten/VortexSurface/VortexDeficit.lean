/-
The energy density of a vortex along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroVolume

/-!
# The deficit of the vortex along a curve

The spinor of the vortex along the zeros of a section `σ` is shorter than that of the vacuum. The
difference of the squares of the lengths is large at the zeros, where the profile of the vortex
changes as well. We compare the derivatives of both.

## Main definition

* `SeibergWitten.VortexSurface.deficit`: the difference.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_sub_deficit_le`: spinors near that of the vortex.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_le_integral_deficit`: the derivatives of the
  deficit and the profile.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Slope

variable {κ C δ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) (hκ : 0 < κ) (hC : HasRadialBounds g C δ)
include hg

/-- The integral of the curvature over a disc, compared with the square of the radius. -/
private theorem monotoneOn_slope {c R : ℝ}
    (hc : ∀ r, 0 < r → r < R → 2 * c ≤ κ * (1 - (r * Real.exp (g r)) ^ 2)) :
    MonotoneOn (fun r => -(r ^ 2 * slope g r) - c * r ^ 2) (Icc 0 R) := by
  have h1 (r : ℝ) (hr : 0 < r) := (hasDerivAt_sq_mul_slope hg hr).fun_sub
    ((hasDerivAt_pow 2 r).const_mul c)
  have h2 (r : ℝ) : r ^ 2 * slope g r = r * deriv (fun s : ℝ => g s) r := by
    rcases eq_or_ne r 0 with rfl | h
    · simp
    · rw [slope]
      field_simp
  have h3 : Continuous (deriv fun s : ℝ => g s) :=
    (hg.contDiff.comp Complex.ofRealCLM.contDiff).continuous_deriv (by simp)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R) ?_ ?_ ?_
  · simp only [h2]
    fun_prop
  · rw [interior_Icc]
    exact fun r hr => (h1 r hr.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro r hr
    rw [(h1 r hr.1).deriv]
    have h4 := mul_le_mul_of_nonneg_left (hc r hr.1 hr.2) hr.1.le
    norm_num
    linarith

include hκ hC

/-- The profile of a vortex is decreasing, and slower than the inverse of the radius. -/
theorem sq_mul_slope_mem {r : ℝ} (hr : 0 ≤ r) : r ^ 2 * slope g r ∈ Icc (-1) 0 := by
  have h1 (R : ℝ) := monotoneOn_slope hg (c := 0) (R := R) fun r hr _ => by
    linarith [mul_nonneg hκ.le (hC.one_sub_nonneg r hr.le)]
  simp only [zero_mul, sub_zero] at h1
  constructor
  · have h2 : Tendsto (fun s => 1 + C * Real.exp (-(δ * s))) atTop (𝓝 (1 + C * 0)) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hC.pos)).const_mul C).const_add 1
    have h3 := ge_of_tendsto h2 (b := -(r ^ 2 * slope g r)) <| by
      filter_upwards [eventually_ge_atTop r] with s hs
      have h4 := h1 s ⟨hr, hs⟩ ⟨hr.trans hs, le_rfl⟩ hs
      have h5 := neg_le_of_abs_le (hC.abs_one_add_le (hr.trans hs))
      simp only at h4
      linarith
    linarith
  · have h4 := h1 r ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
    simpa using h4

/-- Near the centre of a vortex its profile is strictly decreasing. -/
theorem slope_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / (2 * C)) : slope g r ≤ -(κ / 4) := by
  have hC0 : 0 < C := one_pos.trans_le hC.one_le
  have h1 := monotoneOn_slope hg (c := κ / 4) (R := 1 / (2 * C)) (fun r hr hr1 => ?_)
    ⟨le_rfl, by positivity⟩ ⟨hr.le, hr1⟩ hr.le
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
      mul_zero, sub_zero] at h1
    refine le_of_mul_le_mul_left ?_ (pow_pos hr 2)
    linarith
  · have h2 : r * Real.exp (g r) ≤ 1 / 2 := by
      refine (mul_le_mul hr1.le (hC.exp_le hr.le) (Real.exp_pos _).le (by positivity)).trans_eq ?_
      field_simp
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith

end Slope

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The square of the length of the spinor of the vacuum minus that of the vortex along the zeros
of `σ`, up to bounded terms. -/
def deficit (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ) (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℝ :=
  2 * κ * ρ ^ 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2)

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
  {κ ρ C K δ : ℝ} {g : ℂ → ℝ}

section Derivative

variable (hg : IsProfile κ g) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))

include hg hρ hn hn1 hv hv1 hσ hσv

omit hρ in
/-- The deficit is smooth. -/
theorem isSmoothFunctionFamily_deficit : IsSmoothFunctionFamily (deficit κ g ρ σ) := by
  have h1 : IsSmoothFunctionFamily fun t y =>
      2 * κ * ρ ^ 2 * (1 - ρ ^ 2 * (‖σ t y‖ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) ^ 2)) :=
    contMDiff_const.mul (contMDiff_const.sub (contMDiff_const.mul
      ((isSmoothFunctionFamily_norm_sq hσ).mul ((Real.contDiff_exp.pow 2).contMDiff.comp
        (contMDiff_profile (ρ := ρ) hg hn hn1 hv hv1 hσ hσv)))))
  refine h1.congr fun p => ?_
  simp only [deficit]
  ring

/-- The derivatives of the deficit. -/
theorem pathDeriv_deficit (t : ℝ) (y : Y) (h : ℍ[ℝ]) : pathDeriv e (deficit κ g ρ σ) t y h =
    -(4 * κ * ρ ^ 4 * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) ^ 2 *
      (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) * ⟪pathDeriv e σ t y h, σ t y⟫) := by
  have hG := contMDiff_profile (ρ := ρ) hg hn hn1 hv hv1 hσ hσv
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2) (t, y) :=
    (isSmoothFunctionFamily_norm_sq hσ).mdifferentiableAt (by simp)
  set F : ℝ → ℝ := fun x => -(2 * κ * ρ ^ 4) * Real.exp x ^ 2
  have hF : HasDerivAt F (-(4 * κ * ρ ^ 4) * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) ^ 2)
      (g (ρ * ‖σ t y‖ : ℝ)) := by
    refine (((Real.hasDerivAt_exp _).pow 2).const_mul _).congr_deriv ?_
    ring
  have h1 : deficit κ g ρ σ =
      fun s z => 2 * κ * ρ ^ 2 + F (g (ρ * ‖σ s z‖ : ℝ)) * ‖σ s z‖ ^ 2 := by
    funext s z
    simp only [deficit, F]
    ring
  have hF1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => F (g (ρ * ‖σ p.1 p.2‖ : ℝ))) (t, y) :=
    ((contDiff_const.mul (Real.contDiff_exp.pow 2)).comp_contMDiff hG).mdifferentiableAt (n := ∞)
      (by simp)
  rw [h1, pathDeriv_add (f := fun _ _ => 2 * κ * ρ ^ 2)
    (g := fun s z => F (g (ρ * ‖σ s z‖ : ℝ)) * ‖σ s z‖ ^ 2) mdifferentiableAt_const (hF1.mul hN),
    pathDeriv_const, pathDeriv_mul (c := fun s z => F (g (ρ * ‖σ s z‖ : ℝ))) hF1 hN,
    pathDeriv_comp (f := fun s z => g (ρ * ‖σ s z‖ : ℝ)) (hG.mdifferentiableAt (by simp))
      hF.differentiableAt, fderiv_eq_smul_deriv, hF.deriv,
    pathDeriv_profile hg hρ hn hn1 hv hv1 hσ hσv, pathDeriv_norm_sq hσ1, smul_eq_mul]
  ring

/-- The size of the derivatives of the deficit. -/
theorem abs_pathDeriv_deficit_le (hκ : 0 < κ) (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    |pathDeriv e (deficit κ g ρ σ) t y h| ≤
      4 * κ * C ^ 3 * K * ρ ^ 3 * Real.exp (-(δ * (ρ * ‖σ t y‖))) * ‖h‖ := by
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have h1 := (abs_real_inner_le_norm (pathDeriv e σ t y h) (σ t y)).trans
    (mul_le_mul_of_nonneg_right (hK.norm_deriv_le t y h) (norm_nonneg _))
  have h2 := hC.abs_one_add_le hr
  have h3 := hC.radius_mul_exp_le hr
  have h4 := hC.exp_le hr
  rw [pathDeriv_deficit hg hρ hn hn1 hv hv1 hσ hσv, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (a := 4 * κ * ρ ^ 4 * _) (by positivity)]
  set E := Real.exp (g (ρ * ‖σ t y‖ : ℝ))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  calc 4 * κ * ρ ^ 4 * E ^ 2 * |1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)| *
        |⟪pathDeriv e σ t y h, σ t y⟫| ≤
      4 * κ * ρ ^ 4 * E ^ 2 * (C * Real.exp (-(δ * (ρ * ‖σ t y‖)))) * (K * ‖h‖ * ‖σ t y‖) := by
        gcongr
    _ = 4 * κ * C * K * ρ ^ 3 * Real.exp (-(δ * (ρ * ‖σ t y‖))) * ‖h‖ *
        (E * (ρ * ‖σ t y‖ * E)) := by ring
    _ ≤ 4 * κ * C * K * ρ ^ 3 * Real.exp (-(δ * (ρ * ‖σ t y‖))) * ‖h‖ * (C * C) := by gcongr
    _ = _ := by ring

/-- The size of the derivatives of the profile. -/
theorem abs_pathDeriv_profile_le (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    |pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y h| ≤ C * K * ρ * ‖h‖ := by
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have h1 := (abs_real_inner_le_norm (pathDeriv e σ t y h) (σ t y)).trans
    (mul_le_mul_of_nonneg_right (hK.norm_deriv_le t y h) (norm_nonneg _))
  rw [pathDeriv_profile hg hρ hn hn1 hv hv1 hσ hσv,
    pathDeriv_norm_sq (hσ.mdifferentiableAt (by simp)), div_mul_eq_mul_div,
    mul_left_comm _ (2 : ℝ), mul_div_cancel_left₀ _ two_ne_zero, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg ρ)]
  calc ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * |⟪pathDeriv e σ t y h, σ t y⟫| ≤
      ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * (K * ‖h‖ * ‖σ t y‖) := by gcongr
    _ = K * ρ * ‖h‖ * (ρ * ‖σ t y‖ * |slope g (ρ * ‖σ t y‖)|) := by ring
    _ ≤ K * ρ * ‖h‖ * C := by
      gcongr
      exact hC.radius_mul_slope_le hr
    _ = _ := by ring

end Derivative

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y] in
/-- The deficit is small off the zeros. -/
theorem deficit_mem (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hC : HasRadialBounds g C δ) (σ : ℝ → Y → ℍ[ℝ])
    (t : ℝ) (y : Y) : deficit κ g ρ σ t y ∈
      Icc 0 (2 * κ * C * ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖)))) := by
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have h1 := hC.one_sub_nonneg _ hr
  refine ⟨mul_nonneg (by positivity) h1, ?_⟩
  have h2 := (le_mul_of_one_le_left h1 (one_le_pow₀ (by linarith))).trans (hC.mul_one_sub_le _ hr)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

/-- **The deficit of a field near the vortex.** -/
theorem exists_abs_sub_deficit_le (hκ : 0 < κ) (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y))) :
    ∃ M, 0 ≤ M ∧ ∀ ρ, 1 ≤ ρ → ∀ t y φ, ‖φ - vortexSpinor κ g ρ σ B t y‖ ≤ 2 * ρ →
      |2 * κ * ρ ^ 2 - ‖φ‖ ^ 2 - deficit κ g ρ σ t y| ≤
        M * (1 + ρ * ‖φ - vortexSpinor κ g ρ σ B t y‖) := by
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  set S := (√(2 * κ) + √(κ / 2)) * (C ^ 2 * K) with hS
  refine ⟨max ((√(κ / 2) * C ^ 2 * K) ^ 2) (2 * S + 2), by positivity, fun ρ hρ t y φ h => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have h2 := hC.one_sub_mul_exp_neg_le_const hr
  have h3 := hC.one_sub_mul_exp_neg_nonneg hr
  set x := g (ρ * ‖σ t y‖ : ℝ)
  set d := √(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp x) ^ 2) * Real.exp (-x)
  have h0 : ⟪B t y, σ t y⟫ = 0 := by
    rw [Quaternion.inner_def, re_mul_star_eq_zero (hv1 _ _) (hσv _ _) (hBv _ _)]
  have h5 : ‖vortexSpinor κ g ρ σ B t y‖ ^ 2 =
      2 * κ * ρ ^ 2 - deficit κ g ρ σ t y + ‖d • B t y‖ ^ 2 := by
    have e1 : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
    rw [show vortexSpinor κ g ρ σ B t y = (ρ ^ 2 * √(2 * κ) * Real.exp x) • σ t y + d • B t y
      from rfl, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm, h0,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, e1, deficit]
    ring
  have h6 : ‖d • B t y‖ ≤ √(κ / 2) * C ^ 2 * K := by
    rw [norm_smul, Real.norm_eq_abs, show d = √(κ / 2) * ((1 - (ρ * ‖σ t y‖ * Real.exp x) ^ 2) *
      Real.exp (-x)) from mul_assoc _ _ _, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      (hK.norm_spinor_le t y) (norm_nonneg _) (by positivity)
  have h7 := norm_vortexSpinor_le (κ := κ) hC hK hρ t y
  rw [← hS] at h7
  have h8 := abs_norm_sub_norm_le φ (vortexSpinor κ g ρ σ B t y)
  have h9 : |‖φ‖ ^ 2 - ‖vortexSpinor κ g ρ σ B t y‖ ^ 2| ≤
      (2 * S + 2) * (ρ * ‖φ - vortexSpinor κ g ρ σ B t y‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul (b := (2 * S + 2) * ρ) ?_ h8 (abs_nonneg _) (by positivity)).trans_eq
      (mul_assoc _ _ _)
    linarith [(abs_le.1 h8).2]
  have h10 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  rw [show 2 * κ * ρ ^ 2 - ‖φ‖ ^ 2 - deficit κ g ρ σ t y =
    -(‖d • B t y‖ ^ 2 + (‖φ‖ ^ 2 - ‖vortexSpinor κ g ρ σ B t y‖ ^ 2)) by rw [h5]; ring, abs_neg,
    mul_add, mul_one]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h9.trans ?_))
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact h10.trans (le_max_left _ _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

section Energy

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

include he in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Derivatives of smooth functions along continuous fields are continuous. -/
theorem continuous_pathDeriv {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    {q : ℝ → Y → ℍ[ℝ]} (hq : Continuous fun p : ℝ × Y => q p.1 p.2) :
    Continuous fun p : ℝ × Y => pathDeriv e f p.1 p.2 (q p.1 p.2) := by
  simp only [pathDeriv_eq_sum f _ _ (q _ _), smul_eq_mul]
  exact continuous_finsetSum _ fun k _ => (continuous_const.inner hq).mul
    (contMDiff_pathDeriv he hf (unit k)).continuous

variable {Ω : Set (ℝ × Y)}

/-- **The energy of the vortex** where the curve changes with the time. -/
theorem IsNormalSection.exists_le_integral_deficit
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) (hκ : 0 < κ)
    (hg : IsProfile κ g) {χ : ℝ → Y → ℝ} (hχ : IsTestField Ω χ) (hχ0 : ∀ t y, 0 ≤ χ t y)
    {p₀ : ℝ × Y} (h0 : σ p₀.1 p₀.2 = 0) (hp : 0 < χ p₀.1 p₀.2)
    (h1 : deriv (fun s => σ s p₀.2) p₀.1 ≠ 0) : ∃ c ρ₀ : ℝ, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ → 0 < ρ →
      c * ρ ^ 2 ≤ ∫ p : ℝ × Y, χ p.1 p.2 * (pathDeriv e (deficit κ g ρ σ) p.1 p.2 1 *
          pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) p.1 p.2 1 +
        pathDeriv e (deficit κ g ρ σ) p.1 p.2 (imQ (v p.1 p.2)) *
          pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) p.1 p.2 (imQ (v p.1 p.2)))
            ∂(volume.prod (frameVolume e)) := by
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  have hC0 : 0 < C := one_pos.trans_le hC.one_le
  set A := deriv (fun s => σ s p₀.2) p₀.1
  set m := χ p₀.1 p₀.2
  have hA0 : 0 < ‖A‖ := norm_pos_iff.2 h1
  have hpΩ : p₀ ∈ Ω := hχ.2.2 (subset_tsupport _ hp.ne')
  have hA : imQ (v p₀.1 p₀.2) * A = A * imQ (direction he u p₀.2) := by
    have h2 := hσ.imQ_mul_derivMap hn hv h0 (unit 0)
    rwa [derivMap_apply, pathDeriv_unit_zero] at h2
  have hW : ∀ᶠ q : ℝ × Y in 𝓝 p₀,
      m / 2 < χ q.1 q.2 ∧ ‖deriv (fun s => σ s q.2) q.1 - A‖ < ‖A‖ / 16 := by
    refine ((hχ.1.continuous.tendsto p₀).eventually_const_lt (half_lt_self hp)).and ?_
    have h2 : Continuous fun q : ℝ × Y => ‖deriv (fun s => σ s q.2) q.1 - A‖ :=
      ((IsSmoothFunctionFamily.deriv hσ.contMDiff).continuous.sub continuous_const).norm
    refine (h2.tendsto p₀).eventually_lt_const ?_
    rw [sub_self, norm_zero]
    positivity
  obtain ⟨c, r₀, hc, hr₀, hsec⟩ := hσ.exists_le_measure_sector hn hn1 hv hv1 hpΩ h0 hA h1 hW
  set s := 1 / (2 * C) with hs
  have hs0 : 0 < s := by positivity
  refine ⟨m / 2 * (κ / 4 * (2 * κ)) * (‖A‖ / 16 * s * (1 / (2 * C))) ^ 2 * (c * s ^ 2), s / r₀,
    by positivity, fun ρ hρ hρ0 => ?_⟩
  have hr : s / ρ ≤ r₀ := (div_le_comm₀ hr₀ hρ0).1 hρ
  have hD := isSmoothFunctionFamily_deficit (ρ := ρ) hg hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
  have hG : IsSmoothFunctionFamily fun t y => g (ρ * ‖σ t y‖ : ℝ) :=
    contMDiff_profile hg hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
  have hvc : Continuous fun p : ℝ × Y => imQ (v p.1 p.2) := imQCLM.continuous.comp hv.continuous
  set F := fun p : ℝ × Y => χ p.1 p.2 * (pathDeriv e (deficit κ g ρ σ) p.1 p.2 1 *
      pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) p.1 p.2 1 +
    pathDeriv e (deficit κ g ρ σ) p.1 p.2 (imQ (v p.1 p.2)) *
      pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) p.1 p.2 (imQ (v p.1 p.2))) with hFdef
  have := isFiniteMeasure_frameVolume he
  have hint : Integrable F (volume.prod (frameVolume e)) := by
    refine (hχ.1.continuous.mul (((continuous_pathDeriv (he := he) hD (q := fun _ _ => 1)
      continuous_const).mul (continuous_pathDeriv (he := he) hG (q := fun _ _ => 1)
        continuous_const)).add ((continuous_pathDeriv (he := he) hD
          (q := fun t y => imQ (v t y)) hvc).mul (continuous_pathDeriv (he := he) hG
            (q := fun t y => imQ (v t y)) hvc)))).integrable_of_hasCompactSupport ?_
    exact hχ.2.1.mul_right
  have hF (t : ℝ) (y : Y) : F (t, y) = χ t y * (-(slope g (ρ * ‖σ t y‖)) *
      (2 * κ * (2 * (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)))) *
        (ρ ^ 3 * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2 * (⟪deriv (fun s => σ s y) t, σ t y⟫ ^ 2 +
          ⟪pathDeriv e σ t y (imQ (v t y)), σ t y⟫ ^ 2)) := by
    have h2 : pathDeriv e σ t y 1 = deriv (fun s => σ s y) t := pathDeriv_unit_zero σ t y
    simp only [hFdef, pathDeriv_deficit hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul,
      pathDeriv_profile hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul,
      pathDeriv_norm_sq (hσ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)), h2]
    ring
  have hF0 (p : ℝ × Y) : 0 ≤ F p := by
    have h2 := sq_mul_slope_mem hg hκ hC (r := ρ * ‖σ p.1 p.2‖) (by positivity)
    have h3 : 0 ≤ -slope g (ρ * ‖σ p.1 p.2‖) := by
      rcases eq_or_ne (ρ * ‖σ p.1 p.2‖) 0 with h4 | h4
      · simp [slope, h4]
      · refine le_of_mul_le_mul_left ?_ (pow_pos ((by positivity : 0 ≤ ρ * ‖σ p.1 p.2‖).lt_of_ne'
          h4) 2)
        linarith [h2.2]
    have h4 := h2.1
    refine (mul_nonneg (hχ0 _ _) (mul_nonneg (mul_nonneg (mul_nonneg h3 (mul_nonneg (by positivity)
      ?_)) (sq_nonneg _)) (by positivity))).trans_eq (hF p.1 p.2).symm
    linarith
  have hle : {q : ℝ × Y | q ∈ {q : ℝ × Y | m / 2 < χ q.1 q.2 ∧
      ‖deriv (fun s => σ s q.2) q.1 - A‖ < ‖A‖ / 16} ∧ ‖σ q.1 q.2‖ ≤ s / ρ ∧
        ‖A‖ / 8 * (s / ρ) ≤ ⟪σ q.1 q.2, A⟫} ⊆
      {q | ρ ^ 4 * (m / 2 * (κ / 4 * (2 * κ)) * (‖A‖ / 16 * s * (1 / (2 * C))) ^ 2) ≤ F q} := by
    rintro ⟨t, y⟩ ⟨⟨h2, h3⟩, h4, h5⟩
    replace h4 : ρ * ‖σ t y‖ ≤ s := (le_div_iff₀' hρ0).1 h4
    have h6 : s ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [hC.one_le])
    have h9 : ‖A‖ / 16 * (s / ρ) ≤ ⟪deriv (fun s => σ s y) t, σ t y⟫ := by
      have h10 := (abs_le.1 (abs_real_inner_le_norm (deriv (fun s => σ s y) t - A) (σ t y))).1
      have h11 : ‖deriv (fun s => σ s y) t - A‖ * ‖σ t y‖ ≤ ‖A‖ / 16 * (s / ρ) :=
        mul_le_mul h3.le ((le_div_iff₀' hρ0).2 h4) (norm_nonneg _) (by positivity)
      rw [inner_sub_left, real_inner_comm (σ t y) A] at h10
      linarith
    have h7 : 0 < ρ * ‖σ t y‖ := by
      refine mul_pos hρ0 (norm_pos_iff.2 fun h => ?_)
      rw [h, inner_zero_right] at h9
      exact absurd h9 (not_le.2 (by positivity))
    have h8 := slope_le hg hκ hC h7 h4
    have h10 : 1 / (2 * C) ≤ Real.exp (g (ρ * ‖σ t y‖ : ℝ)) := by
      have h11 := hC.exp_neg_le (ρ * ‖σ t y‖) (by positivity)
      rw [Real.exp_neg] at h11
      refine (div_le_comm₀ (Real.exp_pos _) (mul_pos two_pos hC0)).1 ?_
      rw [one_div]
      refine h11.trans ?_
      nlinarith
    have h12 : 1 ≤ 2 * (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) := by
      have h13 : |slope g (ρ * ‖σ t y‖)| ≤ C := by
        refine (le_mul_of_one_le_left (abs_nonneg _) ?_).trans (hC.mul_slope_le (ρ * ‖σ t y‖)
          (by positivity))
        exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      have h14 : (ρ * ‖σ t y‖) ^ 2 * |slope g (ρ * ‖σ t y‖)| ≤ s ^ 2 * C := by gcongr
      have h15 : s ^ 2 * C ≤ 1 / 2 := by
        rw [sq, mul_assoc, show s * C = 1 / 2 by rw [hs]; field_simp]
        linarith
      have h16 := neg_abs_le (slope g (ρ * ‖σ t y‖))
      nlinarith [sq_nonneg (ρ * ‖σ t y‖)]
    refine le_of_le_of_eq ?_ (hF t y).symm
    have h13 : 0 < -slope g (ρ * ‖σ t y‖) := by linarith
    generalize 2 * (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) = X at h12 ⊢
    generalize slope g (ρ * ‖σ t y‖) = S at h8 h13 ⊢
    have h14 : 0 < X := one_pos.trans_le h12
    calc ρ ^ 4 * (m / 2 * (κ / 4 * (2 * κ)) * (‖A‖ / 16 * s * (1 / (2 * C))) ^ 2) =
        m / 2 * (κ / 4 * (2 * κ * 1) * (ρ ^ 3 * (1 / (2 * C))) ^ 2 *
          (‖A‖ / 16 * (s / ρ)) ^ 2) := by
          field_simp
      _ ≤ χ t y * (-S * (2 * κ * X) * (ρ ^ 3 * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2 *
          ⟪deriv (fun s => σ s y) t, σ t y⟫ ^ 2) := by
        gcongr
        · exact hχ0 t y
        · linarith
      _ ≤ _ := by
        gcongr
        · exact hχ0 t y
        · exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hF0) hint
    (ρ ^ 4 * (m / 2 * (κ / 4 * (2 * κ)) * (‖A‖ / 16 * s * (1 / (2 * C))) ^ 2))
  have h3 := (ENNReal.ofReal_le_iff_le_toReal (hint.measure_ge_lt_top (by positivity)).ne).1
    ((hsec (s / ρ) (by positivity) hr).trans (measure_mono hle))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans h2)
  refine le_of_eq ?_
  field_simp

end Energy

end SeibergWitten.VortexSurface
