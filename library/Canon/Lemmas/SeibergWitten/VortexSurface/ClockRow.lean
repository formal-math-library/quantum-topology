/-
The product of a variation with the field of a clock.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockMode
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStart
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceModes

/-!
# Clocks and the modes of a surface

A clock fixes the translations in time of a trajectory by the product with a field, the derivative
of the perturbation along the clock. Near a holomorphic curve with thin vortices this field is a
multiple of the mode of a normal field of the curve, up to values of the adjoint of the linearised
Seiberg-Witten equations and to fields that are nearly orthogonal to all modes. So the products
with it are those with the mode, for variations on which the linearised equations are small.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_clockField_add`: the field of a clock.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_clock`: the product with the field of a clock.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ : ℝ → Y → ℝ} {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ}
  (h : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g) (hκ : 0 < κ)
  (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
  (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) (hb : ContDiff ℝ ∞ b)
  (hbc : HasCompactSupport b) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
  (hbη : tsupport (fun p : ℝ × Y => clockField he b η p.1 p.2) ⊆ interior Ω)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The normal field of a clock vanishes where the field of the clock does. -/
theorem clockNormal_eq_zero (t : ℝ) (y : Y) (h0 : clockField he b η t y = 0) :
    clockNormal he u v σ b η t y = 0 := by
  have h1 : (2 * b t) • imQ (fun k => frameCurl he (fun i y => η y i) k y) = 0 :=
    congrArg WithLp.fst h0
  rcases smul_eq_zero.1 h1 with h2 | h2
  · rw [clockNormal, (mul_eq_zero.1 h2).resolve_left two_ne_zero, zero_smul]
  · have h3 : pathDeriv e σ t y 0 = 0 :=
      (derivMap_apply (e := e) (σ := σ) (t, y) 0).symm.trans (map_zero _)
    simp [clockNormal, h2, h3, alphaPart]

include h hg hκ hμ hm hμm hμσ hb hbc hη hbη

/-- **The field of a clock at approximate solutions** is the variation for its normal field, up to a
value of the adjoint equation and to fields that are nearly orthogonal to such variations. -/
theorem IsCurveSetting.exists_clockField_add (hσ : IsTransverseSection he u v σ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ρ, 1 ≤ ρ → ∃ U : ℝ → Y → SpinorPair, IsTestField univ U ∧
      (∀ t y, (U t y).fst = 0 ∧ ‖U t y‖ ≤ C / ρ ∧ (clockField he b η t y = 0 → U t y = 0)) ∧
      ∀ A φ : ℝ → Y → ℍ[ℝ],
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
        (∀ p ∈ Ω,
          ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
            ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) →
        let S := tsupport fun p : ℝ × Y => clockField he b η p.1 p.2
        let W t y := clockField he b η t y - pathHessian he u (-1) A φ U t y
        let F t y := ρ • W t y + (2 * √(2 / κ)) • mode v e κ g ρ σ (clockNormal he u v σ b η) t y
        IsTestField S W ∧ pathMean e W ≤ C / ρ ∧ IsTestField S F ∧ ∀ t y,
          ‖F t y‖ ≤ C * (ρ * Real.exp (-(c * ρ * ‖σ t y‖)) + 1) ∧ ∀ w : ℍ[ℝ],
            imQ (v t y) * w = w * imQ (direction he u y) →
              |⟪F t y, modeValue κ g ρ ‖σ t y‖ (star (normalVector e σ t y w) * imQ (v t y)) w⟫| ≤
                C * (ρ * Real.exp (-(c * ρ * ‖σ t y‖))) * ‖w‖ := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hS := isTestField_clockField (he := he) hb hbc hη
  have hsub {W : Type _} [Zero W] {f : ℝ → Y → W}
      (hf : ∀ t y, clockField he b η t y = 0 → f t y = 0) : tsupport (fun p : ℝ × Y => f p.1 p.2) ⊆
        tsupport fun p : ℝ × Y => clockField he b η p.1 p.2 :=
    closure_mono (s := Function.support fun p : ℝ × Y => f p.1 p.2) fun p hp h0 => hp (hf _ _ h0)
  have hS0 (p : ℝ × Y) (hp : p ∉ tsupport fun p : ℝ × Y => clockField he b η p.1 p.2) :
      clockField he b η p.1 p.2 = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => clockField he b η p.1 p.2) hp
  have hq0 := clockNormal_eq_zero (he := he) (u := u) (v := v) (σ := σ) (b := b) (η := η)
  have hq : IsTestField univ (clockNormal he u v σ b η) :=
    isTestField_clockNormal hσ.contMDiff hn h.contMDiff hb hbc hη
  obtain ⟨C₁, c₁, hc₁, h1⟩ := h.exists_clockField_sub hg hκ hμ hm hμm hμσ hb hbc hη hbη
  generalize clockNormal he u v σ b η = q at *
  obtain ⟨b₂, C₂, hb₂, hC₂, h2⟩ := exists_norm_modeValue_le hg hκ
  obtain ⟨K, hK⟩ :=
    h.isNormalSection.exists_fieldBounds hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
  obtain ⟨Q, hQ⟩ := hq.2.1.exists_bound_of_continuous hq.1.continuous
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  -- the size of modes
  obtain ⟨L, hL⟩ : ∃ L, L = C₂ * (4 * K + 1) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have h3 (ρ : ℝ) (hρ : 0 ≤ ρ) (t : ℝ) (y : Y) (w : ℍ[ℝ]) : ‖modeValue κ g ρ ‖σ t y‖
      (star (normalVector e σ t y w) * imQ (v t y)) w‖ ≤
        L * (ρ * Real.exp (-(b₂ * (ρ * ‖σ t y‖)))) * ‖w‖ := by
    have h4 := h2 ρ ‖σ t y‖ (star (normalVector e σ t y w) * imQ (v t y)) w hρ (norm_nonneg _)
    rw [norm_mul, norm_star, norm_imQ (h.dotProduct_self t y), mul_one] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_left ((add_le_add_left (hK.norm_normalVector_le t y w)
      _).trans_eq (add_one_mul _ _).symm) (by positivity)).trans_eq ?_)
    rw [hL]
    ring
  obtain ⟨c, hc, hcc₁, hcb₂⟩ : ∃ c > 0, c ≤ c₁ ∧ c ≤ b₂ :=
    ⟨min c₁ b₂, lt_min hc₁ hb₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * √(2 / κ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN] at h1 ⊢
  obtain ⟨C₄, e4⟩ := h.isNormalSection.exists_pathMean_le_of_isCompact hn hn1 h.contMDiff
    h.dotProduct_self hS.2.1 (fun p hp _ => interior_subset (hbη hp)) hc (D := 3 * |C₁|)
      (W := SpinorPair)
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * |C₁| + N * (L * |Q|) + |C₁| * (1 + 2 * L) + |C₄| := ⟨_, rfl⟩
  have hDC : 3 * |C₁| ≤ D ∧ |C₄| ≤ D := by
    rw [hD]
    have : 0 ≤ N * (L * |Q|) + |C₁| * (1 + 2 * L) := by positivity
    exact ⟨by linarith [abs_nonneg C₄], by linarith [abs_nonneg C₁]⟩
  refine ⟨D, c, (abs_nonneg _).trans hDC.2, hc, fun ρ hρ1 => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨U, hU, hU1, hW⟩ := h1 ρ hρ1
  refine ⟨U, hU, fun t y => ⟨(hU1 t y).1, (hU1 t y).2.1.trans
    (div_le_div_of_nonneg_right (by linarith [le_abs_self C₁, abs_nonneg C₁, hDC.1]) hρ0.le),
      (hU1 t y).2.2⟩, fun A φ hA hφ hAφ => ?_⟩
  intro S W F
  have hWW (t : ℝ) (y : Y) : ∃ W₁ : SpinorPair, ρ * ‖W t y - W₁‖ ≤ 2 * |C₁| ∧
      ‖W₁‖ ≤ C₁ * (Real.exp (-(c₁ * (ρ * ‖σ t y‖))) + ρ⁻¹) ∧ ∀ w : ℍ[ℝ],
        imQ (v t y) * w = w * imQ (direction he u y) → |⟪ρ • W₁ + N • mode v e κ g ρ σ q t y,
          modeValue κ g ρ ‖σ t y‖ (star (normalVector e σ t y w) * imQ (v t y)) w⟫| ≤
            C₁ * (ρ * Real.exp (-(c₁ * (ρ * ‖σ t y‖)))) * ‖w‖ := by
    refine ⟨_, ?_, hW t y⟩
    rw [show W t y = clockField he b η t y - pathHessian he u (-1) A φ U t y from rfl,
      sub_sub_sub_cancel_left, pathHessian_eq_add A φ, add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left (norm_fieldTerm_le (.inr rfl) (hn1 y) _ _ _) hρ0.le).trans ?_
    have h4 := (hU1 t y).2.1
    rw [le_div_iff₀' hρ0] at h4
    by_cases hp : (t, y) ∈ Ω
    · obtain ⟨h5, h6⟩ := hAφ _ hp
      rw [norm_sub_rev] at h5 h6
      have h7 := mul_le_mul_of_nonneg_right (add_le_add h6 h5) (norm_nonneg (U t y))
      have h8 := mul_le_mul_of_nonneg_left h7 hρ0.le
      refine h8.trans ?_
      linarith [le_abs_self C₁]
    · rw [(hU1 t y).2.2 (hS0 (t, y) fun h => hp (interior_subset (hbη h))), norm_zero, mul_zero,
        mul_zero]
      positivity
  have hE {a : ℝ} (ha : c ≤ a) (t : ℝ) (y : Y) :
      Real.exp (-(a * (ρ * ‖σ t y‖))) ≤ Real.exp (-(c * ρ * ‖σ t y‖)) := by
    rw [mul_assoc c]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ha (by positivity)))
  have hW1 (t : ℝ) (y : Y) :
      ρ * ‖W t y‖ ≤ 3 * |C₁| * (ρ * Real.exp (-(c * ρ * ‖σ t y‖)) + 1) := by
    obtain ⟨W₁, h4, h5, -⟩ := hWW t y
    have h6 := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (W t y) W₁) hρ0.le
    have h7 := mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul (le_abs_self C₁)
      (add_le_add_left (hE hcc₁ t y) ρ⁻¹) (by positivity) (abs_nonneg C₁))) hρ0.le
    have h8 : ρ * (|C₁| * (Real.exp (-(c * ρ * ‖σ t y‖)) + ρ⁻¹)) =
        |C₁| * (ρ * Real.exp (-(c * ρ * ‖σ t y‖)) + 1) := by
      field_simp
    have h9 : 0 ≤ |C₁| * (ρ * Real.exp (-(c * ρ * ‖σ t y‖))) := by positivity
    linarith
  have hWt : IsTestField S W :=
    IsTestField.sub ⟨hS.1, hS.2.1, subset_rfl⟩ (IsTestField.pathHessian (he := he)
      h.contMDiff_field h.field_ne_zero hA hφ ⟨hU.1, hU.2.1, hsub fun t y => (hU1 t y).2.2⟩ (-1))
  have hMt : IsTestField S (mode v e κ g ρ σ q) := by
    have h4 :=
      isTestField_mode hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff hσ.imQ_mul hq
    refine ⟨h4.1, h4.2.1, hsub fun t y h5 => ?_⟩
    simp [mode, modeValue, normalVector, hq0 t y h5]
  have hFt : IsTestField S F := by
    have h4 := (hWt.smul ρ).sub (hMt.smul (-N))
    simpa only [neg_smul, sub_neg_eq_add] using h4
  refine ⟨hWt, ?_, hFt, fun t y => ⟨?_, fun w hw => ?_⟩⟩
  · have h4 := e4 ρ hρ0 (fun t y => ρ • W t y) (fun p hp => by rw [hWt.apply_eq_zero hp, smul_zero])
      fun t y => by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        exact hW1 t y
    rw [pathMean_const_smul, abs_of_pos hρ0] at h4
    rw [le_div_iff₀' hρ0]
    exact h4.trans ((le_abs_self C₄).trans hDC.2)
  · have h4 := (h3 ρ hρ0.le t y (q t y)).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hE hcb₂ t y) hρ0.le) hL0) ((hQ (t, y)).trans (le_abs_self Q))
        (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hN0, hD]
    have h5 := mul_le_mul_of_nonneg_left h4 hN0
    have h6 : 0 ≤ N * (L * |Q|) + (|C₁| * (1 + 2 * L) + |C₄|) *
      (ρ * Real.exp (-(c * ρ * ‖σ t y‖)) + 1) := by positivity
    refine (add_le_add (hW1 t y) h5).trans ?_
    linarith
  · obtain ⟨W₁, h4, -, h5⟩ := hWW t y
    have h6 : F t y = ρ • W₁ + N • mode v e κ g ρ σ q t y + ρ • (W t y - W₁) := by
      simp only [F, smul_sub]
      abel
    rw [h6, inner_add_left]
    refine (abs_add_le _ _).trans ((add_le_add (h5 w hw) (abs_real_inner_le_norm _ _)).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg hρ0.le, hD]
    have h7 := mul_le_mul h4 ((h3 ρ hρ0.le t y w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE hcb₂ t y) hρ0.le) hL0)
        (norm_nonneg w))) (norm_nonneg _) (by positivity)
    have h8 := mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C₁)
      (mul_le_mul_of_nonneg_left (hE hcc₁ t y) hρ0.le) (by positivity) (abs_nonneg C₁))
        (norm_nonneg w)
    have h9 : 0 ≤ (3 * |C₁| + N * (L * |Q|) + |C₄|) * (ρ * Real.exp (-(c * ρ * ‖σ t y‖))) *
      ‖w‖ := by positivity
    linarith

/-- **The product with the field of a clock** is the product with the mode of its normal field, up
to a small error, if a value of the adjoint equation is subtracted. -/
theorem IsCurveSetting.exists_clock (hσ : IsTransverseSection he u v σ) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ U : ℝ → Y → SpinorPair, IsTestField univ U ∧
      (∀ t y, (U t y).fst = 0 ∧ ‖U t y‖ ≤ C / ρ ∧ (clockField he b η t y = 0 → U t y = 0)) ∧
      ∀ A φ : ℝ → Y → ℍ[ℝ],
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
        (∀ p ∈ Ω,
          ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
            ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) →
        let W t y := clockField he b η t y - pathHessian he u (-1) A φ U t y
        pathMean e W ≤ C / ρ ∧ ∀ V : ℝ → Y → SpinorPair, IsTestField univ V →
          |ρ * (∫ p : ℝ × Y, ⟪W p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
            2 * √(2 / κ) * √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
              ∫ p : ℝ × Y, ⟪unitMode he u v κ g σ d foot (clockNormal he u v σ b η) ρ p.1 p.2,
                V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
            C / ρ * (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hS := isTestField_clockField (he := he) hb hbc hη
  have hq : IsTestField Ω (clockNormal he u v σ b η) :=
    IsTestField.of_eq_zero ⟨hS.1, hS.2.1, hbη.trans interior_subset⟩
      (isTestField_clockNormal hσ.contMDiff hn h.contMDiff hb hbc hη).1 clockNormal_eq_zero
  obtain ⟨D, c, hD, hc, h1⟩ := h.exists_clockField_add hg hκ hμ hm hμm hμσ hb hbc hη hbη hσ
  obtain ⟨C₃, ρ₃, e3⟩ := h.exists_abs_integral_inner_le hσ hg hκ hμ hm hμm hμσ hS.2.1 hbη hc D
  obtain ⟨C₅, e5⟩ := h.exists_abs_integral_mode_sub_le hσ hg hκ hq
    (imQ_mul_clockNormal hn1 h.dotProduct_self)
  generalize clockNormal he u v σ b η = q at *
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * √(2 / κ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN] at h1 ⊢
  refine ⟨D + |C₃| + N * |C₅|, max 1 ρ₃, fun ρ hρ => ?_⟩
  obtain ⟨hρ1, r3⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hDC : D / ρ ≤ (D + |C₃| + N * |C₅|) / ρ :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg C₃, mul_nonneg hN0 (abs_nonneg C₅)]) hρ0.le
  obtain ⟨U, hU, hU1, hW⟩ := h1 ρ hρ1
  refine ⟨U, hU, fun t y => ⟨(hU1 t y).1, (hU1 t y).2.1.trans hDC, (hU1 t y).2.2⟩,
    fun A φ hA hφ hAφ => ?_⟩
  intro W
  obtain ⟨hWt, hWm, hFt, hF⟩ := hW A φ hA hφ hAφ
  change IsTestField _ W at hWt
  refine ⟨hWm.trans hDC, fun V hV => ?_⟩
  have k1 := e3 ρ A φ V (fun t y => ρ • W t y + N • mode v e κ g ρ σ q t y) r3 hA hφ hAφ hV
    ⟨hFt.1, hFt.2.1, subset_univ _⟩ (fun p hp => hFt.apply_eq_zero hp) hF
  have k2 := e5 ρ V hρ1 hV
  have hc0 := Real.sqrt_pos.2 (integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1)
    (.inl one_ne_zero))
  have i1 := (hWt.smul ρ).isCompactPath.integrable_inner he hV.isCompactPath
  have i2 := ((isTestField_mode (κ := κ) hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff
    hσ.imQ_mul hq).smul N).isCompactPath.integrable_inner he hV.isCompactPath
  simp only [inner_add_left] at k1
  rw [integral_add i1 i2] at k1
  simp only [real_inner_smul_left, integral_const_mul, unitMode] at k1 ⊢
  rw [mul_assoc N, mul_inv_cancel_left₀ hc0.ne']
  generalize ∫ p : ℝ × Y, ⟪W p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = I₁ at *
  generalize ∫ p : ℝ × Y, ⟪mode v e κ g ρ σ q p.1 p.2, V p.1 p.2⟫
    ∂(volume.prod (frameVolume e)) = I₂ at *
  generalize ∫ p : ℝ × Y, ⟪mode v e κ g ρ σ (normalField he u v σ d foot q) p.1 p.2, V p.1 p.2⟫
    ∂(volume.prod (frameVolume e)) = I₃ at *
  have hv0 := pathMean_nonneg (e := e) V
  have hl0 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)
  generalize pathMean e (pathHessian he u 1 A φ V) = l at *
  generalize pathMean e V = x at *
  have h4 (C : ℝ) {y : ℝ} (hy : 0 ≤ y) : C / ρ * y ≤ |C| * (y / ρ) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h5 : |N * (I₃ - I₂)| ≤ N * (|C₅| * (x / ρ)) := by
    rw [abs_mul, abs_of_nonneg hN0]
    exact mul_le_mul_of_nonneg_left (k2.trans (h4 C₅ hv0)) hN0
  have h6 : ρ * I₁ + N * I₃ = ρ * I₁ + N * I₂ + N * (I₃ - I₂) := by ring
  rw [h6, div_mul_eq_mul_div, mul_div_assoc]
  refine (abs_add_le _ _).trans
    ((add_le_add (k1.trans (h4 C₃ (add_nonneg hv0 hl0))) h5).trans ?_)
  have h7 : 0 ≤ D * ((x + l) / ρ) + N * |C₅| * (l / ρ) := by positivity
  have h8 : (x + l) / ρ = x / ρ + l / ρ := add_div _ _ _
  rw [h8] at h7 ⊢
  linarith

end SeibergWitten.VortexSurface
