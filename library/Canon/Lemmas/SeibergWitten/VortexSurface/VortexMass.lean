/-
The explicit vortex along a holomorphic curve is massive away from the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Mass
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowVortex

/-!
# The mass of the vortex along a curve

The spinor of the vortex of width `ρ⁻¹` along a holomorphic curve is of size `ρ` away from the
curve, and nearly parallel there. So functions are not concentrated where it is smaller.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_hasMass`: the vortex has mass.
* `SeibergWitten.VortexSurface.exists_isSlowAlong`: the vortex changes slowly along the curve, and
  is massive away from it.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
  {κ : ℝ} {g : ℂ → ℝ}

/-- The spinor of the vortex is at least as large as its part in the first line. -/
theorem mul_exp_le_norm_vortexSpinor {ρ t : ℝ} {y : Y}
    (hv1 : v t y ⬝ᵥ v t y = 1) (hσv : imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hBv : imQ (v t y) * B t y = -(B t y * imQ (direction he u y))) :
    √(2 * κ) * ρ * (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ≤
      ‖vortexSpinor κ g ρ σ B t y‖ := by
  obtain h0 | h0 := (norm_nonneg (σ t y)).eq_or_lt
  · simp [← h0]
  · refine le_of_mul_le_mul_right ?_ h0
    have h1 := real_inner_le_norm (vortexSpinor κ g ρ σ B t y) (σ t y)
    have h2 : ⟪B t y, σ t y⟫ = 0 := re_mul_star_eq_zero hv1 hσv hBv
    rw [vortexSpinor, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2, mul_zero,
      add_zero, real_inner_self_eq_norm_sq] at h1
    refine le_trans (le_of_eq ?_) h1
    ring

/-- Away from its zero a radial vortex is not small. -/
theorem HasRadialBounds.one_le_mul_radius_mul_exp {C δ r : ℝ} (hC : HasRadialBounds g C δ)
    (hr : 1 ≤ r) : 1 ≤ 2 * C * (r * Real.exp (g r)) := by
  have h1 := mul_le_mul_of_nonneg_right (hC.exp_neg_le r (by linarith)) (Real.exp_pos (g r)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_right hr (mul_nonneg hC.nonneg (Real.exp_pos (g r)).le)
  linarith

variable [CompactSpace Y] {Ω : Set (ℝ × Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g) (hκ : 0 < κ)

include hu hu0 hv hvl hv1 hσ hg hκ

/-- **Away from the curve the spinor of the vortex is large** and nearly parallel. -/
theorem IsNormalSection.exists_le_norm_vortexSpinor (M : ℝ) : ∃ K : ℝ, ∀ ρ, K ≤ ρ → ∀ t y,
    K ≤ ρ * ‖σ t y‖ → ρ ≤ K * ‖vortexSpinor κ g ρ σ B t y‖ ∧
      M * ∑ i, ‖spinorDeriv he u (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) t y
        (unit i)‖ ≤ ‖vortexSpinor κ g ρ σ B t y‖ ^ 2 := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  have hC1 : 0 < C := zero_lt_one.trans_le hC.one_le
  obtain ⟨S, hS⟩ : ∃ S, S = (√(2 * κ) + √(κ / 2)) * (20 * C ^ 3 * K ^ 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ |M| * S := by rw [hS]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = κ / (4 * C ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hδ := hC.pos
  obtain ⟨K', hK'⟩ : ∃ K', ∀ x ∈ ({1, 2 * C / √(2 * κ), 4 * (|M| * S) / (c * δ),
    4 * (|M| * S) / c} : Finset ℝ), x ≤ K' := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK'
  obtain ⟨a1, a2, a3, a4⟩ := hK'
  rw [div_le_iff₀ (by positivity)] at a2 a3 a4
  refine ⟨K', fun ρ hρ t y hr => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have h1 := mul_exp_le_norm_vortexSpinor (g := g) (ρ := ρ) (κ := κ) (hv1 t y) (hσ.imQ_mul t y)
    (hσ.imQ_mul_spinor t y)
  have h2 := hC.one_le_mul_radius_mul_exp (a1.trans hr)
  have h3 (i : Fin 4) := norm_spinorDeriv_vortexSpinor_le (κ := κ) hg hρ0 hn hn1 hv hv1
    hσ.contMDiff hσ.imQ_mul hσ.contMDiff_spinor hC hK (a1.trans hρ) t y (unit i)
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  have h5 : δ * (ρ * ‖σ t y‖) * Real.exp (-(δ * (ρ * ‖σ t y‖))) ≤ 1 := by
    have h6 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (δ * (ρ * ‖σ t y‖)))
      (Real.exp_pos (-(δ * (ρ * ‖σ t y‖)))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h6
    linarith [Real.exp_pos (-(δ * (ρ * ‖σ t y‖)))]
  simp only [← hS, norm_unit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h4
  set E := Real.exp (-(δ * (ρ * ‖σ t y‖)))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set x := ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))
  set N := ‖vortexSpinor κ g ρ σ B t y‖
  have hN0 : 0 ≤ N := norm_nonneg _
  have hk : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  have h6 : √(2 * κ) * ρ ≤ 2 * C * N := by
    have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C)
    have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ √(2 * κ) * ρ)
    linarith
  constructor
  · refine le_of_mul_le_mul_left (h6.trans ?_) hk
    linarith [mul_le_mul_of_nonneg_right a2 hN0]
  · have h7 : 2 * c * ρ ^ 2 ≤ N ^ 2 := by
      have h8 := pow_le_pow_left₀ (by positivity) h6 2
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow] at h8
      have h9 : κ = 4 * C ^ 2 * c := by rw [hc]; field_simp
      have h10 : 0 < 4 * C ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ h10
      nth_rw 1 [h9] at h8
      linarith
    have h8 : 4 * (|M| * S) * (ρ ^ 2 * E) ≤ c * ρ ^ 2 := by
      have h9 : 4 * (|M| * S) ≤ ρ * ‖σ t y‖ * (c * δ) :=
        a3.trans (mul_le_mul_of_nonneg_right hr (by positivity))
      have h10 := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ ρ ^ 2 * E)
      have h11 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ c * ρ ^ 2)
      linarith
    have h9 : 4 * (|M| * S) * ρ ≤ c * ρ ^ 2 := by
      have h10 := mul_le_mul_of_nonneg_right
        (a4.trans (mul_le_mul_of_nonneg_right hρ hc0.le)) hρ0.le
      linarith
    push_cast at h4
    refine (mul_le_mul (le_abs_self M) h4 (Finset.sum_nonneg fun i _ => norm_nonneg _)
      (abs_nonneg M)).trans ?_
    linarith

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The vortex has mass.** -/
theorem IsNormalSection.exists_hasMass : ∃ K ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
    HasMass Ω K ρ (vortexSpinor κ g ρ σ B) e := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨c, hc, hcσ⟩ := exists_hasBoundedDerivs_vacuumCurvature hn hn1 ⟨hv, hvl⟩ hv1
  obtain ⟨M, hM⟩ := hc.exists_norm_le []
  have hM' (t : ℝ) (y : Y) : ‖imQ (c t y)‖ ≤ ‖imQCLM‖ * |M| :=
    (imQCLM.le_opNorm (c t y)).trans
      (mul_le_mul_of_nonneg_left ((hM t y).trans (le_abs_self M)) (norm_nonneg _))
  obtain ⟨D, hD⟩ := hσ.exists_norm_pathCurvature_vortex_le hn hn1 hv hv1 hg hκ hC hK
    hc.contMDiff.continuous hM' (hcσ σ hσ.contMDiff hσ.imQ_mul)
  obtain ⟨E, hE, h1⟩ := VortexSurface.exists_hasMass (he := he) hu hu0 hv (fun k => hvl [k]) hv1
  obtain ⟨L, hL⟩ : ∃ L, ∀ x ∈ ({1, 13 * C * K, |D| + ‖imQCLM‖ * |M|} : Finset ℝ), x ≤ L :=
    Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨a1, a2, a3⟩ := hL
  refine ⟨κ⁻¹ + 8 * L ^ 2 / κ ^ 2, max 1 (E * L / κ), fun ρ hρ => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  rw [div_le_iff₀ hκ, mul_comm ρ] at hρ2
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  refine h1 L κ ρ Ω _ _ a1 hκ hρ1 hρ2 fun t y hp => ⟨hA _, hφ.continuous.continuousAt, ?_, ?_⟩
  · rw [← innerSL_apply_norm ℝ]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => (abs_inner_vortexForm_le
      hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hC hK hρ1 t y w).trans ?_
    gcongr
  · have h2 := norm_add_le_of_le ((hD ρ hρ0 t y hp).trans ((mul_le_mul_of_nonneg_right
      (le_abs_self D) (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg D)
        (hC.exp_neg_le_one (by positivity))))) (hM' t y)
    rw [sub_add_cancel] at h2
    exact h2.trans (a3.trans (le_mul_of_one_le_right (by linarith) hρ1))

variable {d : ℝ} {m : ℝ → Y → Fin 3 → ℝ}
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)

include hml hm1 hm2

/-- **The vortex changes slowly along the curve**, and is massive away from it. -/
theorem exists_isSlowAlong : ∃ K ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
    IsSlowAlong he u v m (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) K ρ (vortexForm he u v g ρ P σ)
        (vortexSpinor κ g ρ σ B) ∧
      HasMass Ω K ρ (vortexSpinor κ g ρ σ B) e ∧ ∀ t y, (t, y) ∈ Ω → K ≤ ρ * ‖σ t y‖ →
        ρ ≤ K * ‖vortexSpinor κ g ρ σ B t y‖ ∧
          2 * ∑ i, ‖spinorDeriv he u (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) t y
            (unit i)‖ ≤ ‖vortexSpinor κ g ρ σ B t y‖ ^ 2 := by
  obtain ⟨K₁, h1⟩ := hσ.exists_forall_isSlowAlong hg hκ (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) hv hvl hv1 hml hm1 hm2
  obtain ⟨K₂, ρ₂, h2⟩ := hσ.exists_hasMass hu hu0 hv hvl hv1 hg hκ
  obtain ⟨K₃, h3⟩ := hσ.exists_le_norm_vortexSpinor hu hu0 hv hvl hv1 hg hκ 2
  refine ⟨max K₁ (max K₂ K₃), max 1 (max ρ₂ K₃), fun ρ hρ => ?_⟩
  obtain ⟨hρ1, hρ2, hρ3⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).1 hρ
  refine ⟨h1 _ (le_max_left _ _) ρ hρ1, fun f hf => (h2 ρ hρ2 f hf).trans ?_, fun t y _ hr => ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · have h4 := (le_max_right K₂ K₃).trans (le_max_right K₁ _)
    exact (h3 ρ hρ3 t y (h4.trans hr)).imp_left fun h =>
      h.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))

end SeibergWitten.VortexSurface
