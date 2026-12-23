/-
Gauge fixing in the supremum norm on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.SolutionGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeStep
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules

/-!
# Gauge fixing in the supremum norm on the product

On the product of the line with a closed framed three-manifold let the spinor of a field have mass.
A solution of the Seiberg-Witten equations that is close to the field in the supremum norm has gauge
transforms whose difference from the field is almost orthogonal to the gauge orbit, and small. They
are the steps of Newton's method: the equation for a step is a scalar equation with mass. A small
error in the equations does no harm.

The mass may change slowly. Solutions for a perturbation with zeros change on greater lengths near
the zeros.

## Main results

* `SeibergWitten.VortexSurface.exists_gauge_of_scale`: the gauge transformations.
* `SeibergWitten.VortexSurface.exists_gauge_of_hasMass`: the same for a constant mass.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The sum of the errors after the first step. -/
private theorem first_sum_le {c k N ρ ε F X P T Z D G S g : ℝ} (hc : 0 ≤ c) (hk : 1 ≤ k)
    (hN : 0 < N) (hρ1 : 1 ≤ ρ) (hε : 0 ≤ ε) (hF0 : 0 ≤ F) (hF : F ≤ k * ρ) (hX : 0 ≤ X)
    (hX1 : X ≤ N * ε) (hP : P ≤ N * ε * ρ) (hT : T ≤ N * ε * ρ) (hg : g ≤ k * ε * ρ ^ 2)
    (hS : S ≤ F ^ 2 * X + g + T) (hZ : Z ≤ 2 * X * (k * ρ) + ε * ρ) (hD : D ≤ P + Z)
    (hG : G ≤ S + Z * F + c * D) :
    G ≤ (k ^ 2 * N + k + N + k * (2 * N * k + 1) + c * (N + 2 * N * k + 1)) * ε * ρ ^ 2 := by
  have h3 : Z ≤ (2 * N * k + 1) * (ε * ρ) := by
    have h4 := mul_le_mul_of_nonneg_left hX1 (by positivity : 0 ≤ 2 * (k * ρ))
    linarith
  have h5 : ρ ≤ ρ ^ 2 := by nlinarith
  have h6 : F ^ 2 * X ≤ (k * ρ) ^ 2 * (N * ε) :=
    mul_le_mul (pow_le_pow_left₀ hF0 hF 2) hX1 hX (by positivity)
  have h7 : Z * F ≤ (2 * N * k + 1) * (ε * ρ) * (k * ρ) := mul_le_mul h3 hF hF0 (by positivity)
  have h8 : c * D ≤ c * ((N + 2 * N * k + 1) * (ε * ρ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hc
    linarith
  have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ N * ε)
  have h10 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ c * (N + 2 * N * k + 1) * ε)
  linarith

/-- The sum of the errors after a step. -/
private theorem newton_sum_le {C c k ρ ε B X P T D Z G : ℝ} (hC : 0 < C) (hc : 0 ≤ c) (hk : 1 ≤ k)
    (hρ : 4 * (C * (1 + c * (1 + 2 * k))) ≤ ρ) (hρ1 : 1 ≤ ρ) (hε : 0 < ε)
    (hε1 : 4 * (C * k * (1 + 2 * k + 2 * k * C)) * ε ≤ 1) (hB : 0 ≤ B) (hBε : B ≤ ε)
    (hX : 0 ≤ X) (hX1 : X ≤ C * B) (hP : P ≤ C * B * ρ) (hT : T ≤ C * B * ρ)
    (hD : D ≤ P + 2 * X * (k * ρ))
    (hZ : Z ≤ X * (k * ρ) * (ε * ρ + 2 * ε * (k * ρ) + 2 * X * (k * ρ)))
    (hG : G ≤ T + Z + c * D) : G ≤ B / 2 * ρ ^ 2 := by
  have h1 : X ≤ C * ε := hX1.trans (mul_le_mul_of_nonneg_left hBε hC.le)
  have h2 : D ≤ C * B * ρ * (1 + 2 * k) := by
    have h3 := mul_le_mul_of_nonneg_right hX1 (by positivity : 0 ≤ 2 * (k * ρ))
    linarith
  have h3 : Z ≤ B * ρ ^ 2 / 4 := by
    have h4 : ε * ρ + 2 * ε * (k * ρ) + 2 * X * (k * ρ) ≤ ρ * (ε * (1 + 2 * k + 2 * k * C)) := by
      have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (k * ρ))
      linarith
    have h5 : X * (k * ρ) * (ε * ρ + 2 * ε * (k * ρ) + 2 * X * (k * ρ)) ≤
        C * B * (k * ρ) * (ρ * (ε * (1 + 2 * k + 2 * k * C))) := by gcongr
    have h8 := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ B * ρ ^ 2)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 hc
  have h6 := mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ B * ρ)
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The first component of the linearised equations, up to terms of order zero. -/
private theorem exists_norm_pathHessian_fst_sub_le [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ c, 0 ≤ c ∧ ∀ (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) → ∀ t y,
        ‖(pathHessian he u 1 A φ V t y).fst -
          ∑ k, unit k * pathDeriv e (fun t y => (V t y).fst) t y (unit k) -
            (V t y).snd * star (φ t y * imQ (direction he u y))‖ ≤ c * ‖V t y‖ := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (f := sliceTerm u 0 he)
    (contMDiff_sliceTerm_of_direction hn ⟨contMDiff_const, contMDiff_const⟩).continuous.continuousOn
  refine ⟨|c|, abs_nonneg c, fun A φ V hV t y => ?_⟩
  let P : SpinorPair →L[ℝ] ℍ[ℝ] := WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]
  have h1 (h : ℍ[ℝ]) : pathDeriv e (fun t y => (V t y).fst) t y h = P (pathDeriv e V t y h) := by
    rw [← P.fderiv (x := V t y)]
    exact pathDeriv_comp (hV.mdifferentiableAt (by simp)) P.differentiableAt h
  have h2 (k : Fin 4) : P (pathSymbol 1 (unit k) (pathDeriv e V t y (unit k))) =
      unit k * pathDeriv e (fun t y => (V t y).fst) t y (unit k) := by
    rw [h1]
    have h3 : (unit k).im + ((1 * (unit k).re : ℝ) : ℍ[ℝ]) = unit k := by
      rw [one_mul, add_comm, Quaternion.re_add_im]
    exact congrArg (· * P (pathDeriv e V t y (unit k))) h3
  have h3 : P (fieldTerm 1 (direction he u y) (A t y) (φ t y) (V t y)) =
      (V t y).snd * star (φ t y * imQ (direction he u y)) := add_zero _
  have h4 : (pathHessian he u 1 A φ V t y).fst -
      ∑ k, unit k * pathDeriv e (fun t y => (V t y).fst) t y (unit k) -
        (V t y).snd * star (φ t y * imQ (direction he u y)) = P (sliceTerm u 0 he y (V t y)) := by
    change P (pathHessian he u 1 A φ V t y) - _ - _ = _
    rw [pathHessian, map_add, map_add, map_sum, h3]
    simp only [h2]
    abel
  rw [h4]
  exact (WithLp.norm_fst_le _ _).trans (((sliceTerm u 0 he y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hc y trivial).trans (le_abs_self c)) (norm_nonneg _)))

/-- The difference of a gauge transform and a field, for the one-form `a`. -/
private def gaugeVariation (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (a φ φ' : ℝ → Y → ℍ[ℝ]) (θ : ℝ → Y → ℝ) (t : ℝ) (y : Y) :
    SpinorPair :=
  WithLp.toLp 2 (star (pathGradient e θ t y + a t y),
    spinorSMul (direction he u y) (exp (θ t y * I)) (φ' t y) - φ t y)

private theorem contMDiff_spinorSMul_exp
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {φ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2))
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y =>
      spinorSMul (direction he u p.2) (exp (θ p.1 p.2 * I)) (φ p.1 p.2)) := by
  have h1 (r : ℝ) (n : Fin 3 → ℝ) (q : ℍ[ℝ]) :
      spinorSMul n (exp (r * I)) q = Real.cos r • q + (-Real.sin r) • (q * imQ n) := by
    rw [spinorSMul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, mul_sub, Quaternion.mul_coe_eq_smul,
      mul_smul_comm, neg_smul, sub_eq_add_neg]
  have hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => imQ (direction he u p.2)) :=
    (imQCLM.contMDiff.comp hn).comp contMDiff_snd
  simp only [h1]
  exact ((Real.contDiff_cos.contMDiff.comp hθ).smul hφ).add
    ((Real.contDiff_sin.neg.contMDiff.comp hθ).smul
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hφ).clm_apply hN))

private theorem contMDiff_gaugeVariation
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {a φ φ' : ℝ → Y → ℍ[ℝ]}
    {θ : ℝ → Y → ℝ} (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => a p.1 p.2))
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2))
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2))
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      (fun p : ℝ × Y => gaugeVariation he u a φ φ' θ p.1 p.2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contMDiff.comp
    ((contMDiff_star_quaternion ((contMDiff_pathGradient he hθ).add ha)).prodMk_space
      ((contMDiff_spinorSMul_exp hn hφ' hθ).sub hφ))

/-- The size of the difference of a gauge transform and a field. -/
private theorem norm_gaugeVariation_le (hu0 : ∀ x, u x ≠ 0) {a φ φ' : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ}
    {K ρ ε t : ℝ} {y : Y} (hρ : 0 < ρ) (hε : ε ≤ 1) (h1 : ‖φ t y‖ ≤ K * ρ)
    (h2 : ‖φ' t y - φ t y‖ ≤ ε * ρ) :
    ‖(gaugeVariation he u a φ φ' θ t y).snd‖ ≤ 2 * |θ t y| * ((|K| + 1) * ρ) + ε * ρ ∧
      ‖gaugeVariation he u a φ φ' θ t y‖ ≤
        ‖pathGradient e θ t y + a t y‖ + ‖(gaugeVariation he u a φ φ' θ t y).snd‖ := by
  set W := gaugeVariation he u a φ φ' θ
  have h3 : ‖φ' t y‖ ≤ (|K| + 1) * ρ := by
    have h4 := norm_le_norm_add_norm_sub (φ t y) (φ' t y)
    have h5 : K * ρ ≤ |K| * ρ := by
      gcongr
      exact le_abs_self K
    have h6 : ε * ρ ≤ 1 * ρ := by gcongr
    rw [norm_sub_rev] at h4
    linarith
  constructor
  · have h4 := norm_spinorSMul_exp_sub_le (direction_sq_add_sq_add_sq he u (hu0 y)) (θ t y) (φ' t y)
    rw [mul_comm I] at h4
    have h5 : (W t y).snd = spinorSMul (direction he u y) (exp (θ t y * I)) (φ' t y) - φ' t y +
        (φ' t y - φ t y) := (sub_add_sub_cancel _ _ _).symm
    rw [h5]
    exact (norm_add_le _ _).trans (add_le_add (h4.trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))) h2)
  · have h4 := norm_add_le (WithLp.toLp 2 ((W t y).fst, 0) : SpinorPair)
      (WithLp.toLp 2 (0, (W t y).snd))
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
      zero_add] at h4
    exact h4.trans_eq (congrArg (· + _) (norm_star _))

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **A step of Newton's method.** -/
private theorem exists_newtonStep
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (K : ℝ) :
    ∃ C ε₁ Λ₀ : ℝ, 0 < C ∧ 0 < ε₁ ∧ ∀ (B : ℝ) (A φ φ' a : ℝ → Y → ℍ[ℝ]) (Λ θ : ℝ → Y → ℝ),
      IsSlowScale e K Λ₀ Λ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => a p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) →
      HasScaleMass K Λ φ e → B ≤ ε₁ →
      (∀ t y, ‖φ t y‖ ≤ K * Λ t y ∧ ‖φ' t y - φ t y‖ ≤ ε₁ * Λ t y ∧ |θ t y| ≤ ε₁ ∧
        |(pathHessian he u 1 A φ (gaugeVariation he u a φ φ' θ) t y).fst.re| ≤ B * Λ t y ^ 2) →
      ∃ x : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => x p.1 p.2) ∧
        ∀ t y, |x t y| ≤ C * B ∧ ‖pathGradient e x t y‖ ≤ C * B * Λ t y ∧
          |(pathHessian he u 1 A φ
            (gaugeVariation he u a φ φ' fun t y => θ t y + x t y) t y).fst.re| ≤
              B / 2 * Λ t y ^ 2 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨c, hc, h1⟩ := exists_norm_pathHessian_fst_sub_le (he := he) hn
  obtain ⟨C, Λ₀, hC, h2⟩ := exists_function_of_hasScaleMass he K
  set k := |K| + 1 with hk
  have hk1 : 1 ≤ k := le_add_of_nonneg_left (abs_nonneg K)
  set ε := 1 / (1 + C + 4 * (C * k * (1 + 2 * k + 2 * k * C))) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨C, ε, max Λ₀ (max 1 (4 * (C * (1 + c * (1 + 2 * k))))), hC, hε0,
    fun B A φ φ' a Λ θ hΛ hA hφ hφ' ha hθ hm hB h => ?_⟩
  have hΛ1 (t : ℝ) (y : Y) : 1 ≤ Λ t y ∧ 4 * (C * (1 + c * (1 + 2 * k))) ≤ Λ t y :=
    max_le_iff.1 ((le_max_right _ _).trans (hΛ.le t y))
  have hε1 : ε * (1 + C + 4 * (C * k * (1 + 2 * k + 2 * k * C))) = 1 := by
    rw [hε]
    field_simp
  have hε2 : 0 ≤ ε * C := by positivity
  have hε3 : 0 ≤ ε * (4 * (C * k * (1 + 2 * k + 2 * k * C))) := by positivity
  set W := gaugeVariation he u a φ φ'
  have hW {θ : ℝ → Y → ℝ}
      (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2)) :=
    contMDiff_gaugeVariation hn ha hφ hφ' hθ
  have hΛ0 (t : ℝ) (y : Y) : 0 < Λ t y := one_pos.trans_le (hΛ1 t y).1
  have hBn (t : ℝ) (y : Y) : 0 ≤ B :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h t y).2.2.2) (pow_pos (hΛ0 t y) 2)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => -(pathHessian he u 1 A φ (W θ) p.1 p.2).fst.re) := by
    have h3 := (innerSL ℝ (-1 : ℍ[ℝ])).contMDiff.comp ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp
      (contMDiff_pathHessian (he := he) hu hu0 hA hφ (hW hθ) 1))
    refine h3.congr fun p => ?_
    simp [Quaternion.inner_def]
    rfl
  obtain ⟨x, hx, hx1⟩ := h2 B φ (fun _ _ => 0) Λ
    (fun t y => -(pathHessian he u 1 A φ (W θ) t y).fst.re) (hΛ.mono (le_max_left _ _)) hφ
      contMDiff_const hG hm fun t y => ⟨(h t y).1, by
        simpa using mul_nonneg (hBn t y) (hΛ0 t y).le, by simpa using (h t y).2.2.2, by
          have h3 (h : ℍ[ℝ]) : pathDeriv e (fun _ _ => (0 : ℍ[ℝ])) t y h = 0 := by
            simp [pathDeriv, frameDeriv_fun_const]
          simpa [h3] using mul_nonneg (hBn t y) (sq_nonneg (Λ t y))⟩
  simp only [add_zero] at hx1
  refine ⟨x, hx, fun t y => ⟨(hx1 t y).1, (hx1 t y).2.1, ?_⟩⟩
  obtain ⟨c1, c2, c3⟩ := hx1 t y
  obtain ⟨d1, d2, d3, d4⟩ := h t y
  have hB0 := hBn t y
  have hρ0 := hΛ0 t y
  obtain ⟨hρ1, hρ2⟩ := hΛ1 t y
  generalize Λ t y = ρ at c1 c2 c3 d1 d2 d3 d4 hρ0 hρ1 hρ2 ⊢
  have hK : K * ρ ≤ k * ρ := by
    gcongr
    linarith [le_abs_self K]
  have e1 : ‖φ' t y‖ ≤ k * ρ := by
    have h3 := norm_le_norm_add_norm_sub (φ t y) (φ' t y)
    have h4 : K * ρ ≤ |K| * ρ := by
      gcongr
      exact le_abs_self K
    have h5 : ε * ρ ≤ 1 * ρ := by
      gcongr
      linarith
    rw [norm_sub_rev] at h3
    linarith
  -- the difference of the variations
  have hθx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => θ p.1 p.2 + x p.1 p.2) := hθ.add hx
  set D : ℝ → Y → SpinorPair := fun t y => W (fun t y => θ t y + x t y) t y - W θ t y
  have hD : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => D p.1 p.2 :=
    (hW (θ := fun t y => θ t y + x t y) hθx).sub (hW hθ)
  have hD1 (t : ℝ) (y : Y) : (D t y).fst = star (pathGradient e x t y) := by
    change star (pathGradient e (fun t y => θ t y + x t y) t y + a t y) -
      star (pathGradient e θ t y + a t y) = _
    rw [pathGradient_add (hθ.mdifferentiableAt (by simp)) (hx.mdifferentiableAt (by simp)),
      ← star_sub]
    congr 1
    abel
  have hD2 : (D t y).snd = spinorSMul (direction he u y) (exp ((θ t y + x t y : ℝ) * I)) (φ' t y) -
      spinorSMul (direction he u y) (exp (θ t y * I)) (φ' t y) :=
    sub_sub_sub_cancel_right _ _ _
  have h3 := pathHessian_sub (he := he) (u := u) (s := 1) (A := A) (φ := φ)
    ((hW (θ := fun t y => θ t y + x t y) hθx).mdifferentiableAt (x := (t, y)) (by simp))
      ((hW hθ).mdifferentiableAt (by simp))
  have h4 := h1 A φ D hD t y
  simp only [hD1] at h4
  set Z := (D t y).snd
  have hn1 := direction_sq_add_sq_add_sq he u (hu0 y)
  have hx2 : |x t y| ≤ C * ε := c1.trans (mul_le_mul_of_nonneg_left hB hC.le)
  -- the spinor
  have e2 : ‖Z‖ ≤ 2 * |x t y| * (k * ρ) := by
    have h5 := norm_spinorSMul_exp_sub_le hn1 (x t y)
      (spinorSMul (direction he u y) (exp (θ t y * I)) (φ' t y))
    rw [spinorSMul_spinorSMul hn1, ← Complex.exp_add, norm_spinorSMul hn1 (norm_exp_ofReal_mul_I _),
      show θ t y * I + I * x t y = ((θ t y + x t y : ℝ) : ℂ) * I by push_cast; ring, ← hD2] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left e1 (by positivity))
  have e3 := abs_newton_le hn1 (s := -x t y) (t := θ t y) (by rw [abs_neg]; linarith)
    (by linarith) (φ t y) (φ' t y)
  refine newton_sum_le (T := |(∑ k, unit k * pathDeriv e (fun t y => star (pathGradient e x t y)) t
    y (unit k)).re - ‖φ t y‖ ^ 2 * x t y - -(pathHessian he u 1 A φ (W θ) t y).fst.re|)
    (Z := |‖φ t y‖ ^ 2 * x t y + ⟪Z, φ t y * imQ (direction he u y)⟫|)
    (P := ‖pathGradient e x t y‖) (D := ‖D t y‖) (X := |x t y|)
    hC hc hk1 hρ2 hρ1 hε0 (by linarith) hB0 hB (abs_nonneg _) c1 c2 c3 ?_ ?_ ?_
  · have h5 := norm_add_le (WithLp.toLp 2 ((D t y).fst, 0) : SpinorPair)
      (WithLp.toLp 2 (0, (D t y).snd))
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
      zero_add, hD1, norm_star, ← hD1] at h5
    exact h5.trans (add_le_add_right e2 _)
  · have h5 : spinorSMul (direction he u y) I (φ t y) = -(φ t y * imQ (direction he u y)) := by
      simp [spinorSMul]
    have h6 : ((θ t y - -x t y : ℝ) : ℂ) = ((θ t y + x t y : ℝ) : ℂ) := by
      rw [sub_neg_eq_add]
    rw [h5, h6, ← hD2, inner_neg_left, mul_neg, ← neg_add, abs_neg, abs_neg, real_inner_comm] at e3
    refine e3.trans ?_
    have h7 : ‖φ t y‖ ≤ k * ρ := d1.trans hK
    gcongr
  · have h5 := (abs_real_inner_le_norm (1 : ℍ[ℝ]) _).trans
      ((mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans_eq (by rw [norm_one, one_mul]))
    rw [Quaternion.inner_def, one_mul, Quaternion.re_star, Quaternion.re_sub, Quaternion.re_sub,
      ← Quaternion.inner_def] at h5
    have h6 : (pathHessian he u 1 A φ (W fun t y => θ t y + x t y) t y).fst.re =
        (pathHessian he u 1 A φ (W θ) t y).fst.re + (pathHessian he u 1 A φ D t y).fst.re := by
      have h7 := congrArg (fun V : SpinorPair => V.fst.re) h3
      simp only [WithLp.sub_fst, Quaternion.re_sub] at h7
      linarith
    set S := (∑ k, unit k * pathDeriv e (fun t y => star (pathGradient e x t y)) t y (unit k)).re
    have h7 : (pathHessian he u 1 A φ (W fun t y => θ t y + x t y) t y).fst.re =
        S - ‖φ t y‖ ^ 2 * x t y - -(pathHessian he u 1 A φ (W θ) t y).fst.re +
          (‖φ t y‖ ^ 2 * x t y + ⟪Z, φ t y * imQ (direction he u y)⟫) +
            ((pathHessian he u 1 A φ D t y).fst.re - S -
              ⟪Z, φ t y * imQ (direction he u y)⟫) := by
      rw [h6]
      ring
    rw [h7]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h5)

/-- The one-form of the difference of two connections. -/
private def halfDifference (A A' : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  (-(1 / 2) : ℝ) • (A' t y - A t y)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem contMDiff_halfDifference {A A' : ℝ → Y → ℍ[ℝ]}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2))
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => halfDifference A A' p.1 p.2) :=
  ((-(1 / 2) : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hA'.sub hA)

/-- **The first step** removes the divergence of the difference of the connections. -/
private theorem exists_firstStep
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (K : ℝ) :
    ∃ C Λ₀ : ℝ, 0 < C ∧ ∀ (ε : ℝ) (w : ℝ → Y → Fin 3 → ℝ) (A φ A' φ' : ℝ → Y → ℍ[ℝ])
      (Λ : ℝ → Y → ℝ), IsSlowScale e K Λ₀ Λ → ε ≤ 1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      HasScaleMass K Λ φ e → (∀ t y, ‖φ t y‖ ≤ K * Λ t y ∧ ‖A' t y - A t y‖ ≤ ε * Λ t y ∧
        ‖φ' t y - φ t y‖ ≤ ε * Λ t y ∧ ‖pathError he u w A φ t y‖ ≤ ε * Λ t y ^ 2 ∧
        ‖pathError he u w A' φ' t y‖ ≤ ε * Λ t y ^ 2) →
      ∃ θ : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
        ∀ t y, |θ t y| ≤ C * ε ∧ ‖pathGradient e θ t y + halfDifference A A' t y‖ ≤ C * ε * Λ t y ∧
          |(pathHessian he u 1 A φ (gaugeVariation he u (halfDifference A A') φ φ' θ) t y).fst.re| ≤
            C * ε * Λ t y ^ 2 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨c, hc, h1⟩ := exists_norm_pathHessian_fst_sub_le (he := he) hn
  obtain ⟨C, Λ₀, hC, h2⟩ := exists_function_of_hasScaleMass he K
  set k := |K| + 1 with hk
  have hk1 : 1 ≤ k := le_add_of_nonneg_left (abs_nonneg K)
  set M := 6 + k + 2 * c with hM
  set N := C * M with hN
  have hM0 : 0 < M := by positivity
  have hN0 : 0 < N := by positivity
  refine ⟨N + (k ^ 2 * N + k + N + k * (2 * N * k + 1) + c * (N + 2 * N * k + 1)), max Λ₀ 1,
    by positivity, fun ε w A φ A' φ' Λ hΛ hε hA hφ hA' hφ' hm h => ?_⟩
  have hρ1 (t : ℝ) (y : Y) : 1 ≤ Λ t y := (le_max_right _ _).trans (hΛ.le t y)
  have hρ0 (t : ℝ) (y : Y) : 0 < Λ t y := one_pos.trans_le (hρ1 t y)
  set a := halfDifference A A' with ha0
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => a p.1 p.2) :=
    contMDiff_halfDifference hA hA'
  have ha1 (t : ℝ) (y : Y) : ‖a t y‖ ≤ ε * Λ t y := by
    have h3 := (h t y).2.1
    rw [ha0, halfDifference, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
    linarith [norm_nonneg (A' t y - A t y)]
  have hε0 (t : ℝ) (y : Y) : 0 ≤ ε :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h t y).2.1) (hρ0 t y)
  have hφk (t : ℝ) (y : Y) : ‖φ t y‖ ≤ k * Λ t y :=
    (h t y).1.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (hρ0 t y).le)
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three, ← sq] using
      direction_sq_add_sq_add_sq he u (hu0 y)
  -- the first variation
  let V (t : ℝ) (y : Y) : SpinorPair := WithLp.toLp 2 (star (a t y), φ' t y - φ t y)
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contMDiff.comp
      ((contMDiff_star_quaternion ha).prodMk_space (hφ'.sub hφ))
  have hVn (t : ℝ) (y : Y) : ‖V t y‖ ≤ 2 * (ε * Λ t y) := by
    have h3 := norm_add_le (WithLp.toLp 2 (star (a t y), 0) : SpinorPair)
      (WithLp.toLp 2 (0, φ' t y - φ t y))
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
      zero_add, norm_star] at h3
    linarith [ha1 t y, (h t y).2.2.1]
  have hE (t : ℝ) (y : Y) : ‖(pathHessian he u 1 A φ V t y).fst.im‖ ≤ 6 * (ε * Λ t y ^ 2) := by
    have h3 := pathError_add (he := he) hu hu0 hA hφ hV w t y rfl
    have h4 : (fun t y => A t y - 2 * star (V t y).fst) = A' := by
      funext t y
      simp only [V, WithLp.toLp_fst, star_star, ha0, halfDifference, two_mul]
      module
    have h5 : (fun t y => φ t y + (V t y).snd) = φ' := by
      funext t y
      exact add_sub_cancel _ _
    rw [h4, h5] at h3
    have h6 := congrArg (fun W : SpinorPair => W.fst) h3
    simp only [WithLp.toLp_fst, WithLp.add_fst, Quaternion.im_add] at h6
    have h7 : (pathHessian he u 1 A φ V t y).fst.im = (pathError he u w A' φ' t y).fst -
        ((pathError he u w A φ t y).fst.im +
          (pathQuadratic (direction he u y) (V t y) (V t y)).fst.im) := by
      rw [h6]
      abel
    have h8 := norm_pathQuadratic_le (hn1 y) (V t y)
    rw [h7]
    refine (norm_sub_le _ _).trans ((add_le_add (((WithLp.norm_fst_le _ _).trans (h t y).2.2.2.2))
      (norm_add_le _ _)).trans ?_)
    have h9 := (FurtherProofs.PropertyP.norm_im_le (pathError he u w A φ t y).fst).trans
      ((WithLp.norm_fst_le _ _).trans (h t y).2.2.2.1)
    have h10 := (FurtherProofs.PropertyP.norm_im_le
      (pathQuadratic (direction he u y) (V t y) (V t y)).fst).trans
        ((WithLp.norm_fst_le _ _).trans h8)
    have h11 : ‖(V t y).snd‖ * ‖V t y‖ ≤ ε * Λ t y * (2 * (ε * Λ t y)) :=
      mul_le_mul (h t y).2.2.1 (hVn t y) (norm_nonneg _)
        ((norm_nonneg _).trans (h t y).2.2.1)
    have h12 := mul_le_mul_of_nonneg_right hε (mul_nonneg (hε0 t y) (sq_nonneg (Λ t y)))
    linarith
  have hB (t : ℝ) (y : Y) :
      ‖(∑ k, unit k * pathDeriv e (fun t y => star (a t y)) t y (unit k)).im‖ ≤
        M * (ε * Λ t y ^ 2) := by
    have h3 := h1 A φ V hV t y
    set S := ∑ k, unit k * pathDeriv e (fun t y => star (a t y)) t y (unit k)
    set Z := (φ' t y - φ t y) * star (φ t y * imQ (direction he u y)) with hZ
    change ‖(pathHessian he u 1 A φ V t y).fst - S - Z‖ ≤ _ at h3
    have h4 : S.im = (pathHessian he u 1 A φ V t y).fst.im -
        ((pathHessian he u 1 A φ V t y).fst - S - Z).im - Z.im := by
      simp only [Quaternion.im_sub]
      abel
    have h5 : ‖Z‖ ≤ ε * Λ t y * (k * Λ t y) := by
      rw [hZ, norm_mul, norm_star, norm_mul, norm_imQ (hn1 y), mul_one]
      exact mul_le_mul (h t y).2.2.1 (hφk t y) (norm_nonneg _)
        ((norm_nonneg _).trans (h t y).2.2.1)
    have h6 : Λ t y ≤ Λ t y ^ 2 := le_self_pow₀ (hρ1 t y) two_ne_zero
    have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hc (hε0 t y))
    have h8 := mul_le_mul_of_nonneg_left (hVn t y) hc
    rw [h4]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    linarith [hE t y, (FurtherProofs.PropertyP.norm_im_le _).trans h3,
      (FurtherProofs.PropertyP.norm_im_le Z).trans h5]
  have hφN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => φ p.1 p.2 * imQ (direction he u p.2)) :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hφ).clm_apply
      ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => -⟪φ' p.1 p.2 - φ p.1 p.2, φ p.1 p.2 * imQ (direction he u p.2)⟫) :=
    (((innerSL ℝ).contMDiff.comp (hφ'.sub hφ)).clm_apply hφN).neg
  have hg1 (t : ℝ) (y : Y) : |-⟪φ' t y - φ t y, φ t y * imQ (direction he u y)⟫| ≤
      k * (ε * Λ t y ^ 2) := by
    rw [abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_imQ (hn1 y), mul_one]
    exact (mul_le_mul (h t y).2.2.1 (hφk t y) (norm_nonneg _)
      ((norm_nonneg _).trans (h t y).2.2.1)).trans_eq (by ring)
  obtain ⟨θ, hθ, hθ1⟩ := h2 (M * ε) φ a Λ
    (fun t y => -⟪φ' t y - φ t y, φ t y * imQ (direction he u y)⟫) (hΛ.mono (le_max_left _ _)) hφ
      ha hg hm fun t y => by
        have h3 := mul_nonneg (hε0 t y) (hρ0 t y).le
        have h4 := mul_nonneg (hε0 t y) (sq_nonneg (Λ t y))
        have h5 : 0 ≤ 4 + k + 2 * c := by positivity
        have h6 : 0 ≤ 5 + 2 * c := by positivity
        refine ⟨(h t y).1, (ha1 t y).trans ?_, (hg1 t y).trans ?_, (hB t y).trans_eq (by ring)⟩
        · linarith [mul_nonneg h5 h3]
        · linarith [mul_nonneg h6 h4]
  simp only [← mul_assoc C M ε] at hθ1
  refine ⟨θ, hθ, fun t y => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hθ1 t y
  have hW := contMDiff_gaugeVariation hn ha hφ hφ' hθ
  set W := gaugeVariation he u a φ φ' θ
  have h3 := h1 A φ W hW t y
  change ‖(pathHessian he u 1 A φ W t y).fst - ∑ k, unit k * pathDeriv e
    (fun t y => star (pathGradient e θ t y + a t y)) t y (unit k) -
      (W t y).snd * star (φ t y * imQ (direction he u y))‖ ≤ c * ‖W t y‖ at h3
  set S := ∑ k, unit k * pathDeriv e (fun t y => star (pathGradient e θ t y + a t y)) t y (unit k)
  obtain ⟨e2, e4⟩ := norm_gaugeVariation_le (a := a) (θ := θ) hu0 (hρ0 t y) hε (h t y).1
    (h t y).2.2.1
  have e3 := first_sum_le (T := |S.re - ‖φ t y‖ ^ 2 * θ t y -
      -⟪φ' t y - φ t y, φ t y * imQ (direction he u y)⟫|) (S := |S.re|) (D := ‖W t y‖)
      (G := |(pathHessian he u 1 A φ W t y).fst.re|) hc hk1 hN0 (hρ1 t y) (hε0 t y)
      (norm_nonneg _) (hφk t y) (abs_nonneg _) c1 c2 c3 ((hg1 t y).trans_eq (by ring)) ?_ e2 e4 ?_
  · have h4 : 0 ≤ (k ^ 2 * N + k + N + k * (2 * N * k + 1) + c * (N + 2 * N * k + 1)) * ε :=
      mul_nonneg (by positivity) (hε0 t y)
    have h5 : 0 ≤ N * ε := mul_nonneg (by positivity) (hε0 t y)
    refine ⟨by linarith, ?_, ?_⟩
    · linarith [mul_nonneg h4 (hρ0 t y).le]
    · linarith [mul_nonneg h5 (sq_nonneg (Λ t y))]
  · set g := -⟪φ' t y - φ t y, φ t y * imQ (direction he u y)⟫
    have h4 := abs_add_three (‖φ t y‖ ^ 2 * θ t y) g (S.re - ‖φ t y‖ ^ 2 * θ t y - g)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖φ t y‖)] at h4
    refine le_trans (le_of_eq (congrArg _ ?_)) h4
    ring
  · have h5 (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ := by
      simpa [Quaternion.inner_def] using abs_real_inner_le_norm (1 : ℍ[ℝ]) q
    have h6 := (h5 _).trans h3
    have h7 := h5 ((W t y).snd * star (φ t y * imQ (direction he u y)))
    rw [norm_mul, norm_star, norm_mul, norm_imQ (hn1 y), mul_one] at h7
    set Z := (W t y).snd * star (φ t y * imQ (direction he u y))
    rw [Quaternion.re_sub, Quaternion.re_sub] at h6
    have h8 := abs_add_three S.re Z.re ((pathHessian he u 1 A φ W t y).fst.re - S.re - Z.re)
    refine (le_of_eq (congrArg _ ?_)).trans (h8.trans (add_le_add (add_le_add_right h7 _) h6))
    ring

/-- **Gauge fixing in the supremum norm, with a scale that changes slowly.** Let a field be close to
a field with mass and solve the equations up to a small error. Then it has gauge transforms whose
difference from the field with mass is small and almost orthogonal to the gauge orbit. -/
theorem exists_gauge_of_scale
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (K : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε Λ₀ : ℝ, 0 < ε ∧
    ∀ (w : ℝ → Y → Fin 3 → ℝ) (Λ : ℝ → Y → ℝ) (A φ A' φ' : ℝ → Y → ℍ[ℝ]),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => Λ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      (∀ t y, Λ₀ ≤ Λ t y) →
      (∃ r, ∀ t y, r ≤ Λ t y ^ 3 ∧ ∀ i, Λ t y * |pathDeriv e Λ t y (unit i)| ≤ K * r) →
      (∃ B, ∀ t y, Λ t y ≤ B) →
      (∀ f : ℝ → Y → ℝ, IsTestField Set.univ f → pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
        K * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
          pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2)) →
      (∀ t y, ‖φ t y‖ ≤ K * Λ t y ∧ ‖A' t y - A t y‖ ≤ ε * Λ t y ∧
        ‖φ' t y - φ t y‖ ≤ ε * Λ t y ∧ ‖pathError he u w A φ t y‖ ≤ ε * Λ t y ^ 2 ∧
        ‖pathError he u w A' φ' t y‖ ≤ ε * Λ t y ^ 2) →
      ∀ η : ℝ, 0 < η → ∃ (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
        ∀ t y, A' t y - 2 * pathGradient e θ t y = A t y - 2 * star (V t y).fst ∧
          spinorSMul (direction he u y) (exp (θ t y * I)) (φ' t y) = φ t y + (V t y).snd ∧
          ‖V t y‖ ≤ δ * Λ t y ∧ |(pathHessian he u 1 A φ V t y).fst.re| ≤ η := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C₁, Λ₁, hC₁, h1⟩ := exists_firstStep (he := he) hu hu0 K
  obtain ⟨C₂, ε₂, Λ₂, hC₂, hε₂, h2⟩ := exists_newtonStep (he := he) hu hu0 K
  set k := |K| + 1 with hk
  have hk1 : 1 ≤ k := le_add_of_nonneg_left (abs_nonneg K)
  set S := C₁ + 2 * (C₂ * C₁) with hS
  set L := S + 2 * S * k + 1 with hL
  have hS0 : 0 < S := by positivity
  have hL0 : 0 < L := by positivity
  set ε := min 1 (min ε₂ δ) / L with hε
  have hε0 : 0 < ε := by positivity
  have hεL : L * ε = min 1 (min ε₂ δ) := by
    rw [hε]
    field_simp
  have hε1 : L * ε ≤ 1 := hεL.trans_le (min_le_left _ _)
  have hε2 : L * ε ≤ ε₂ := hεL.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : L * ε ≤ δ := hεL.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hSk : 0 ≤ 2 * S * k * ε := by positivity
  have hSε : 0 ≤ S * ε := by positivity
  have hCε : 0 ≤ C₂ * C₁ * ε := by positivity
  have hC₁ε : 0 ≤ C₁ * ε := by positivity
  refine ⟨ε, max (max Λ₁ Λ₂) 1, hε0,
    fun w Λ A φ A' φ' hΛs hA hφ hA' hφ' hΛ₀ hΛr ⟨D, hD⟩ hm h η hη => ?_⟩
  have hΛ : IsSlowScale e K (max (max Λ₁ Λ₂) 1) Λ := ⟨hΛs, hΛ₀, ⟨D, hD⟩, hΛr⟩
  have hρ1 (t : ℝ) (y : Y) : 1 ≤ Λ t y := (le_max_right _ _).trans (hΛ₀ t y)
  have hρ0 (t : ℝ) (y : Y) : 0 < Λ t y := one_pos.trans_le (hρ1 t y)
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => halfDifference A A' p.1 p.2) :=
    contMDiff_halfDifference hA hA'
  set a := halfDifference A A' with ha0
  set W := gaugeVariation he u a φ φ'
  have key (n : ℕ) : ∃ θ : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧ ∀ t y,
        |θ t y| ≤ (C₁ + C₂ * C₁ * (2 - 2 * (1 / 2) ^ n)) * ε ∧
        ‖pathGradient e θ t y + a t y‖ ≤ (C₁ + C₂ * C₁ * (2 - 2 * (1 / 2) ^ n)) * ε * Λ t y ∧
        |(pathHessian he u 1 A φ (W θ) t y).fst.re| ≤ C₁ * ε * (1 / 2) ^ n * Λ t y ^ 2 := by
    induction n with
    | zero =>
      obtain ⟨θ, hθ, h3⟩ := h1 ε w A φ A' φ' Λ (hΛ.mono ((le_max_left _ _).trans (le_max_left _ _)))
        (by linarith) hA hφ hA' hφ' hm h
      exact ⟨θ, hθ, fun t y => by simpa using h3 t y⟩
    | succ n ih =>
      obtain ⟨θ, hθ, h3⟩ := ih
      have hq0 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      have hq1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [pow_succ]
      generalize ((1 : ℝ) / 2) ^ n = q at h3 hq0 hq1 ⊢
      have h4 : C₂ * C₁ * ε * q ≤ C₂ * C₁ * ε := mul_le_of_le_one_right hCε hq1
      have h5 : C₁ * ε * q ≤ C₁ * ε := mul_le_of_le_one_right hC₁ε hq1
      obtain ⟨x, hx, h6⟩ := h2 (C₁ * ε * q) A φ φ' a Λ θ
        (hΛ.mono ((le_max_right _ _).trans (le_max_left _ _))) hA hφ hφ' ha hθ hm
          (h5.trans (by linarith)) fun t y => ⟨(h t y).1, (h t y).2.2.1.trans
            (mul_le_mul_of_nonneg_right (by linarith) (hρ0 t y).le),
              (h3 t y).1.trans (by linarith [mul_nonneg hCε hq0]), (h3 t y).2.2⟩
      refine ⟨fun t y => θ t y + x t y, hθ.add hx, fun t y => ?_⟩
      obtain ⟨c1, c2, c3⟩ := h6 t y
      obtain ⟨d1, d2, d3⟩ := h3 t y
      refine ⟨(abs_add_le _ _).trans ?_, ?_, c3.trans_eq (by ring)⟩
      · linarith
      · rw [pathGradient_add (hθ.mdifferentiableAt (by simp)) (hx.mdifferentiableAt (by simp)),
          add_right_comm]
        refine (norm_add_le _ _).trans ?_
        linarith
  obtain ⟨n, hnη⟩ := exists_pow_lt_of_lt_one
    (show 0 < η / (C₁ * ε * D ^ 2 + 1) by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨θ, hθ, h3⟩ := key n
  have hq0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  generalize ((1 : ℝ) / 2) ^ n = q at h3 hq0 hnη
  rw [lt_div_iff₀ (by positivity)] at hnη
  refine ⟨θ, W θ, hθ, contMDiff_gaugeVariation hn ha hφ hφ' hθ, fun t y => ⟨?_, ?_, ?_, ?_⟩⟩
  · change A' t y - 2 * pathGradient e θ t y =
      A t y - 2 * star (star (pathGradient e θ t y + a t y))
    simp only [star_star, ha0, halfDifference, two_mul]
    module
  · exact (add_sub_cancel _ _).symm
  · obtain ⟨e1, e2⟩ := norm_gaugeVariation_le (he := he) (a := a) (θ := θ) hu0 (hρ0 t y)
      (by linarith : ε ≤ 1) (h t y).1 (h t y).2.2.1
    obtain ⟨c1, c2, -⟩ := h3 t y
    have hρ := hρ0 t y
    generalize Λ t y = ρ at e1 e2 c1 c2 hρ ⊢
    have h5 : (C₁ + C₂ * C₁ * (2 - 2 * q)) * ε ≤ S * ε := by
      linarith [mul_nonneg hCε hq0.le]
    have h6 := mul_le_mul_of_nonneg_right (c1.trans h5) (by positivity : 0 ≤ 2 * (k * ρ))
    have h7 := mul_le_mul_of_nonneg_right h5 hρ.le
    have h8 := mul_le_mul_of_nonneg_right hε3 hρ.le
    linarith
  · have h4 : Λ t y ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (hρ0 t y).le (hD t y) 2
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C₁ * ε * q)
    linarith [(h3 t y).2.2]

/-- **Gauge fixing in the supremum norm.** A solution close to a field with mass has gauge
transforms whose difference from the field is small and almost orthogonal to the gauge orbit. -/
theorem exists_gauge_of_hasMass {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (K : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε ρ₀ : ℝ, 0 < ε ∧ ∀ (ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ)
      (A φ A' φ' : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      HasMass Set.univ K ρ φ e → (∀ t y, ‖φ t y‖ ≤ K * ρ ∧ ‖A' t y - A t y‖ ≤ ε * ρ ∧
        ‖φ' t y - φ t y‖ ≤ ε * ρ ∧ ‖pathError he u w A φ t y‖ ≤ ε * ρ ^ 2 ∧
        pathError he u w A' φ' t y = 0) →
      ∀ η R : ℝ, 0 < η → ∃ (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
        ∀ t y, A' t y - 2 * pathGradient e θ t y = A t y - 2 * star (V t y).fst ∧
          spinorSMul (direction he u y) (exp (θ t y * I)) (φ' t y) = φ t y + (V t y).snd ∧
          ‖V t y‖ ≤ δ * ρ ∧ |(pathHessian he u 1 A φ V t y).fst.re| ≤ ρ ^ 2 ∧
          (|t| ≤ R → |(pathHessian he u 1 A φ V t y).fst.re| ≤ η) := by
  obtain ⟨ε, ρ₀, hε, H⟩ := exists_gauge_of_scale (he := he) hu hu0 K hδ
  refine ⟨ε, max ρ₀ 1, hε, fun ρ w A φ A' φ' hρ hA hφ hA' hφ' hm h η R hη => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_right _ _).trans hρ)
  obtain ⟨θ, V, hθ, hV, h1⟩ := H w (fun _ _ => ρ) A φ A' φ' contMDiff_const hA hφ hA' hφ'
    (fun _ _ => (le_max_left _ _).trans hρ) ⟨0, fun t y => ⟨by positivity, fun i => by
      simp [pathDeriv, frameDeriv_fun_const]⟩⟩ ⟨ρ, fun _ _ => le_rfl⟩ (fun f hf => by
        refine le_of_eq_of_le ?_ (hm f hf)
        rw [pathMean_sq, pathMean_sq, ← integral_const_mul]
        simp only [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs])
      (fun t y => ⟨(h t y).1, (h t y).2.1, (h t y).2.2.1, (h t y).2.2.2.1, by
        rw [(h t y).2.2.2.2, norm_zero]
        positivity⟩) (min η (ρ ^ 2)) (lt_min hη (by positivity))
  exact ⟨θ, V, hθ, hV, fun t y => ⟨(h1 t y).1, (h1 t y).2.1, (h1 t y).2.2.1,
    (h1 t y).2.2.2.trans (min_le_right _ _), fun _ => (h1 t y).2.2.2.trans (min_le_left _ _)⟩⟩

end SeibergWitten.VortexSurface
