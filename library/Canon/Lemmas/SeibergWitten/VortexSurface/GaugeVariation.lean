/-
Variations of a pair on the product that lead to gauge transforms of another pair.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.SeibergWitten.VortexLine.ClosedOrbit
import Canon.Lemmas.SeibergWitten.VortexLine.SolutionGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.Gauge
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowNorms

/-!
# Variations that lead to another pair

On the product of the line with a closed framed three-manifold we consider variations of a
connection and a spinor that lead to gauge transforms of another such pair. If the other pair solves
the Seiberg-Witten equations, then the variation solves an equation of degree two. If two pairs have
such variations that are close to each other, then they are gauge equivalent.

## Main definition

* `SeibergWitten.VortexSurface.IsGaugeVariation`: such variations.

## Main results

* `SeibergWitten.VortexSurface.pathError_eq_zero_of_flow`: solutions of the evolution equation solve
  the equations on the product.
* `SeibergWitten.VortexSurface.pathError_gauge`: the equations in another gauge.
* `SeibergWitten.VortexSurface.IsGaugeVariation.pathHessian_add_pathQuadratic`: the equation for the
  variation.
* `SeibergWitten.VortexSurface.exists_gaugeField_eq_of_isGaugeVariation`: gauge equivalent pairs.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open FarTopology.InstantonClosed (meanNorm meanNorm_sq meanNorm_le_mul)
open scoped ContDiff ENNReal Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The quadratic term is invariant under changes of gauge. -/
private theorem spinorSMul_mul_imQ_mul_star {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (θ : ℝ) (φ : ℍ[ℝ]) :
    spinorSMul n (exp (θ * I)) φ * imQ n * star (spinorSMul n (exp (θ * I)) φ) =
      φ * imQ n * star φ := by
  have h1 : (exp (θ * I)).re ^ 2 + (exp (θ * I)).im ^ 2 = 1 := by
    rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
  set z := exp (θ * I)
  set q : ℍ[ℝ] := (z.re : ℍ[ℝ]) - z.im • imQ n with hq
  have h2 : q * star q = 1 := by
    rw [Quaternion.self_mul_star, hq, normSq_scalar_of_unit hn h1, Quaternion.coe_one]
  have h3 : q * imQ n = imQ n * q := by
    rw [hq, sub_mul, mul_sub, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
      smul_mul_assoc, mul_smul_comm]
  change φ * q * imQ n * star (φ * q) = _
  rw [star_mul, mul_assoc φ, h3, ← mul_assoc φ, mul_assoc, ← mul_assoc q, h2, one_mul]

/-- The quadratic term is imaginary. -/
private theorem re_mul_imQ_mul_star (n : Fin 3 → ℝ) (φ : ℍ[ℝ]) : (φ * imQ n * star φ).re = 0 := by
  rw [← VortexLine.imQ_spinorVector, imQ_re]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The transform of the pair `(A', φ')` under `exp (i θ)` is the pair `(A, φ)` after the variation
`V`. -/
structure IsGaugeVariation (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (A φ A' φ' : ℝ → Y → ℍ[ℝ]) (θ : ℝ → Y → ℝ)
    (V : ℝ → Y → SpinorPair) : Prop where
  contMDiff_phase : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2
  contMDiff_variation :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2
  form_eq (t : ℝ) (y : Y) : A' t y - 2 * pathGradient e θ t y = A t y - 2 * star (V t y).fst
  spinor_eq (t : ℝ) (y : Y) :
    spinorSMul (direction he u y) (exp (θ t y * I)) (φ' t y) = φ t y + (V t y).snd

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ A₁ φ₁ A₂ φ₂ : ℝ → Y → ℍ[ℝ]} {θ₁ θ₂ : ℝ → Y → ℝ}
  {V₁ V₂ : ℝ → Y → SpinorPair}

/-- The one-form of a gauge transform. -/
theorem IsGaugeVariation.imPart_sub (h₁ : IsGaugeVariation he u A φ A₁ φ₁ θ₁ V₁) (t : ℝ) (y : Y)
    (k : Fin 3) : imPart (A₁ t y) k - 2 * frameDeriv e k (θ₁ t) y =
      imPart (A t y) k + 2 * imPart (V₁ t y).fst k := by
  have h := congrArg (imPart · k) (h₁.form_eq t y)
  simp only [pathGradient_eq, two_mul] at h ⊢
  fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK] at h ⊢ <;> linarith

/-- The difference of two variations bounds the distance of the gauge orbits. -/
theorem IsGaugeVariation.norm_gaugeField_sub_le (hu0 : ∀ y, u y ≠ 0)
    (h₁ : IsGaugeVariation he u A φ A₁ φ₁ θ₁ V₁) (h₂ : IsGaugeVariation he u A φ A₂ φ₂ θ₂ V₂)
    (t : ℝ) (y : Y) :
    ‖extendedSection (0, gaugeField he u (fun y => exp (I * (θ₁ t y - θ₂ t y : ℝ)))
      (fun y => imPart (A₁ t y), φ₁ t) - (fun y => imPart (A₂ t y), φ₂ t)) y‖ ≤
        ‖V₁ t y - V₂ t y‖ := by
  set x : MonopoleFloer.Field Y := gaugeField he u (fun y => exp (I * (θ₁ t y - θ₂ t y : ℝ)))
      (fun y => imPart (A₁ t y), φ₁ t) - (fun y => imPart (A₂ t y), φ₂ t) with hx
  have h0 {θ : ℝ → Y → ℝ}
      (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) := hθ.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 (k : Fin 3) : x.1 y k = 2 * imPart (V₁ t y - V₂ t y).fst k := by
    have h2 : frameDeriv e k (fun y => θ₁ t y - θ₂ t y) y =
        frameDeriv e k (θ₁ t) y - frameDeriv e k (θ₂ t) y := by
      have h3 := h0 h₂.contMDiff_phase
      have h4 := frameDeriv_fun_add (e := e) k
        (((h0 h₁.contMDiff_phase).sub h3).mdifferentiableAt (by simp) (x := y))
        (h3.mdifferentiableAt (by simp))
      simp only [sub_add_cancel] at h4
      exact eq_sub_of_add_eq h4.symm
    have h3 := h₁.imPart_sub t y k
    have h4 := h₂.imPart_sub t y k
    have h5 (a b : ℍ[ℝ]) : imPart (a - b) k = imPart a k - imPart b k := by
      fin_cases k <;> simp [imPart]
    rw [hx, gaugeField_exp_fst_sub ((h0 h₁.contMDiff_phase).sub (h0 h₂.contMDiff_phase)),
      WithLp.sub_fst, h5]
    change _ - _ - 2 * frameDeriv e k (fun y => θ₁ t y - θ₂ t y) y = _
    rw [h2]
    linarith
  have h2 : ‖x.2 y‖ = ‖(V₁ t y - V₂ t y).snd‖ := by
    have h3 := direction_sq_add_sq_add_sq he u (hu0 y)
    have h4 (z : ℂ) (a b : ℍ[ℝ]) : spinorSMul (direction he u y) z (a - b) =
        spinorSMul (direction he u y) z a - spinorSMul (direction he u y) z b := sub_mul _ _ _
    have h5 : exp (I * (θ₁ t y - θ₂ t y : ℝ)) * exp (θ₂ t y * I) = exp (θ₁ t y * I) := by
      rw [← exp_add]
      push_cast
      ring_nf
    rw [← norm_spinorSMul h3 (norm_exp_ofReal_mul_I (θ₂ t y))]
    change ‖spinorSMul _ _ (spinorSMul _ (exp (I * (θ₁ t y - θ₂ t y : ℝ))) (φ₁ t y) - φ₂ t y)‖ = _
    rw [h4, spinorSMul_spinorSMul h3, h5, h₁.spinor_eq, h₂.spinor_eq, add_sub_add_left_eq_sub,
      WithLp.sub_snd]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, inner_extendedSection, WithLp.prod_norm_sq_eq_of_L2]
  simp only [h1, real_inner_self_eq_norm_sq, h2, ← Quaternion.normSq_eq_norm_mul_self, sq,
    Quaternion.normSq_def', Fin.sum_univ_three, imPart]
  set a := (V₁ t y - V₂ t y).fst
  simp
  nlinarith [sq_nonneg a.re]

/-- **Solutions of the evolution equation** solve the equations on the product. -/
theorem pathError_eq_zero_of_flow {w : ℝ → Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) {t : ℝ}
    (h : timeDeriv 1 z t = -gradient he u (fun _ => (w t, 0)) (z t)) (y : Y) :
    pathError he u w (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) t y = 0 := by
  have h1 := timeDeriv_add_gradient_add_orbitDirection (he := he) (u := u) (v := w t) (b := 0)
    (r := 1) (P := fun t y => imQ ((z t).1 y)) (φ := fun t => (z t).2)
    (imQCLM.contMDiff.comp hz.1) t
  have h2 (a : Fin 3 → ℝ) : imPart (imQ a) = a := funext fun k => by fin_cases k <;> rfl
  have h3 : perturbation (w t) 0 1 = fun _ => (w t, 0) := funext fun x => by simp [perturbation]
  have h4 : (fun y => (imQ ((z t).1 y)).re / 2) = 0 := funext fun y => zero_div 2
  have h5 (q : ℍ[ℝ]) (hq : q.re = 0) (h : imPart q = 0) : q = 0 := by
    have h6 (k : Fin 3) : imPart q k = 0 := congrFun h k
    exact Quaternion.ext_iff.2 ⟨hq, h6 0, h6 1, h6 2⟩
  have h6 (q : ℍ[ℝ]) (n : Fin 3 → ℝ) : (q * imQ n * star q).re = 0 := by
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  simp only [h2, h3, h4] at h1
  rw [orbitDirection_zero, add_zero] at h1
  have h7 := h1.symm.trans (eq_neg_iff_add_eq_zero.1 h)
  have h8 := congrFun (congrArg Prod.fst h7) y
  have h9 : pathDirac he u (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) t y = 0 :=
    congrFun (congrArg Prod.snd h7) y
  simp only [one_smul, Pi.zero_apply, show imQ 0 = 0 from imQCLM.map_zero, sub_zero] at h8
  rw [pathError, h9, h5 _ ?_ h8, smul_zero]
  · rfl
  · rw [Quaternion.re_add, Quaternion.re_sub, h6, pathCurvature, imQ_re, imQ_re]
    simp

section Equation

variable {A' φ' : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **The error in another gauge.** -/
theorem pathError_gauge {A φ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ} (w : ℝ → Y → Fin 3 → ℝ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) (t : ℝ) (y : Y) :
    pathError he u w (fun t y => A t y - 2 * pathGradient e θ t y)
        (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y)) t y =
      WithLp.toLp 2 ((pathError he u w A φ t y).fst, spinorSMul (direction he u y)
        (exp (θ t y * I)) (pathError he u w A φ t y).snd) := by
  have key {A φ : ℝ → Y → ℍ[ℝ]}
      (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) :
      pathDirac he u A φ t y =
        (pathHessian he u 1 A 0 (fun t y => WithLp.toLp 2 (0, φ t y)) t y).snd := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
        fun p : ℝ × Y => WithLp.toLp 2 ((0 : ℍ[ℝ]), φ p.1 p.2) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contMDiff.comp
        (contMDiff_const.prodMk_space hφ)
    rw [pathHessian_snd (h1.mdifferentiableAt (by simp)), pathDirac]
    simp only [pathDeriv_unit_zero, pathDeriv_unit_succ, WithLp.toLp_snd, WithLp.toLp_fst]
    have h2 : (A t y).im - ((1 * (A t y).re : ℝ) : ℍ[ℝ]) = -star (A t y) := by
      ext <;> simp
    rw [h2]
    simp [sub_eq_add_neg]
  have h1 : pathCurvature he u (fun t y => A t y - 2 * pathGradient e θ t y) t y =
      pathCurvature he u A t y := by
    have h2 := contMDiff_pathGradient he hθ
    have h3 := pathCurvature_add_pathGradient (he := he) (u := u)
      (P := fun t y => A t y - (pathGradient e θ t y + pathGradient e θ t y))
      (c := fun t y => θ t y + θ t y)
      ((hA.sub (h2.add h2)).mdifferentiableAt (by simp) (x := (t, y))) (hθ.add hθ)
    simp only [two_mul]
    rw [← h3]
    congr 1
    funext t y
    rw [pathGradient_add (hθ.mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp)),
      sub_add_cancel]
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => WithLp.toLp 2 ((0 : ℍ[ℝ]), φ p.1 p.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.contMDiff.comp
      (contMDiff_const.prodMk_space hφ)
  have h3 := pathHessian_gauge (he := he) (A := A) (φ := 0) (s := 1) (V := fun t y =>
    WithLp.toLp 2 (0, φ t y)) hu hu0 (hθ.mdifferentiableAt (by simp) (x := (t, y)))
      (h2.mdifferentiableAt (by simp))
  have h4 : (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) ((0 : ℝ → Y → ℍ[ℝ]) t y)) =
      0 := by
    funext t y
    simp [spinorSMul]
  have h5 := isSmoothFamily_gaugeField he hu hu0 (z := fun t => ((0, φ t) : MonopoleFloer.Field Y))
    ⟨contMDiff_const, hφ⟩ (G := fun t y => exp (θ t y * I))
    ((ofRealCLM.contDiff.mul contDiff_const).cexp.comp_contMDiff hθ) fun t y =>
      norm_exp_ofReal_mul_I _
  rw [h4] at h3
  rw [pathError, pathError, h1,
    spinorSMul_mul_imQ_mul_star (direction_sq_add_sq_add_sq he u (hu0 y)), key h5.2, key hφ]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h3 ⊢
  rw [h3]
  rfl

/-- **The equation for a variation** that leads to a solution, up to gauge. -/
theorem IsGaugeVariation.pathHessian_add_pathQuadratic (h : IsGaugeVariation he u A φ A' φ' θ V)
    {w : ℝ → Y → Fin 3 → ℝ}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2) {t : ℝ} {y : Y}
    (h0 : pathError he u w A' φ' t y = 0) :
    pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y) =
      WithLp.toLp 2 (((pathHessian he u 1 A φ V t y).fst.re : ℍ[ℝ]), 0) -
        pathError he u w A φ t y := by
  have h1 := pathError_gauge (he := he) hu hu0 w hA' hφ' h.contMDiff_phase t y
  have h2 := pathError_add (he := he) hu hu0 hA hφ h.contMDiff_variation w t y rfl
  have h3 : spinorSMul (direction he u y) (exp (θ t y * I)) 0 = 0 := zero_mul _
  simp only [h.form_eq, h.spinor_eq, h0, WithLp.zero_fst, WithLp.zero_snd, h3, h2] at h1
  have h4 : (pathError he u w A φ t y).fst.re = 0 := by
    rw [pathError, WithLp.toLp_fst, Quaternion.re_smul, Quaternion.re_add, Quaternion.re_sub,
      re_mul_imQ_mul_star, pathCurvature, imQ_re, imQ_re]
    simp
  have h5 : (pathQuadratic (direction he u y) (V t y) (V t y)).fst.re = 0 := by
    rw [pathQuadratic, WithLp.toLp_fst, Quaternion.re_smul, Quaternion.re_add, re_mul_imQ_mul_star]
    simp
  set P := pathError he u w A φ t y
  set L := pathHessian he u 1 A φ V t y
  set Q := pathQuadratic (direction he u y) (V t y) (V t y)
  have h6 := congrArg (fun W : SpinorPair => W.fst) h1
  have h7 : (P + L + Q).snd = 0 := congrArg (fun W : SpinorPair => W.snd) h1
  have h8 : P + L + Q = WithLp.toLp 2 ((L.fst.re : ℍ[ℝ]), 0) := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ h7)
    change (P + L + Q).fst = _
    rw [← Quaternion.re_add_im (P + L + Q).fst]
    simp only [WithLp.toLp_fst] at h6
    rw [h6, add_zero, WithLp.add_fst, WithLp.add_fst, Quaternion.re_add, Quaternion.re_add, h4, h5,
      zero_add, add_zero]
  rw [eq_sub_iff_add_eq, ← h8]
  abel

end Equation

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Functions that are small in mean square on an interval are small at one time. -/
theorem exists_meanNorm_le_of_windowMean_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {E : Type*}
    [NormedAddCommGroup E] {D : ℕ → ℝ → Y → E}
    (hD : ∀ j, Continuous fun p : ℝ × Y => D j p.1 p.2) (s : ℝ)
    (h : Filter.Tendsto (fun j => windowMean e (D j) s) Filter.atTop (𝓝 0)) :
    ∃ t, ∀ η : ℝ, 0 < η → ∃ j, meanNorm e (D j t) ≤ η := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  set μ : Measure ℝ := volume.restrict (Set.Icc s (s + 1)) with hμ
  have hμ1 : μ.prod (frameVolume e) =
      (volume.prod (frameVolume e)).restrict (Set.Icc s (s + 1) ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  let f (j : ℕ) (t : ℝ) : ℝ := ∫ y, ‖D j t y‖ ^ 2 ∂frameVolume e
  have h1 (j : ℕ) : Integrable (fun p : ℝ × Y => ‖D j p.1 p.2‖ ^ 2) (μ.prod (frameVolume e)) := by
    rw [hμ1]
    exact (memLp_window he (hD j) s 2).integrable_norm_pow two_ne_zero
  have h2 (j : ℕ) : Integrable (f j) μ := (h1 j).integral_prod_left
  have h3 (j : ℕ) : eLpNorm (f j - 0) 1 μ = ENNReal.ofReal (windowMean e (D j) s ^ 2) := by
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (h2 j),
      windowMean, Real.sq_sqrt (integral_nonneg fun p => by positivity), ← hμ1,
      integral_prod _ (h1 j)]
    congr 2
    funext t
    exact Real.norm_of_nonneg (integral_nonneg fun y => by positivity)
  have h4 : TendstoInMeasure μ f Filter.atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun j => (h2 j).aestronglyMeasurable)
      aestronglyMeasurable_zero ?_
    simp only [h3]
    simpa using ENNReal.tendsto_ofReal (h.pow 2)
  obtain ⟨ns, -, h5⟩ := h4.exists_seq_tendsto_ae
  have h6 : (ae μ).NeBot := by
    rw [ae_neBot, hμ, ne_eq, Measure.restrict_eq_zero]
    simp
  obtain ⟨t, ht⟩ := h5.exists
  refine ⟨t, fun η hη => ?_⟩
  obtain ⟨i, hi⟩ := (ht.eventually
    (ge_mem_nhds (by simpa using pow_pos hη 2 : (0 : ℝ → ℝ) t < η ^ 2))).exists
  refine ⟨ns i, le_of_sq_le_sq ?_ hη.le⟩
  rw [meanNorm_sq he (u := D (ns i) t) ((hD _).comp (continuous_const.prodMk continuous_id))]
  exact hi

/-- **Pairs that come close to each other** in square mean, after changes of gauge, are gauge
equivalent at one time. -/
theorem exists_gaugeField_eq_of_isGaugeVariation [T2Space Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    (hA₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A₁ p.1 p.2)
    (hφ₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₁ p.1 p.2)
    (hA₂ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A₂ p.1 p.2)
    (hφ₂ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₂ p.1 p.2)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (θ₁ θ₂ : ℝ → Y → ℝ) (V₁ V₂ : ℝ → Y → SpinorPair),
      IsGaugeVariation he u A φ A₁ φ₁ θ₁ V₁ ∧ IsGaugeVariation he u A φ A₂ φ₂ θ₂ V₂ ∧
        windowMean e (fun t y => V₁ t y - V₂ t y) 0 ≤ ε) :
    ∃ t, ∃ g ∈ gaugeGroup Y, gaugeField he u g (fun y => imPart (A₁ t y), φ₁ t) =
      (fun y => imPart (A₂ t y), φ₂ t) := by
  choose θ₁ θ₂ V₁ V₂ h₁ h₂ h3 using fun j : ℕ => h (1 / (j + 1)) (by positivity)
  obtain ⟨t, ht⟩ := exists_meanNorm_le_of_windowMean_le he (D := fun j t y => V₁ j t y - V₂ j t y)
    (fun j => (h₁ j).contMDiff_variation.continuous.sub (h₂ j).contMDiff_variation.continuous) 0
    (squeeze_zero (fun j => Real.sqrt_nonneg _) h3 tendsto_one_div_add_atTop_nhds_zero_nat)
  have h0 {A φ : ℝ → Y → ℍ[ℝ]}
      (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
      (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) :
      IsSmoothField ((fun y => imPart (A t y), φ t) : MonopoleFloer.Field Y) :=
    ⟨imVecCLM.contMDiff.comp (IsSmoothFunctionFamily.contMDiff hA t),
      IsSmoothFunctionFamily.contMDiff hφ t⟩
  refine ⟨t, exists_gaugeField_eq_of_forall hn hu0 (h0 hA₁ hφ₁) (h0 hA₂ hφ₂) fun η hη => ?_⟩
  obtain ⟨j, hj⟩ := ht η hη
  refine ⟨fun y => θ₁ j t y - θ₂ j t y,
    (IsSmoothFunctionFamily.contMDiff (h₁ j).contMDiff_phase t).sub
      (IsSmoothFunctionFamily.contMDiff (h₂ j).contMDiff_phase t), le_trans ?_ hj⟩
  have h4 : Continuous fun y => V₁ j t y - V₂ j t y :=
    (IsSmoothFunctionFamily.contMDiff (h₁ j).contMDiff_variation t).continuous.sub
      (IsSmoothFunctionFamily.contMDiff (h₂ j).contMDiff_variation t).continuous
  refine (meanNorm_le_mul he h4 zero_le_one fun y => ?_).trans_eq (one_mul _)
  rw [one_mul]
  exact (h₁ j).norm_gaugeField_sub_le hu0 (h₂ j) t y

end SeibergWitten.VortexSurface
