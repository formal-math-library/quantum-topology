/-
The linearised Seiberg-Witten equations on the product after a change of gauge.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Changes of gauge on the product

The linearised Seiberg-Witten equations on the product of the line with a three-manifold do not
change if the spinors are multiplied by a function with values in the circle, and the connection is
changed accordingly.

## Main result

* `SeibergWitten.VortexSurface.pathHessian_gauge`: the linearised equations in another gauge.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The derivatives of a spinor in another gauge. -/
private theorem pathDeriv_gauge {θ : ℝ → Y → ℝ} {ψ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (hθ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => θ p.1 p.2) (t, y))
    (hψ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => ψ p.1 p.2)
      (t, y)) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y =>
      spinorSMul (direction he u p.2) (exp (θ p.1 p.2 * I)) (ψ p.1 p.2)) (t, y) ∧ ∀ h : ℍ[ℝ],
    pathDeriv e (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (ψ t y)) t y h =
      spinorSMul (direction he u y) (I * pathDeriv e θ t y h * exp (θ t y * I)) (ψ t y) +
        (spinorSMul (direction he u y) (exp (θ t y * I)) (pathDeriv e ψ t y h) -
          (exp (θ t y * I)).im •
            (ψ t y * pathDeriv e (fun _ y => imQ (direction he u y)) t y h)) := by
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => imQ (direction he u p.2)) (t, y) :=
    ((imQCLM.contMDiff.comp (contMDiff_direction he u hu hu0)).comp contMDiff_snd).mdifferentiable
      (by simp) _
  have hc := Real.differentiable_cos.differentiableAt.comp_mdifferentiableAt hθ
  have hs := Real.differentiable_sin.neg.differentiableAt.comp_mdifferentiableAt hθ
  have h6 (r : ℝ) (n : Fin 3 → ℝ) (q : ℍ[ℝ]) :
      spinorSMul n (exp (r * I)) q = Real.cos r • q + (-Real.sin r) • (q * imQ n) := by
    rw [spinorSMul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, mul_sub, Quaternion.mul_coe_eq_smul,
      mul_smul_comm, neg_smul, sub_eq_add_neg]
  simp only [h6]
  refine ⟨(hc.smul hψ).add (hs.smul (hψ.mul hN)), fun h => ?_⟩
  have h1 := pathDeriv_bilin (e := e) (g := fun _ y => imQ (direction he u y)) (.mul ℝ ℍ[ℝ]) hψ hN
    h
  have h2 := pathDeriv_comp (e := e) hθ Real.differentiable_cos.differentiableAt h
  have h3 := pathDeriv_comp (e := e) hθ Real.differentiable_sin.neg.differentiableAt h
  have h4 := pathDeriv_bilin (e := e) (f := fun t y => Real.cos (θ t y)) (.lsmul ℝ ℝ) hc hψ h
  have h5 := pathDeriv_bilin (e := e) (f := fun t y => -Real.sin (θ t y))
    (g := fun t y => ψ t y * imQ (direction he u y)) (.lsmul ℝ ℝ) hs (hψ.mul hN) h
  have h7 := pathDeriv_add (e := e) (f := fun t y => Real.cos (θ t y) • ψ t y)
    (g := fun t y => (-Real.sin (θ t y)) • (ψ t y * imQ (direction he u y))) (hc.smul hψ)
    (hs.smul (hψ.mul hN)) h
  have h8 (r x : ℝ) (n : Fin 3 → ℝ) (q : ℍ[ℝ]) : spinorSMul n (I * x * exp (r * I)) q =
      (-Real.sin r * x) • q + (-Real.cos r * x) • (q * imQ n) := by
    have h9 : (I * x * exp (r * I)).re = -Real.sin r * x := by
      rw [mul_assoc, I_mul_re, im_ofReal_mul, exp_ofReal_mul_I_im]
      ring
    have h10 : (I * x * exp (r * I)).im = Real.cos r * x := by
      rw [mul_assoc, I_mul_im, re_ofReal_mul, exp_ofReal_mul_I_re, mul_comm]
    rw [spinorSMul, h9, h10, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm,
      neg_mul (Real.cos r), neg_smul, sub_eq_add_neg]
  simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply'] at h1 h4 h5
  rw [fderiv_eq_smul_deriv, Real.deriv_cos, smul_eq_mul] at h2
  rw [fderiv_eq_smul_deriv, deriv.neg', Real.deriv_sin, smul_eq_mul] at h3
  simp only [h8, exp_ofReal_mul_I_im]
  rw [h7, h4, h5, h1, h2, show pathDeriv e (fun t y => -Real.sin (θ t y)) t y h = _ from h3]
  module

omit hu hu0 in
/-- The terms of order zero of the linearised equations are diagonal. -/
private theorem sliceTerm_zero (y : Y) (V : SpinorPair) :
    (sliceTerm u 0 he y V).snd = -dirac he u y 0 V.snd 0 ∧ ∀ W : SpinorPair,
      W.fst = V.fst → (sliceTerm u 0 he y W).fst = (sliceTerm u 0 he y V).fst := by
  have h1 (V : SpinorPair) : sliceTerm u 0 he y V =
      tripleValue (linearizationSymbol he u y 0 0 (valueTriple V, 0)) := by
    simp [sliceTerm]
    rfl
  constructor
  · rw [h1]
    have h2 (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (f : ℝ) :
        linearizationSpinor he u y 0 0 φ b f 0 = dirac he u y 0 φ 0 := by
      simp [linearizationSpinor, spinorSMul, clifford]
    have h3 := dirac_smul he u y 0 2 V.snd 0
    rw [smul_zero] at h3
    change (-(1 / 2) : ℝ) • linearizationSpinor he u y 0 0 ((2 : ℝ) • V.snd) _ _ 0 = _
    rw [h2, h3, smul_smul]
    norm_num
  · intro W hW
    have h2 (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) (k : Fin 3) :
        linearizationForm he u y 0 φ b 0 0 k = linearizationForm he u y 0 0 b 0 0 k := by
      simp [linearizationForm, quadraticPolar_im, spinorInner, clifford]
    have h3 (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) :
        linearizationFunction he u y 0 φ b 0 = linearizationFunction he u y 0 0 b 0 := by
      simp [linearizationFunction, spinorInner, spinorSMul]
    have h4 (V : SpinorPair) : (sliceTerm u 0 he y V).fst =
        (1 / 4 : ℝ) • ((linearizationFunction he u y 0 0 (valueTriple V).2.1 0 : ℝ) : ℍ[ℝ]) -
          (1 / 2 : ℝ) • imQ fun k => linearizationForm he u y 0 0 (valueTriple V).2.1 0 0 k := by
      rw [h1, tripleValue_apply]
      exact congrArg₂ (fun (a : ℝ) b => (1 / 4 : ℝ) • (a : ℍ[ℝ]) - (1 / 2 : ℝ) • imQ b) (h3 _ _)
        (funext (h2 _ _))
    rw [h4, h4, valueTriple_apply, valueTriple_apply, hW]

omit hu hu0 in
/-- The first component of the linearised equations. -/
theorem pathHessian_fst {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {s t : ℝ} {y : Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) : (pathHessian he u s A φ V t y).fst =
        ∑ k, ((unit k).im + (s * (unit k).re : ℝ)) *
          pathDeriv e (fun t y => (V t y).fst) t y (unit k) + (sliceTerm u 0 he y (V t y)).fst +
            (V t y).snd * star (φ t y * imQ (direction he u y)) := by
  let P : SpinorPair →L[ℝ] ℍ[ℝ] := WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]
  have h1 (h : ℍ[ℝ]) : pathDeriv e (fun t y => (V t y).fst) t y h = P (pathDeriv e V t y h) := by
    rw [← P.fderiv (x := V t y)]
    exact pathDeriv_comp hV P.differentiableAt h
  have h2 (k : Fin 4) : P (pathSymbol s (unit k) (pathDeriv e V t y (unit k))) =
      ((unit k).im + (s * (unit k).re : ℝ)) *
        pathDeriv e (fun t y => (V t y).fst) t y (unit k) := by
    rw [h1]
    rfl
  have h3 : P (fieldTerm s (direction he u y) (A t y) (φ t y) (V t y)) =
      (V t y).snd * star (φ t y * imQ (direction he u y)) := add_zero _
  change P (pathHessian he u s A φ V t y) = _
  rw [pathHessian, map_add, map_add, map_sum, h3]
  simp only [h2]
  rfl

omit hu hu0 in
/-- The second component of the linearised equations. -/
theorem pathHessian_snd {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {s t : ℝ} {y : Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) : (pathHessian he u s A φ V t y).snd =
        s • pathDeriv e (fun t y => (V t y).snd) t y (unit 0) - dirac he u y 0 (V t y).snd
          (fun i => pathDeriv e (fun t y => (V t y).snd) t y (unit i.succ)) +
        ((V t y).fst * (φ t y * imQ (direction he u y)) + (1 / 2 : ℝ) •
          (((A t y).im - (s * (A t y).re : ℝ)) * (V t y).snd * imQ (direction he u y))) := by
  let P : SpinorPair →L[ℝ] ℍ[ℝ] := WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]
  have h1 (h : ℍ[ℝ]) : pathDeriv e (fun t y => (V t y).snd) t y h = P (pathDeriv e V t y h) := by
    rw [← P.fderiv (x := V t y)]
    exact pathDeriv_comp hV P.differentiableAt h
  have h2 (k : Fin 4) : P (pathSymbol s (unit k) (pathDeriv e V t y (unit k))) =
      ((s * (unit k).re : ℝ) - (unit k).im) *
        pathDeriv e (fun t y => (V t y).snd) t y (unit k) := by
    rw [h1]
    rfl
  have h3 (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) : dirac he u y 0 ψ dψ =
      ∑ i, imQ (Pi.single i 1) * dψ i + dirac he u y 0 ψ 0 := by
    have h4 := dirac_add he u y 0 0 ψ dψ 0
    rw [zero_add, add_zero] at h4
    rw [h4]
    congr 1
    simp [dirac, spinorDeriv, clifford]
  have h4 : P (sliceTerm u 0 he y (V t y)) = -dirac he u y 0 (V t y).snd 0 := (sliceTerm_zero y _).1
  have h5 (a : ℍ[ℝ]) (b : ℍ[ℝ]) : P (fieldTerm s (direction he u y) a b (V t y)) =
      (V t y).fst * (b * imQ (direction he u y)) +
        (1 / 2 : ℝ) • ((a.im - (s * a.re : ℝ)) * (V t y).snd * imQ (direction he u y)) := rfl
  have h6 : (unit 0).re = 1 ∧ (unit 0).im = 0 := ⟨rfl, rfl⟩
  have h7 (k : Fin 3) : (unit k.succ).re = 0 ∧ (unit k.succ).im = imQ (Pi.single k 1) := by
    fin_cases k <;> exact ⟨rfl, rfl⟩
  change P (pathHessian he u s A φ V t y) = _
  rw [pathHessian, map_add, map_add, map_sum, h3, h4, h5]
  simp only [h2, Fin.sum_univ_succ (n := 3), h6, h7, mul_one, mul_zero, sub_zero,
    Quaternion.coe_mul_eq_smul, Quaternion.coe_zero, zero_sub, neg_mul, Finset.sum_neg_distrib]
  abel

omit hu hu0 in
/-- The Dirac operator for another connection. -/
private theorem dirac_eq_sub (y : Y) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u y a ψ dψ =
      dirac he u y 0 ψ dψ - (1 / 2 : ℝ) • (imQ a * ψ * imQ (direction he u y)) := by
  have h1 : imQ a = ∑ i, a i • imQ (Pi.single i 1) := by
    rw [Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 (i : Fin 3) : spinorDeriv he u y a ψ dψ i = spinorDeriv he u y 0 ψ dψ i -
      (a i / 2) • (ψ * imQ (direction he u y)) := by
    simp [spinorDeriv]
  simp only [dirac, clifford, h1, h2, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_inv_mul, one_div]

/-- **The linearised equations in another gauge.** -/
theorem pathHessian_gauge {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {θ : ℝ → Y → ℝ} {s t : ℝ}
    {y : Y}
    (hθ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => θ p.1 p.2) (t, y))
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) :
    pathHessian he u s (fun t y => A t y - 2 * pathGradient e θ t y)
        (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y))
        (fun t y => WithLp.toLp 2
          ((V t y).fst, spinorSMul (direction he u y) (exp (θ t y * I)) (V t y).snd)) t y =
      WithLp.toLp 2 ((pathHessian he u s A φ V t y).fst, spinorSMul (direction he u y)
        (exp (θ t y * I)) (pathHessian he u s A φ V t y).snd) := by
  have hV1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => (V p.1 p.2).fst)
      (t, y) := (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV
  have hV2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => (V p.1 p.2).snd)
      (t, y) := (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV
  obtain ⟨hψ, hd⟩ :=
    pathDeriv_gauge (he := he) (ψ := fun t y => (V t y).snd) hu hu0 hθ hV2
  have hV' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y =>
      WithLp.toLp 2 ((V p.1 p.2).fst, spinorSMul (direction he u p.2) (exp (θ p.1 p.2 * I))
        (V p.1 p.2).snd)) (t, y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.differentiableAt.comp_mdifferentiableAt
      (hV1.prodMk_space hψ)
  have hq : imQ (direction he u y) * imQ (direction he u y) = -1 :=
    imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu0 y))
  obtain ⟨q, hq', hS, hqN, hI⟩ : ∃ q : ℍ[ℝ], q * star q = 1 ∧
      (∀ ψ, spinorSMul (direction he u y) (exp (θ t y * I)) ψ = ψ * q) ∧
      q * imQ (direction he u y) = imQ (direction he u y) * q ∧ ∀ (r : ℝ) (ψ : ℍ[ℝ]),
        spinorSMul (direction he u y) (I * r * exp (θ t y * I)) ψ =
          -r • (ψ * (imQ (direction he u y) * q)) := by
    have hN2 : imQ (direction he u y) * ((exp (θ t y * I)).re - (exp (θ t y * I)).im •
        imQ (direction he u y)) = (exp (θ t y * I)).re • imQ (direction he u y) +
          ((exp (θ t y * I)).im : ℍ[ℝ]) := by
      rw [mul_sub, mul_smul_comm, hq, Quaternion.mul_coe_eq_smul, smul_neg, sub_neg_eq_add,
        ← Quaternion.coe_mul_eq_smul _ (1 : ℍ[ℝ]), mul_one]
    refine ⟨_, ?_, fun ψ => rfl, ?_, fun r ψ => ?_⟩
    · have h1 := direction_sq_add_sq_add_sq he u (hu0 y)
      rw [Quaternion.self_mul_star, ← Quaternion.coe_one, Quaternion.coe_inj,
        Quaternion.normSq_def', exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
        Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, imQ_re,
        imQ_imI, imQ_imJ, imQ_imK, smul_eq_mul]
      linear_combination Real.sin (θ t y) ^ 2 * h1 + Real.cos_sq_add_sin_sq (θ t y)
    · rw [hN2, sub_mul, smul_mul_assoc, hq, Quaternion.coe_mul_eq_smul, smul_neg, sub_neg_eq_add,
        ← Quaternion.coe_mul_eq_smul _ (1 : ℍ[ℝ]), mul_one]
    · have h1 : (I * r * exp (θ t y * I)).re = -r * (exp (θ t y * I)).im := by
        rw [mul_assoc, I_mul_re, im_ofReal_mul, neg_mul]
      have h2 : (I * r * exp (θ t y * I)).im = r * (exp (θ t y * I)).re := by
        rw [mul_assoc, I_mul_im, re_ofReal_mul]
      rw [hN2, spinorSMul, h1, h2, ← mul_smul_comm, smul_add, smul_smul, Quaternion.coe_mul,
        Quaternion.coe_mul_eq_smul]
      congr 1
      module
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · refine (pathHessian_fst hV').trans (Eq.trans ?_ (pathHessian_fst hV).symm)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ((sliceTerm_zero y (V t y)).2 _ rfl)) ?_
    rw [WithLp.toLp_snd, hS, hS, mul_assoc, mul_assoc, hqN, ← mul_assoc (φ t y), star_mul,
      ← mul_assoc q, hq', one_mul]
  · have h2 := dirac_gaugeJet he u hu0 y (exp (θ t y * I))
      (fun i => -pathDeriv e θ t y (unit i.succ)) (V t y).snd 0
      fun i => pathDeriv e (fun t y => (V t y).snd) t y (unit i.succ)
    have h3 (i : Fin 3) : -I * ((-pathDeriv e θ t y (unit i.succ) : ℝ) : ℂ) * exp (θ t y * I) =
        I * pathDeriv e θ t y (unit i.succ) * exp (θ t y * I) := by
      push_cast
      ring
    have h4 : pathDeriv e (fun _ y => imQ (direction he u y)) t y (unit 0) = 0 := by
      rw [pathDeriv_unit_zero, deriv_const]
    have h5 : (A t y - 2 * pathGradient e θ t y).im -
        (s * (A t y - 2 * pathGradient e θ t y).re : ℝ) = (A t y).im - (s * (A t y).re : ℝ) +
          (2 : ℝ) • (((s * pathDeriv e θ t y (unit 0) : ℝ) : ℍ[ℝ]) -
            imQ fun i => pathDeriv e θ t y (unit i.succ)) := by
      rw [two_mul, ← two_smul ℝ, pathGradient_eq]
      simp only [pathDeriv_unit_zero, pathDeriv_unit_succ]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
    have h6 : imQ (0 + (2 : ℝ) • fun i => -pathDeriv e θ t y (unit i.succ)) =
        -(2 : ℝ) • imQ fun i => pathDeriv e θ t y (unit i.succ) := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [dirac_eq_sub, h6] at h2
    simp only [h3] at h2
    refine (pathHessian_snd hV').trans ?_
    simp only [WithLp.toLp_snd, WithLp.toLp_fst, hd, h4, h5, mul_zero, smul_zero, sub_zero]
    rw [pathHessian_snd hV]
    simp only [hS, hI, pathDeriv_unit_succ] at h2 ⊢
    rw [eq_add_of_sub_eq h2]
    simp only [mul_assoc, hqN, add_mul, sub_mul, smul_mul_assoc, smul_add, smul_sub, smul_smul,
      Quaternion.coe_mul_eq_smul]
    module

end SeibergWitten.VortexSurface
