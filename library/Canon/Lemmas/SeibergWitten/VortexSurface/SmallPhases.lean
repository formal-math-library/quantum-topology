/-
Small phases and the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.SolutionGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallVariations
import Canon.Lemmas.SeibergWitten.VortexSurface.TemporalGauge

/-!
# Small phases

A gauge transformation with small phases changes the linearised Seiberg-Witten equations by a term
that contains the derivatives of the phases.  These need not be small.  But integrated against test
fields the term is small, since the equations in the two gauges are conjugate.

## Main results

* `SeibergWitten.VortexSurface.abs_integral_inner_gaugeField_le`: the term is small as a form.
* `SeibergWitten.VortexSurface.isSmallTermWith_of_forall`: terms that are small on test fields are
  small terms.
* `SeibergWitten.VortexSurface.exists_isSmallTerm_phase`: **small phases are small terms**, near
  explicit static pairs.  An explicit number bounds these terms in
  `SeibergWitten.VortexSurface.exists_isSmallTermWith_phase`.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set SeibergWitten.VortexLine
open ContinuousLinearMap (adjoint)
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

open private apply_eq_sub exists_rpow product_le slow_le from
  Canon.Lemmas.SeibergWitten.VortexSurface.SmallVariations

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The arithmetic of small phases. -/
private theorem phase_le {b κ C M P Q P' Q' i j n s : ℝ} (hb : 0 < b) (hκ : 0 < κ) (hC : 1 ≤ C)
    (hκC : 16 * C * κ ≤ 1) (hM : 1 ≤ M) (hMb : M ^ 2 ≤ κ ^ 2 * b) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hP' : 0 ≤ P') (hQ' : 0 ≤ Q') (hi : M * i ≤ κ * (P + Q) * Q')
    (hj : j ≤ 2 * b⁻¹ * (P * Q' + (3 * C * n + (Q + s)) * P')) (hn : n ≤ κ * Q + 2 * M * P)
    (hs : s ≤ κ * Q + M * P) : 6 * C * M * (i + j) ≤ 16 * C * κ * ((P + Q) * (P' + Q')) := by
  have h1 : 3 * C * n + (Q + s) ≤ 7 * C * M * (P + Q) := by
    have e1 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 3 * C)
    have e2 : M * P ≤ C * (M * P) := le_mul_of_one_le_left (by positivity) hC
    have e3 : Q ≤ C * M * Q := le_mul_of_one_le_left hQ (one_le_mul_of_one_le_of_one_le hC hM)
    have e4 : κ * Q ≤ C * (κ * Q) := le_mul_of_one_le_left (by positivity) hC
    have e5 := mul_le_mul_of_nonneg_right hκC hQ
    linarith
  have h2 : P * Q' + (3 * C * n + (Q + s)) * P' ≤ 7 * C * M * ((P + Q) * (P' + Q')) := by
    have e1 : P ≤ 7 * C * M * (P + Q) := (le_add_of_nonneg_right hQ).trans
      (le_mul_of_one_le_left (by positivity) (by
        linarith [one_le_mul_of_one_le_of_one_le hC hM]))
    linarith [mul_le_mul_of_nonneg_right e1 hQ', mul_le_mul_of_nonneg_right h1 hP']
  have h3 : M ^ 2 * b⁻¹ ≤ κ ^ 2 := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hb]
  have h4 : M * i ≤ κ * ((P + Q) * (P' + Q')) := by
    refine hi.trans ?_
    rw [mul_assoc]
    gcongr
    exact le_add_of_nonneg_left hP'
  calc 6 * C * M * (i + j) = 6 * C * (M * i) + 6 * C * M * j := by ring
    _ ≤ 6 * C * (κ * ((P + Q) * (P' + Q'))) +
        6 * C * M * (2 * b⁻¹ * (7 * C * M * ((P + Q) * (P' + Q')))) :=
          add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
            (mul_le_mul_of_nonneg_left (hj.trans (by gcongr)) (by positivity))
    _ = 6 * C * κ * ((P + Q) * (P' + Q')) +
        84 * C ^ 2 * (M ^ 2 * b⁻¹) * ((P + Q) * (P' + Q')) := by ring
    _ ≤ 6 * C * κ * ((P + Q) * (P' + Q')) + 84 * C ^ 2 * κ ^ 2 * ((P + Q) * (P' + Q')) := by
        gcongr
    _ = C * κ * (6 + 84 * (C * κ)) * ((P + Q) * (P' + Q')) := by ring
    _ ≤ C * κ * 16 * ((P + Q) * (P' + Q')) := by
        gcongr
        linarith
    _ = _ := by ring

/-- Small phases move variations little. -/
private theorem norm_gaugePair_sub_le (hu0 : ∀ x, u x ≠ 0) (y : Y) (r : ℝ) (X : SpinorPair) :
    ‖gaugePair (direction he u y) (exp (r * I)) X - X‖ ≤ 2 * |r| * ‖X‖ := by
  have h1 := norm_spinorSMul_exp_sub_le (direction_sq_add_sq_add_sq he u (hu0 y)) r X.snd
  have h2 : gaugePair (direction he u y) (exp (r * I)) X - X =
      WithLp.toLp 2 (0, spinorSMul (direction he u y) (exp (I * r)) X.snd - X.snd) :=
    WithLp.ofLp_injective 2 (Prod.ext (sub_self _) (by rw [mul_comm I]; rfl))
  rw [h2, WithLp.norm_toLp_snd]
  exact h1.trans (by gcongr; exact WithLp.norm_snd_le _ X)

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- Gauge transformations carry test fields to test fields. -/
private theorem isTestField_gaugePair {γ : ℝ → Y → ℂ} {Ω : Set (ℝ × Y)} {V : ℝ → Y → SpinorPair}
    (hV : IsTestField Ω V)
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => γ p.1 p.2)
    (h : ∀ t y, ‖γ t y‖ = 1) :
    IsTestField Ω fun t y => gaugePair (direction he u y) (γ t y) (V t y) := by
  let F (t : ℝ) (y : Y) : SpinorPair :=
    WithLp.toLp 2 ((V t y).fst, spinorSMul (direction he u y) (γ t y) (V t y).snd)
  have hF (t : ℝ) (y : Y) : ‖F t y‖ = ‖V t y‖ := by
    have h1 := norm_gaugePair (he := he) hu0 y (h t y) (V t y)
    exact h1
  have h0 : Function.support (fun p : ℝ × Y => F p.1 p.2) =
      Function.support fun p : ℝ × Y => V p.1 p.2 := by
    ext p
    rw [Function.mem_support, Function.mem_support, ← norm_ne_zero_iff, hF, norm_ne_zero_iff]
  suffices hF' : IsTestField Ω F from hF'
  refine ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
    (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1).prodMk_space
      (contDiff_spinorSMul.comp_contMDiff (((contMDiff_direction he u hu hu0).comp
        contMDiff_snd).prodMk_space (hγ.prodMk_space
          ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1))))), ?_, ?_⟩
  · rw [HasCompactSupport, tsupport, h0]
    exact hV.2.1
  · rw [tsupport, h0]
    exact hV.2.2

/-- The linearised equations at a static pair in another gauge. -/
private theorem pathHessian_gaugeField (x : MonopoleFloer.Field Y) {ξ : Y → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) {W : ℝ → Y → SpinorPair}
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => W p.1 p.2) (s t : ℝ)
    (y : Y) :
    pathHessian he u s (fun _ y => imQ ((gaugeField he u (fun y => exp (ξ y * I)) x).1 y))
        (fun _ => (gaugeField he u (fun y => exp (ξ y * I)) x).2)
        (fun t y => gaugePair (direction he u y) (exp (ξ y * I)) (W t y)) t y =
      gaugePair (direction he u y) (exp (ξ y * I))
        (pathHessian he u s (fun _ y => imQ (x.1 y)) (fun _ => x.2) W t y) := by
  have hξ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ξ p.2 :=
    hξ.comp contMDiff_snd
  have h1 := pathHessian_gauge (he := he) (A := fun _ y => imQ (x.1 y)) (φ := fun _ => x.2)
    (V := W) (s := s) (t := t) (y := y) (θ := fun _ => ξ) hu hu0
    (hξ'.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
  have h2 : (gaugeField he u (fun y => exp (ξ y * I)) x).2 y =
      spinorSMul (direction he u y) (exp (ξ y * I)) (x.2 y) := rfl
  have h3 : (gaugeField he u (fun y => exp (ξ y * I)) x).1 y =
      fun k => x.1 y k - 2 * frameDeriv e k ξ y := funext fun k => by
    have h5 := gaugeField_exp_fst_sub (he := he) (u := u) hξ x x y k
    simp only [mul_comm I, Prod.fst_sub, Pi.sub_apply] at h5
    linarith
  have h4 : imQ ((gaugeField he u (fun y => exp (ξ y * I)) x).1 y) =
      imQ (x.1 y) - 2 * pathGradient e (fun _ => ξ) t y := by
    have h5 : deriv (fun _ : ℝ => ξ y) t = 0 := by simp
    rw [pathGradient_eq, h5, h3, two_mul, ← two_smul ℝ]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [pathHessian, h2, h4]
  exact h1

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Small phases** change the linearised equations little, as forms. -/
theorem abs_integral_inner_gaugeField_le {x : MonopoleFloer.Field Y}
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (x.1 y))
    (hx' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x.2) {ξ : Y → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ)
    {δ : ℝ} (hδ : ∀ y, |ξ y| ≤ δ) {V U : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) (hU : IsTestField univ U) :
    let z := gaugeField he u (fun y => exp (ξ y * I)) x
    |∫ p : ℝ × Y, ⟪pathHessian he u 1 (fun _ y => imQ (z.1 y)) (fun _ => z.2) V p.1 p.2 -
        pathHessian he u 1 (fun _ y => imQ (x.1 y)) (fun _ => x.2) V p.1 p.2, U p.1 p.2⟫
          ∂(volume.prod (frameVolume e))| ≤
      2 * δ * (∫ p : ℝ × Y, ‖V p.1 p.2‖ * ‖pathHessian he u (-1) (fun _ y => imQ (z.1 y))
          (fun _ => z.2) U p.1 p.2‖ ∂(volume.prod (frameVolume e)) +
        ∫ p : ℝ × Y, ‖pathHessian he u 1 (fun _ y => imQ (x.1 y)) (fun _ => x.2) V p.1 p.2‖ *
          ‖U p.1 p.2‖ ∂(volume.prod (frameVolume e))) := by
  intro z
  let μ : Measure (ℝ × Y) := volume.prod (frameVolume e)
  have hn1 (y : Y) := direction_sq_add_sq_add_sq he u (hu0 y)
  have hδ0 (y : Y) : 0 ≤ δ := (abs_nonneg _).trans (hδ y)
  -- variations in the other gauge
  let S (V : ℝ → Y → SpinorPair) t y :=
    gaugePair (direction he u y) (exp ((-ξ y : ℝ) * I)) (V t y)
  have hS {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) : IsTestField univ (S V) := by
    refine isTestField_gaugePair (he := he) (γ := fun _ y => exp ((-ξ y : ℝ) * I)) hu hu0 hV ?_
      fun _ _ => norm_exp_ofReal_mul_I _
    have h1 : ContDiff ℝ ∞ fun r : ℝ => exp ((-r : ℝ) * I) :=
      ((ofRealCLM.contDiff.comp contDiff_neg).mul contDiff_const).cexp
    exact h1.comp_contMDiff (hξ.comp contMDiff_snd)
  have hTS (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
      gaugePair (direction he u y) (exp (ξ y * I)) (S V t y) = V t y := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    refine (spinorSMul_spinorSMul (hn1 y) _ _ _).trans ?_
    rw [← exp_add, ofReal_neg, neg_mul, neg_add_cancel, exp_zero]
    simp [spinorSMul]
  have hT (y : Y) (X : SpinorPair) :
      ‖gaugePair (direction he u y) (exp (ξ y * I)) X‖ = ‖X‖ :=
    norm_gaugePair hu0 y (norm_exp_ofReal_mul_I _) X
  have hT' (y : Y) (X X' : SpinorPair) : ⟪gaugePair (direction he u y) (exp (ξ y * I)) X,
      gaugePair (direction he u y) (exp (ξ y * I)) X'⟫ = ⟪X, X'⟫ :=
    (LinearIsometry.mk _ (hT y)).inner_map_map X X'
  have hL {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (s t : ℝ) (y : Y) :
      pathHessian he u s (fun _ y => imQ (z.1 y)) (fun _ => z.2) V t y =
        gaugePair (direction he u y) (exp (ξ y * I))
          (pathHessian he u s (fun _ y => imQ (x.1 y)) (fun _ => x.2) (S V) t y) := by
    rw [← pathHessian_gaugeField hu hu0 x hξ (hS hV).1]
    simp only [hTS]
    rfl
  have hS' (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : ‖S V t y - V t y‖ ≤ 2 * δ * ‖V t y‖ := by
    refine (norm_gaugePair_sub_le hu0 y _ _).trans ?_
    rw [abs_neg]
    gcongr
    exact hδ y
  have hx₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (x.1 p.2) :=
    hx.comp contMDiff_snd
  have hx₂ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => x.2 p.2 :=
    hx'.comp contMDiff_snd
  let L s := pathHessian he u s (fun _ y => imQ (x.1 y)) fun _ => x.2
  have hLx {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (s : ℝ) : IsCompactPath (L s V) :=
    (hV.pathHessian (he := he) hu hu0 hx₁ hx₂ s).isCompactPath
  have hI {V W : ℝ → Y → SpinorPair} (hV : IsCompactPath V) (hW : IsCompactPath W) :
      Integrable (fun p : ℝ × Y => ⟪V p.1 p.2, W p.1 p.2⟫) μ := hV.integrable_inner he hW
  have h0 {V U : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hU : IsTestField univ U) :
      ∫ p : ℝ × Y, ⟪L 1 V p.1 p.2, U p.1 p.2⟫ ∂μ = ∫ p : ℝ × Y, ⟪V p.1 p.2, L (-1) U p.1 p.2⟫ ∂μ :=
    integral_inner_pathHessian (he := he) (A := fun _ y => imQ (x.1 y)) (φ := fun _ => x.2) hu hu0
      hx₁ hx₂ hV hU 1
  have h1 := h0 (hS hV) (hS hU)
  have h2 := h0 hV (hS hU)
  have h3 : ∫ p : ℝ × Y, ⟪pathHessian he u 1 (fun _ y => imQ (z.1 y)) (fun _ => z.2) V p.1 p.2 -
      L 1 V p.1 p.2, U p.1 p.2⟫ ∂μ = ∫ p : ℝ × Y, (⟪S V p.1 p.2 - V p.1 p.2, L (-1) (S U) p.1 p.2⟫ +
        ⟪L 1 V p.1 p.2, S U p.1 p.2 - U p.1 p.2⟫) ∂μ := by
    have h4 (p : ℝ × Y) : ⟪pathHessian he u 1 (fun _ y => imQ (z.1 y)) (fun _ => z.2) V p.1 p.2 -
        L 1 V p.1 p.2, U p.1 p.2⟫ =
          ⟪L 1 (S V) p.1 p.2, S U p.1 p.2⟫ - ⟪L 1 V p.1 p.2, U p.1 p.2⟫ := by
      rw [inner_sub_left, hL hV]
      nth_rw 1 [← hTS U p.1 p.2]
      rw [hT']
    have h5 {V V' W : ℝ → Y → SpinorPair} (hV : IsCompactPath V) (hV' : IsCompactPath V')
        (hW : IsCompactPath W) : Integrable (fun p : ℝ × Y => ⟪V p.1 p.2, W p.1 p.2⟫ -
          ⟪V' p.1 p.2, W p.1 p.2⟫) μ := (hI hV hW).sub (hI hV' hW)
    have h6 {V W W' : ℝ → Y → SpinorPair} (hV : IsCompactPath V) (hW : IsCompactPath W)
        (hW' : IsCompactPath W') : Integrable (fun p : ℝ × Y => ⟪V p.1 p.2, W p.1 p.2⟫ -
          ⟪V p.1 p.2, W' p.1 p.2⟫) μ := (hI hV hW).sub (hI hV hW')
    simp only [h4, inner_sub_left, inner_sub_right]
    rw [integral_sub (hI (hLx (hS hV) 1) (hS hU).isCompactPath) (hI (hLx hV 1) hU.isCompactPath),
      integral_add (h5 (hS hV).isCompactPath hV.isCompactPath (hLx (hS hU) (-1)))
        (h6 (hLx hV 1) (hS hU).isCompactPath hU.isCompactPath),
      integral_sub (hI (hS hV).isCompactPath (hLx (hS hU) (-1)))
        (hI hV.isCompactPath (hLx (hS hU) (-1))),
      integral_sub (hI (hLx hV 1) (hS hU).isCompactPath) (hI (hLx hV 1) hU.isCompactPath)]
    linarith
  have h7 (p : ℝ × Y) : ‖pathHessian he u (-1) (fun _ y => imQ (z.1 y)) (fun _ => z.2) U p.1 p.2‖ =
      ‖L (-1) (S U) p.1 p.2‖ := by rw [hL hU, hT]
  have h8 {V W : ℝ → Y → SpinorPair} (hV : IsCompactPath V) (hW : IsCompactPath W) :
      Integrable (fun p : ℝ × Y => 2 * δ * (‖V p.1 p.2‖ * ‖W p.1 p.2‖)) μ :=
    (hV.integrable_norm_mul_norm he hW).const_mul _
  have h9 := h8 hV.isCompactPath (hLx (hS hU) (-1))
  have h10 := h8 (hLx hV 1) hU.isCompactPath
  simp only [h7]
  rw [h3, ← Real.norm_eq_abs, mul_add, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h9 h10]
  refine norm_integral_le_of_norm_le (h9.add h10) (ae_of_all _ fun p => ?_)
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_)
    ((norm_inner_le_norm _ _).trans ?_))
  · rw [← mul_assoc]
    gcongr
    exact hS' V _ _
  · rw [mul_left_comm]
    gcongr
    exact hS' U _ _

omit [T2Space Y] in
/-- Terms that are small on test fields are small terms. -/
theorem isSmallTermWith_of_forall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    {R : SquarePaths H →L[ℝ] SquarePaths H} {b c : ℝ →ᵇ H →L[ℝ] H} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2)
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hb : IsPairOperator he u ι R b A φ) (hbc : IsPairOperator he u ι R (b + c) A' φ') {ε M : ℝ}
    (hM : 1 ≤ M) (h : ∀ W, IsTestField univ W →
      let E t y := pathHessian he u 1 A' φ' W t y - pathHessian he u 1 A φ W t y
      pathMean e E ≤ ε * pathMean e (pathHessian he u 1 A φ W) + M * pathMean e W ∧
        ∀ U, IsTestField univ U →
          M * |∫ p : ℝ × Y, ⟪E p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
            ε * ((pathMean e W + pathMean e (pathHessian he u 1 A φ W)) *
              (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)))) :
    IsSmallTermWith ε M R (fibreMul volume 2 b) (fibreMul volume 2 c) := by
  have hL {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) (s : ℝ) :=
    hW.pathHessian (he := he) hu hu0 hA hφ s
  let E (W : ℝ → Y → SpinorPair) t y :=
    pathHessian he u 1 A' φ' W t y - pathHessian he u 1 A φ W t y
  have hE {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : IsTestField univ (E W) ∧
      ∀ {f}, R f = ι W → fibreMul volume 2 c (R f) = ι (E W) := by
    have h1 := hW.pathHessian (he := he) hu hu0 hA' hφ' 1
    have h2 : IsTestField univ (E W) :=
      ((⟨_, h1⟩ : testFields Y) - (⟨_, hL hW 1⟩ : testFields Y)).2
    refine ⟨h2, fun {f} hf => ?_⟩
    rw [apply_eq_sub (he := he) hι (hL hW 1) h1 h2 fun t y => (add_sub_cancel _ _).symm,
      ← hbc.apply_eq hW hf, ← hb.apply_eq hW hf]
    change _ = f + fibreMul volume 2 (b + c) (R f) - (f + fibreMul volume 2 b (R f))
    rw [map_add, add_apply]
    abel
  refine ⟨hM, fun f => ⟨?_, fun g => ?_⟩⟩
  · refine hb.dense.induction (P := fun f => ‖fibreMul volume 2 c (R f)‖ ≤
      ε * ‖greenOperator R b f‖ + M * ‖R f‖) ?_ (isClosed_le (by fun_prop) (by fun_prop)) f
    rintro f ⟨W, hW, hf⟩
    rw [(hE hW).2 hf, hb.apply_eq hW hf, hf, norm_eq_pathMean_of_inner hι (hE hW).1,
      norm_eq_pathMean_of_inner hι (hL hW 1), norm_eq_pathMean_of_inner hι hW]
    exact (h W hW).1
  · rw [adjoint_fibreMul]
    refine hb.dense.induction (P := fun f => M * |⟪fibreMul volume 2 c (R f), adjoint R g⟫| ≤
      ε * ((‖R f‖ + ‖greenOperator R b f‖) *
        (‖adjoint R g‖ + ‖greenOperator (adjoint R) (adjointTerm b) g‖))) ?_
          (isClosed_le (by fun_prop) (by fun_prop)) f
    rintro f ⟨W, hW, hf⟩
    refine hb.dense_adjoint.induction (P := fun g => M * |⟪_, adjoint R g⟫| ≤ _ * (_ *
      (‖adjoint R g‖ + ‖greenOperator (adjoint R) (adjointTerm b) g‖))) ?_
        (isClosed_le (by fun_prop) (by fun_prop)) g
    rintro g ⟨U, hU, hg⟩
    rw [(hE hW).2 hf, hb.apply_eq hW hf, hb.adjoint_apply_eq hU hg, hf, hg, hι _ _ (hE hW).1 hU,
      norm_eq_pathMean_of_inner hι (hL hW 1), norm_eq_pathMean_of_inner hι hW,
      norm_eq_pathMean_of_inner hι hU, norm_eq_pathMean_of_inner hι (hL hU (-1))]
    exact (h W hW).2 U hU

/-- **Small phases are small terms**, with an explicit bound of these terms. -/
theorem exists_isSmallTermWith_phase (C : ℝ) : ∃ Λ ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {v m : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]} {V V₀ W : Y → SpinorPair}
      {x₀ : MonopoleFloer.Field Y} {ξ : Y → ℝ} {H : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {R : PathOperator H} {β γ : H →L[ℝ] H}, ρ₀ ≤ ρ → Continuous v → (∀ y, v y ⬝ᵥ v y = 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsUniformlyOnto he u (fun _ => v) (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => A)
        (fun _ => φ) →
      IsNearbyEnd e (1 / 64) ρ A φ V₀ x₀ →
      IsSlowlySmall he u (fun _ => v) (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => V₀) →
      Continuous V → (∀ s, windowFour e (fun _ => V) s ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ → (∀ y, |ξ y| ≤ ρ ^ (-1 / 4 : ℝ)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W → (∀ y, ‖W y‖ ≤ C * (1 + ‖V y‖ + ‖V₀ y‖)) →
      let z := gaugeField he u (fun y => exp (ξ y * I)) x₀
      (∀ y, A y - 2 * star (V₀ y + W y).fst = imQ (z.1 y)) → (∀ y, φ y + (V₀ y + W y).snd = z.2 y) →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A) (fun _ => φ) →
      IsPairOperator he u ι R (.const ℝ γ) (fun _ y => imQ (z.1 y)) (fun _ => z.2) →
      IsSmallTermWith ε (Λ * (ρ ^ (1 / 64 : ℝ)) ^ 3 / ε) R (β.compLpL 2 volume)
        ((γ - β).compLpL 2 volume) := by
  obtain ⟨C₁, hC₁, hCC₁⟩ : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ C + 1 ≤ C₁ :=
    ⟨|C| + 1, by linarith [abs_nonneg C], by linarith [le_abs_self C]⟩
  refine ⟨768 * C₁ ^ 2, by nlinarith, fun ε hε => ?_⟩
  obtain ⟨κ, hκ, hκε⟩ : ∃ κ > 0, 16 * C₁ * κ = ε :=
    ⟨ε / (16 * C₁), div_pos hε.1 (by positivity), mul_div_cancel₀ _ (by positivity)⟩
  have hκC : 16 * C₁ * κ ≤ 1 := hκε.trans_le hε.2
  have hκ1 : κ ≤ 1 := by nlinarith
  refine ⟨max 1 ((96 / (κ ^ 2) ^ 2) ^ 8), ?_⟩
  intro ρ v m A φ V V₀ W x₀ ξ H _ _ _ ι R β γ hρ hv hv1 hA hφ h hx hV₀ hV hVs hξ hξs hW hWs z hz1
    hz2 hι hβ hγ
  obtain ⟨b, hb, hb4, h12, h11, h14, h6⟩ :=
    exists_rpow (τ := 1 / 64) (by norm_num) (pow_pos hκ 2) hρ
  have ha : 1 ≤ ρ ^ (1 / 64 : ℝ) := Real.one_le_rpow ((le_max_left _ _).trans hρ) (by norm_num)
  set a := ρ ^ (1 / 64 : ℝ)
  have hb0 : 0 < b := one_pos.trans_le hb
  have h6' : 96 * a ^ 6 ≤ κ ^ 2 * b := h6.trans (by
    gcongr
    exact pow_le_of_le_one hκ.le hκ1 two_ne_zero)
  set M := 8 * a ^ 3 / κ
  have hM : 1 ≤ M := by
    rw [one_le_div hκ]
    linarith [one_le_pow₀ ha (n := 3)]
  have hMb : M ^ 2 ≤ κ ^ 2 * b := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith [pow_nonneg (zero_le_one.trans ha) 6]
  have hV₀' : Continuous fun p : ℝ × Y => V₀ p.2 := hx.contMDiff.continuous.comp continuous_snd
  have hA₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.2 :=
    hA.comp contMDiff_snd
  have hφ₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.2 :=
    hφ.comp contMDiff_snd
  -- the linearised equations at the exact pair and at its gauge transform
  have e1 (U : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
      pathHessian he u 1 (fun _ y => imQ (x₀.1 y)) (fun _ => x₀.2) U t y =
        pathHessian he u 1 (fun _ => A) (fun _ => φ) U t y +
          shiftTerm (direction he u y) (V₀ y) (U t y) := by
    rw [pathHessian_eq_add (fun _ => A) (fun _ => φ), ← hx.form_eq, ← hx.spinor_eq,
      sub_sub_cancel_left, add_sub_cancel_left, fieldTerm_eq_shiftTerm]
  have e2 {s : ℝ} (hs : s = 1 ∨ s = -1) (U : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
      ‖pathHessian he u s (fun _ y => imQ (z.1 y)) (fun _ => z.2) U t y -
        pathHessian he u s (fun _ => A) (fun _ => φ) U t y‖ ≤
          3 * C₁ * ‖(1 + ‖V y‖ + ‖V₀ y‖) * ‖U t y‖‖ := by
    refine (norm_pathHessian_sub_le hu0 hs (fun _ => A) (fun _ => φ) U t y).trans ?_
    rw [← hz1, ← hz2, add_sub_cancel_left, sub_sub_cancel_left, norm_neg, norm_mul, norm_star,
      show ‖(2 : ℍ[ℝ])‖ = 2 from (Quaternion.norm_coe 2).trans abs_two, norm_mul, norm_norm,
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    gcongr
    have e3 := norm_add_le (V₀ y) (W y)
    have e4 : 0 ≤ (C₁ - 1 - C) * (1 + ‖V y‖ + ‖V₀ y‖) := mul_nonneg (by linarith) (by positivity)
    linarith [WithLp.norm_fst_le _ (V₀ y + W y), WithLp.norm_snd_le _ (V₀ y + W y), hWs y,
      norm_nonneg (V y)]
  have hc {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) {F : Y → ℝ} (hF : Continuous F) :
      IsCompactPath fun t y => F y * ‖U t y‖ :=
    hU.isCompactPath.of_eq_zero ((hF.comp continuous_snd).mul hU.1.continuous.norm)
      fun t y h0 => by rw [h0, norm_zero, mul_zero]
  have hG {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
      IsCompactPath fun t y => (1 + ‖V y‖ + ‖V₀ y‖) * ‖U t y‖ :=
    hc hU ((continuous_const.add hV.norm).add hx.contMDiff.continuous.norm)
  have key {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
      pathMean e (fun t y => (1 + ‖V y‖ + ‖V₀ y‖) * ‖U t y‖) ≤
        κ * pathMean e (pathHessian he u 1 (fun _ => A) (fun _ => φ) U) + 2 * M * pathMean e U ∧
      pathMean e (fun t y => shiftTerm (direction he u y) (V₀ y) (U t y)) ≤
        κ * pathMean e (pathHessian he u 1 (fun _ => A) (fun _ => φ) U) + M * pathMean e U ∧
      M * (a * (pathMean e (fun t y => (1 : ℝ) • slowValue (v y) (m y) (direction he u y)
        (shiftTerm (direction he u y) (V₀ y) (U t y))) +
          b⁻¹ * pathMean e fun t y => shiftTerm (direction he u y) (V₀ y) (U t y))) ≤
            κ * (pathMean e U + pathMean e (pathHessian he u 1 (fun _ => A) (fun _ => φ) U)) := by
    have h1 := h.pathMean_shiftTerm_le hu hu0 (hv.comp continuous_snd) (fun _ => hv1) hV₀' hV₀
      ⟨U, hU⟩
    rw [h12, h11] at h1
    have h2 : pathFour e U ^ 2 ≤ a * (b ^ 4 * pathMean e U * (pathMean e U +
        pathMean e (pathHessian he u 1 (fun _ => A) (fun _ => φ) U)) +
          pathMean e (pathHessian he u 1 (fun _ => A) (fun _ => φ) U) ^ 2) :=
      hb4 ▸ h.pathFour_sq_le U hU
    refine ⟨?_, product_le ha hb (pathMean_nonneg _) (pathMean_nonneg _) h2 hκ h6' hκ1
      (pathMean_nonneg _) h1.1, slow_le ha hb (pathMean_nonneg _) (pathMean_nonneg _) h2 hκ h6'
        (Real.sqrt_nonneg _) (h.pathFour_fastVariation_le U hU) h1.1 h1.2⟩
    have h3 {F : Y → SpinorPair} (hF : Continuous F)
        (hFs : ∀ s, windowFour e (fun _ => F) s ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ)) :
        pathMean e (fun t y => ‖F y‖ * ‖U t y‖) ≤ a / b ^ 2 * pathFour e U := by
      have h4 := hU.isCompactPath.pathMean_le_of_windowFour_le he (f := fun _ => F)
        (h := fun t y => ‖F y‖ * ‖U t y‖) (hF.comp continuous_snd) zero_le_one hFs
          fun t y => by simp
      rwa [one_mul, h12] at h4
    have h4 := (hc hU hV.norm).pathMean_add_le he (hc hU hx.contMDiff.continuous.norm)
    have h5 := product_le ha hb (pathMean_nonneg _) (pathMean_nonneg _) h2 hκ h6' hκ1
      (pathMean_nonneg _) (h4.trans ((add_le_add (h3 hV hVs) (h3 hx.contMDiff.continuous
        fun s => (hV₀ s).1)).trans (by
          have h6 : 0 ≤ a / b ^ 2 * pathFour e U := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
          linarith)))
    have h6 : pathMean e (fun t y => 1 * ‖U t y‖) = pathMean e U := by simp [pathMean]
    have h7 := (hc hU continuous_const (F := fun _ => 1)).pathMean_add_le he
      ((hc hU hV.norm).add (hc hU hx.contMDiff.continuous.norm))
    have h8 := le_mul_of_one_le_left (pathMean_nonneg (e := e) U) hM
    simp only [← add_mul, ← add_assoc] at h5 h7
    linarith
  have hz₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (z.1 p.2) := by
    simpa only [← hz1] using contMDiff_sub_two_mul_star_fst (A := fun _ => A)
      (V := fun _ y => V₀ y + W y) hA₁ ((hx.contMDiff.add hW).comp contMDiff_snd)
  have hz₂ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => z.2 p.2 := by
    simpa only [← hz2] using contMDiff_add_snd (φ := fun _ => φ) (V := fun _ y => V₀ y + W y) hφ₁
      ((hx.contMDiff.add hW).comp contMDiff_snd)
  have hx₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (x₀.1 p.2) := by
    simpa only [← hx.form_eq] using contMDiff_sub_two_mul_star_fst (A := fun _ => A)
      (V := fun _ => V₀) hA₁ (hx.contMDiff.comp contMDiff_snd)
  have hx₂ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => x₀.2 p.2 := by
    simpa only [← hx.spinor_eq] using contMDiff_add_snd (φ := fun _ => φ) (V := fun _ => V₀) hφ₁
      (hx.contMDiff.comp contMDiff_snd)
  suffices hs : IsSmallTermWith ε (6 * C₁ * M) R (fibreMul volume 2 (.const ℝ β))
      (fibreMul volume 2 (.const ℝ (γ - β))) by
    rw [show fibreMul volume 2 (.const ℝ β) = β.compLpL 2 volume from
      ContinuousLinearMap.ext fun f => fibreMul_const β f,
      show fibreMul volume 2 (.const ℝ (γ - β)) = (γ - β).compLpL 2 volume from
        ContinuousLinearMap.ext fun f => fibreMul_const (γ - β) f] at hs
    have h1 : 768 * C₁ ^ 2 * a ^ 3 / ε = 6 * C₁ * M := by
      rw [← hκε]
      simp only [M]
      field_simp
      ring
    rwa [h1]
  refine isSmallTermWith_of_forall hu hu0 hA₁ hφ₁ hz₁ hz₂ hι hβ (by
    convert hγ using 1
    exact BoundedContinuousFunction.ext fun _ => add_sub_cancel β γ) (by
      linarith [one_le_mul_of_one_le_of_one_le hC₁ hM]) fun U hU => ⟨?_, fun U' hU' => ?_⟩
  · refine ((hG hU).pathMean_le_mul he (by positivity) (e2 (.inl rfl) U)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (key hU).1 (by positivity : 0 ≤ 3 * C₁)
    have h2 := pathMean_nonneg (e := e) (pathHessian he u 1 (fun _ => A) (fun _ => φ) U)
    have h3 := mul_le_mul_of_nonneg_right hκε.le h2
    have h4 : 0 ≤ C₁ * κ * pathMean e (pathHessian he u 1 (fun _ => A) (fun _ => φ) U) := by
      positivity
    linarith
  · let L s := pathHessian he u s (fun _ => A) fun _ => φ
    let Lx := pathHessian he u 1 (fun _ y => imQ (x₀.1 y)) fun _ => x₀.2
    let Lz s := pathHessian he u s (fun _ y => imQ (z.1 y)) fun _ => z.2
    let F t y := shiftTerm (direction he u y) (V₀ y) (U t y)
    have hL {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) (s : ℝ) : IsTestField univ (L s U) :=
      hU.pathHessian (he := he) hu hu0 hA₁ hφ₁ s
    have hLx : IsTestField univ (Lx U) := hU.pathHessian (he := he) hu hu0 hx₁ hx₂ 1
    have hLz {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) (s : ℝ) :
        IsTestField univ (Lz s U) := hU.pathHessian (he := he) hu hu0 hz₁ hz₂ s
    have hF' : F = fun t y => Lx U t y - L 1 U t y :=
      funext₂ fun t y => (sub_eq_iff_eq_add'.2 (e1 U t y)).symm
    have hF : IsTestField univ F := hF' ▸
      ((⟨_, hLx⟩ : testFields Y) - (⟨_, hL hU 1⟩ : testFields Y)).2
    have h1 : ∫ p : ℝ × Y, ⟪Lz 1 U p.1 p.2 - L 1 U p.1 p.2, U' p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) = ∫ p : ℝ × Y, ⟪F p.1 p.2, U' p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) + ∫ p : ℝ × Y, ⟪Lz 1 U p.1 p.2 - Lx U p.1 p.2, U' p.1 p.2⟫
            ∂(volume.prod (frameVolume e)) := by
      rw [← integral_add (hF.isCompactPath.integrable_inner he hU'.isCompactPath)
        (((hLz hU 1).isCompactPath.sub hLx.isCompactPath).integrable_inner he hU'.isCompactPath)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [hF', ← inner_add_left]
      congr 1
      abel
    have h2 := h.abs_inner_le F U' hF hU'
    rw [h14] at h2
    have h3 := abs_integral_inner_gaugeField_le (he := he) hu hu0
      (hx₁.comp (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id))
      (hx₂.comp (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)) hξ
        (fun y => (hξs y).trans_eq h14) hU hU'
    have h4 : ∫ p : ℝ × Y, ‖U p.1 p.2‖ * ‖Lz (-1) U' p.1 p.2‖ ∂(volume.prod (frameVolume e)) ≤
        pathMean e U * pathMean e (L (-1) U') +
          3 * C₁ * (pathMean e (fun t y => (1 + ‖V y‖ + ‖V₀ y‖) * ‖U t y‖) * pathMean e U') := by
      have i1 := hU.isCompactPath.integrable_norm_mul_norm he (hL hU' (-1)).isCompactPath
      have i2 := ((hG hU).integrable_norm_mul_norm he hU'.isCompactPath).const_mul (3 * C₁)
      refine (integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) (i1.add i2)
        (ae_of_all _ fun p => ?_)).trans (((integral_add i1 i2).trans (congrArg _
          (integral_const_mul _ _))).trans_le (add_le_add
            (hU.isCompactPath.integral_norm_mul_norm_le he (hL hU' (-1)).isCompactPath)
              (mul_le_mul_of_nonneg_left ((hG hU).integral_norm_mul_norm_le he hU'.isCompactPath)
                (by positivity))))
      have e3 := norm_le_norm_add_norm_sub' (Lz (-1) U' p.1 p.2) (L (-1) U' p.1 p.2)
      refine (mul_le_mul_of_nonneg_left (e3.trans (add_le_add_right (e2 (.inr rfl) U' p.1 p.2) _))
        (norm_nonneg _)).trans_eq ?_
      simp only [Pi.add_apply, norm_mul, norm_norm]
      ring
    have h5 : ∫ p : ℝ × Y, ‖Lx U p.1 p.2‖ * ‖U' p.1 p.2‖ ∂(volume.prod (frameVolume e)) ≤
        (pathMean e (L 1 U) + pathMean e F) * pathMean e U' := by
      refine (hLx.isCompactPath.integral_norm_mul_norm_le he hU'.isCompactPath).trans ?_
      gcongr
      · exact pathMean_nonneg _
      · rw [show Lx U = fun t y => L 1 U t y + F t y from funext₂ fun t y => e1 U t y]
        exact (hL hU 1).isCompactPath.pathMean_add_le he hF.isCompactPath
    change _ * |∫ p : ℝ × Y, ⟪Lz 1 U p.1 p.2 - L 1 U p.1 p.2, U' p.1 p.2⟫
      ∂(volume.prod (frameVolume e))| ≤ _
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans
      ((phase_le hb0 hκ hC₁ hκC hM hMb (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _)
        (pathMean_nonneg _) ?_ (h3.trans (mul_le_mul_of_nonneg_left ((add_le_add h4 h5).trans_eq
          ?_) (by positivity))) (key hU).1 (key hU).2.1).trans
        (mul_le_mul_of_nonneg_right hκε.le ?_))
    · refine (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hM)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (key hU).2.2 (pathMean_nonneg _)
    · ring
    · exact mul_nonneg (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))
        (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))

/-- **Small phases are small terms.** -/
theorem exists_isSmallTerm_phase (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {v m : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]} {V V₀ W : Y → SpinorPair}
      {x₀ : MonopoleFloer.Field Y} {ξ : Y → ℝ} {H : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {R : PathOperator H} {β γ : H →L[ℝ] H}, ρ₀ ≤ ρ → Continuous v → (∀ y, v y ⬝ᵥ v y = 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsUniformlyOnto he u (fun _ => v) (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => A)
        (fun _ => φ) →
      IsNearbyEnd e (1 / 64) ρ A φ V₀ x₀ →
      IsSlowlySmall he u (fun _ => v) (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => V₀) →
      Continuous V → (∀ s, windowFour e (fun _ => V) s ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ → (∀ y, |ξ y| ≤ ρ ^ (-1 / 4 : ℝ)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W → (∀ y, ‖W y‖ ≤ C * (1 + ‖V y‖ + ‖V₀ y‖)) →
      let z := gaugeField he u (fun y => exp (ξ y * I)) x₀
      (∀ y, A y - 2 * star (V₀ y + W y).fst = imQ (z.1 y)) → (∀ y, φ y + (V₀ y + W y).snd = z.2 y) →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A) (fun _ => φ) →
      IsPairOperator he u ι R (.const ℝ γ) (fun _ y => imQ (z.1 y)) (fun _ => z.2) →
      IsSmallTerm ε R (β.compLpL 2 volume) ((γ - β).compLpL 2 volume) := by
  obtain ⟨Λ, -, h⟩ := exists_isSmallTermWith_phase (he := he) hu hu0 C
  obtain ⟨ρ₀, h⟩ := h (min ε 1) ⟨by positivity, min_le_right _ _⟩
  refine ⟨ρ₀, ?_⟩
  intro ρ v m A φ V V₀ W x₀ ξ H _ _ _ ι R β γ hρ hv hv1 hA hφ h1 hx hV₀ hV hVs hξ hξs hW hWs z hz1
    hz2 hι hβ hγ
  exact .mono ⟨_, h hρ hv hv1 hA hφ h1 hx hV₀ hV hVs hξ hξs hW hWs hz1 hz2 hι hβ hγ⟩
    (min_le_left _ _)

end SeibergWitten.VortexSurface
