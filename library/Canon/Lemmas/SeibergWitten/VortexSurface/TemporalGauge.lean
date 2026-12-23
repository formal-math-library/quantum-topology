/-
The linearised Seiberg-Witten equations at solutions in temporal gauge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.SeibergWitten.VortexSurface.Columns
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnVariation

/-!
# Variations of solutions in temporal gauge

A connection and a spinor on the product of the line with a three-manifold are carried to a path of
pairs by a gauge transformation with values in the circle. It carries variations to variations, and
the linearised Seiberg-Witten equations to those at the path.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_gaugePair`: the linearised equations at the path.
* `SeibergWitten.VortexSurface.exists_temporalEquiv`: all variations of the path.
* `SeibergWitten.VortexSurface.IsTestField.exists_temporal`: a variation of the path.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Gauge transformations have phases that are differentiable at a given point. -/
private theorem exists_phase_mdifferentiableAt {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (x : Y) :
    ∃ ζ : Y → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) ζ x ∧ ∀ y, exp (ζ y * I) = g y := by
  have h0 (y : Y) : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
  have h1 {z : ℂ} (hz : ‖z‖ = 1) : exp (arg z * I) = z := by
    simpa [hz] using norm_mul_exp_arg_mul_I z
  refine ⟨fun y => (log ((g x)⁻¹ * g y)).im + arg (g x), ?_, fun y => ?_⟩
  · have h2 : DifferentiableAt ℝ (fun z : ℂ => (log ((g x)⁻¹ * z)).im + arg (g x)) (g x) := by
      have h3 : DifferentiableAt ℂ (fun z : ℂ => log ((g x)⁻¹ * z)) (g x) :=
        (differentiableAt_id.const_mul _).clog (by simp [h0 x])
      exact (imCLM.differentiableAt.comp (g x) (h3.restrictScalars ℝ)).add_const _
    exact h2.comp_mdifferentiableAt (hg.1.mdifferentiableAt (by simp))
  · simp only [log_im, ofReal_add, add_mul, exp_add]
    rw [h1 (by simp [hg.2]), h1 (hg.2 x), mul_comm, mul_inv_cancel_left₀ (h0 x)]

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

/-- Paths of pairs are in temporal gauge. -/
theorem gaugeField_imPart_imQ (x : MonopoleFloer.Field Y) : gaugeField he u
    (fun _ => exp ((0 : ℝ) * I)) (fun y => imPart (imQ (x.1 y)), x.2) = x := by
  simp only [ofReal_zero, zero_mul, exp_zero]
  refine (gaugeField_one _).trans (Prod.ext (funext fun y => ?_) rfl)
  exact funext fun k => by fin_cases k <;> rfl

/-- The variation `X` with its spinor multiplied by the complex number `c`. -/
def gaugePair (n : Fin 3 → ℝ) (c : ℂ) : SpinorPair →ₗ[ℝ] SpinorPair where
  toFun X := WithLp.toLp 2 (X.fst, spinorSMul n c X.snd)
  map_add' X X' := WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [spinorSMul, add_mul]))
  map_smul' a X := WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [spinorSMul]))

include hu0 in
theorem norm_gaugePair (y : Y) {c : ℂ} (hc : ‖c‖ = 1) (X : SpinorPair) :
    ‖gaugePair (direction he u y) c X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (_ + · ^ 2) (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) hc _)

include hu hu0

/-- Gauge transformations carry test fields to test fields. -/
theorem IsTestField.gaugePair {c : ℝ × Y → ℂ} {Ω : Set (ℝ × Y)} {V : ℝ → Y → SpinorPair}
    (hV : IsTestField Ω V) (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ c)
    (hc1 : ∀ p, ‖c p‖ = 1) :
    IsTestField Ω fun t y => gaugePair (direction he u y) (c (t, y)) (V t y) := by
  have h0 : Function.support (fun p : ℝ × Y => VortexSurface.gaugePair (direction he u p.2)
      (c (p.1, p.2)) (V p.1 p.2)) = Function.support fun p : ℝ × Y => V p.1 p.2 := by
    ext p
    rw [Function.mem_support, Function.mem_support, ← norm_ne_zero_iff,
      norm_gaugePair hu0 p.2 (hc1 _), norm_ne_zero_iff]
  refine ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
    (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1).prodMk_space
      (contDiff_spinorSMul.comp_contMDiff (((contMDiff_direction he u hu hu0).comp
        contMDiff_snd).prodMk_space (hc.prodMk_space
          ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1))))), ?_, ?_⟩
  · rw [HasCompactSupport, tsupport, h0]
    exact hV.2.1
  · rw [tsupport, h0]
    exact hV.2.2

/-- The linearised equations at a path of pairs in temporal gauge. -/
theorem pathHessian_gaugePair {A φ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, z t = gaugeField he u g (gaugeField he u
      (fun y => exp (θ t y * I)) (fun y => imPart (A t y), φ t))) {V : ℝ → Y → SpinorPair}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (s t : ℝ) (y : Y) :
    pathHessian he u s (fun t y => imQ ((z t).1 y)) (fun t => (z t).2)
        (fun t y => gaugePair (direction he u y) (exp (θ t y * I) * g y) (V t y)) t y =
      gaugePair (direction he u y) (exp (θ t y * I) * g y) (pathHessian he u s A φ V t y) := by
  obtain ⟨ζ, hζ, hζg⟩ := exists_phase_mdifferentiableAt hg y
  have hθt : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => θ p.1 p.2 + ζ p.2)
      (t, y) := (hθ.mdifferentiableAt (by simp)).add (hζ.comp (t, y) mdifferentiableAt_snd)
  have h1 := pathHessian_gauge (he := he) (A := A) (φ := φ) (V := V) (s := s) (t := t) (y := y)
    (θ := fun t y => θ t y + ζ y) hu hu0 hθt (hV.mdifferentiableAt (by simp))
  have h2 (t : ℝ) (y : Y) : exp ((θ t y + ζ y : ℝ) * I) = exp (θ t y * I) * g y := by
    rw [ofReal_add, add_mul, exp_add, hζg]
  have h3 : (z t).2 y = spinorSMul (direction he u y) (exp (θ t y * I) * g y) (φ t y) := by
    rw [hz]
    exact spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) _ _ _
  have h4 : imQ ((z t).1 y) = A t y - 2 * pathGradient e (fun t y => θ t y + ζ y) t y := by
    have h5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => θ t y + ζ y) y :=
      ((IsSmoothFunctionFamily.contMDiff hθ t).mdifferentiableAt (by simp)).add hζ
    have h6 (k : Fin 3) : (z t).1 y k =
        imPart (A t y) k - 2 * frameDeriv e k (fun y => θ t y + ζ y) y := by
      have h6 : (fun y => exp (θ t y * I)) ∈ gaugeGroup Y := by
        simpa only [one_mul] using exp_mem_gaugeGroup (IsSmoothFunctionFamily.contMDiff hθ t) 1
      rw [hz, gaugeField_gaugeField hu0 hg h6]
      simp only [← h2, gaugeField, frameDeriv_expI h5, real_smul]
      rw [mul_left_comm, mul_comm I, inv_mul_cancel_left₀ (exp_ne_zero _), im_ofReal_mul, I_im,
        mul_one]
    obtain ⟨a, h7, h8⟩ : ∃ a, deriv (fun s => θ s y + ζ y) t = a ∧ (A t y).re = 2 * a :=
      ⟨_, (deriv_add_const _).trans (hθA t y), by ring⟩
    rw [pathGradient_eq, h7, funext h6, two_mul, ← two_smul ℝ]
    ext <;> simp [imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK, h8]
  simp only [h2] at h1
  rw [pathHessian, h3, h4]
  exact h1

/-- **Variations of solutions in temporal gauge**: a linear isomorphism carries the variations of
the connection with the one-form `A` and the spinor `φ` to those of the path. -/
theorem exists_temporalEquiv {A φ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, z t = gaugeField he u g (gaugeField he u
      (fun y => exp (θ t y * I)) (fun y => imPart (A t y), φ t))) :
    ∃ T : (ℝ → Y → SpinorPair) ≃ₗ[ℝ] ℝ → Y → SpinorPair,
      (∀ V t y, ‖T V t y‖ = ‖V t y‖ ∧ (T V t y).fst = (V t y).fst) ∧
      (∀ Ω V, IsTestField Ω V → IsTestField Ω (T V) ∧ IsTestField Ω (T.symm V)) ∧
      ∀ s Ω V, IsTestField Ω V → pathHessian he u s (fun t y => imQ ((z t).1 y)) (fun t => (z t).2)
        (T V) = T (pathHessian he u s A φ V) := by
  have hn (y : Y) := direction_sq_add_sq_add_sq he u (hu0 y)
  have hγ1 (t : ℝ) (y : Y) : ‖exp (θ t y * I) * g y‖ = 1 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, hg.2, one_mul]
  have hγ0 (t : ℝ) (y : Y) : exp (θ t y * I) * g y ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hγ1]; exact one_ne_zero)
  let F (γ : ℝ → Y → ℂ) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : SpinorPair :=
    WithLp.toLp 2 ((V t y).fst, spinorSMul (direction he u y) (γ t y) (V t y).snd)
  have hF {γ γ' : ℝ → Y → ℂ} (h : ∀ t y, γ' t y * γ t y = 1) (V : ℝ → Y → SpinorPair) :
      F γ (F γ' V) = V := by
    refine funext₂ fun t y => (WithLp.ofLp_injective 2) (Prod.ext rfl ?_)
    refine (spinorSMul_spinorSMul (hn y) _ _ _).trans ?_
    rw [h]
    simp [spinorSMul]
  have hF1 {γ : ℝ → Y → ℂ} (h : ∀ t y, ‖γ t y‖ = 1) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
      ‖F γ V t y‖ = ‖V t y‖ :=
    norm_gaugePair hu0 y (h t y) (V t y)
  have hFs {γ : ℝ → Y → ℂ} (h : ∀ t y, ‖γ t y‖ = 1)
      (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => γ p.1 p.2) {Ω : Set (ℝ × Y)}
      {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) : IsTestField Ω (F γ V) :=
    hV.gaugePair hu hu0 hγ fun p => h p.1 p.2
  have hγs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y =>
      exp (θ p.1 p.2 * I) * g p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => exp (p.1 * I) * p.2 :=
      ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp.mul contDiff_snd
    exact h1.comp_contMDiff (hθ.prodMk_space (hg.1.comp contMDiff_snd))
  let T : (ℝ → Y → SpinorPair) ≃ₗ[ℝ] ℝ → Y → SpinorPair :=
    { toFun := F fun t y => exp (θ t y * I) * g y
      map_add' := fun V W => funext₂ fun t y => (WithLp.ofLp_injective 2) (Prod.ext rfl (by
        simp [F, spinorSMul, add_mul]))
      map_smul' := fun c V => funext₂ fun t y => (WithLp.ofLp_injective 2) (Prod.ext rfl (by
        simp [F, spinorSMul]))
      invFun := F fun t y => (exp (θ t y * I) * g y)⁻¹
      left_inv := hF fun t y => mul_inv_cancel₀ (hγ0 t y)
      right_inv := hF fun t y => inv_mul_cancel₀ (hγ0 t y) }
  refine ⟨T, fun V t y => ⟨hF1 hγ1 V t y, rfl⟩, fun Ω V hV => ⟨hFs hγ1 hγs hV, hFs
    (fun t y => by rw [norm_inv, hγ1, inv_one]) (fun p => (contDiffAt_inv ℝ
      (hγ0 p.1 p.2)).contMDiffAt.comp p hγs.contMDiffAt) hV⟩, fun s Ω V hV => funext₂ fun t y =>
      pathHessian_gaugePair hu hu0 hθ hθA hg hz hV.1 s t y⟩

/-- **Variations of solutions in temporal gauge** are carried to variations of the connection with
the one-form `A` and the spinor `φ`. -/
theorem _root_.SeibergWitten.VortexSurface.IsTestField.exists_temporal {A φ : ℝ → Y → ℍ[ℝ]}
    {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, z t = gaugeField he u g (gaugeField he u
      (fun y => exp (θ t y * I)) (fun y => imPart (A t y), φ t))) {Ω : Set (ℝ × Y)}
    {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) :
    ∃ W : ℝ → Y → SpinorPair, IsTestField Ω W ∧
      (∀ t y, ‖W t y‖ = ‖V t y‖ ∧ (W t y).fst = (V t y).fst) ∧
      ∀ s t y, ‖pathHessian he u s A φ W t y‖ =
        ‖pathHessian he u s (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V t y‖ := by
  obtain ⟨T, h1, h2, h3⟩ := exists_temporalEquiv (he := he) hu hu0 hθ hθA hg hz
  obtain ⟨W, rfl⟩ := T.surjective V
  have hW : IsTestField Ω W := by simpa using (h2 Ω _ hV).2
  exact ⟨W, hW, fun t y => ⟨(h1 W t y).1.symm, (h1 W t y).2.symm⟩, fun s t y => by
    rw [h3 s Ω W hW, (h1 _ t y).1]⟩

end SeibergWitten.VortexSurface
