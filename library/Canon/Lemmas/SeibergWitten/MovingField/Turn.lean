/-
Solutions of the Seiberg-Witten equations for a large field in other linear coordinates.
-/
import Canon.Lemmas.SeibergWitten.MovingField.FieldCurvature
import Canon.Lemmas.SeibergWitten.VortexPosition.Coordinates
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Turned solutions

The Seiberg-Witten equations on `ℂ × ℂ` do not change under rotations and dilations, if the spinor
and the field turn with the coordinates. So one can assume that the field points in the direction
of the first factor at a given point.

## Main results

* `SeibergWitten.MovingField.IsSolutionOn.comp_turn`: the equations in other coordinates.
* `SeibergWitten.MovingField.firstPart_comp_turn`: the parts of the spinor, the complex structure.
* `SeibergWitten.MovingField.exists_isThickSolution_comp_turn`: the bounds.
-/

open Complex EmbeddedContact MeasureTheory SeibergWitten.ZeroLine SeibergWitten.VortexPosition
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

theorem turn_apply (a b : ℂ) (x : ℂ × ℂ) :
    turn a b x = (conj a * x.1 + b * conj x.2, conj a * x.2 - b * conj x.1) := rfl

section Pullback

variable {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {η θ : ℂ × ℂ → ℂ} {l : ℝ} {a b : ℂ} {p₀ p : ℂ × ℂ}

theorem hasFDerivAt_add_turn :
    HasFDerivAt (fun x => p₀ + l • turn a b x) (l • turn a b) p :=
  ((turn a b).hasFDerivAt.const_smul l).const_add p₀

theorem comp_turn_eq : (fun x => l • (A (p₀ + l • turn a b x)).comp (turn a b)) =
    fun x => (A (p₀ + l • turn a b x)).comp (fderiv ℝ (fun x => p₀ + l • turn a b x) x) := by
  funext x
  rw [hasFDerivAt_add_turn.fderiv, ContinuousLinearMap.comp_smul]

/-- The curvature in other coordinates. -/
theorem connectionCurvature_comp_turn (hA : DifferentiableAt ℝ A (p₀ + l • turn a b p))
    (x y : ℂ × ℂ) :
    connectionCurvature (fun x => l • (A (p₀ + l • turn a b x)).comp (turn a b)) p x y =
      l ^ 2 * connectionCurvature A (p₀ + l • turn a b p) (turn a b x) (turn a b y) := by
  rw [comp_turn_eq, connectionCurvature_comp (ψ := fun x => p₀ + l • turn a b x) hA (by fun_prop),
    hasFDerivAt_add_turn.fderiv]
  simp [connectionCurvature]
  ring

/-- The covariant derivative in other coordinates. -/
theorem covariantDeriv_comp_turn (hη : DifferentiableAt ℝ η (p₀ + l • turn a b p))
    (hθ : DifferentiableAt ℝ θ (p₀ + l • turn a b p)) (c d : ℂ) (x : ℂ × ℂ) :
    covariantDeriv (fun x => l • (A (p₀ + l • turn a b x)).comp (turn a b))
      (fun x => c * η (p₀ + l • turn a b x) + d * θ (p₀ + l • turn a b x)) p x =
      l * (c * covariantDeriv A η (p₀ + l • turn a b p) (turn a b x) +
        d * covariantDeriv A θ (p₀ + l • turn a b p) (turn a b x)) := by
  have h : HasFDerivAt (fun q => c * η q + d * θ q) _ (p₀ + l • turn a b p) :=
    (hη.hasFDerivAt.const_mul c).add (hθ.hasFDerivAt.const_mul d)
  rw [comp_turn_eq, covariantDeriv_comp (ψ := fun x => p₀ + l • turn a b x)
    (w := fun q => c * η q + d * θ q) h.differentiableAt (by fun_prop), hasFDerivAt_add_turn.fderiv,
    covariantDeriv, h.fderiv]
  simp [covariantDeriv]
  ring

end Pullback

section Equations

variable (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ)

private theorem exists_covariantDeriv_eq (η : ℂ × ℂ → ℂ) : ∃ c : Fin 4 → ℂ, ∀ x,
    covariantDeriv A η p x = x.1.re * c 0 + x.1.im * c 1 + x.2.re * c 2 + x.2.im * c 3 := by
  refine ⟨fun i => covariantDeriv A η p (axis i), fun x => ?_⟩
  have h : x = x.1.re • axis 0 + x.1.im • axis 1 + x.2.re • axis 2 + x.2.im • axis 3 := by
    ext <;> simp [axis]
  conv_lhs => rw [h]
  simp only [covariantDeriv, map_add, map_smul, real_smul, smul_eq_mul, ofReal_add, ofReal_mul]
  ring

/-- The part of the curvature that the equations determine, in other coordinates. -/
theorem connectionCurvature_turn (a b : ℂ) :
    let F := fun x y => (connectionCurvature A p x y : ℂ)
    let G := fun x y => F (turn a b x) (turn a b y)
    let P := F (1, 0) (0, 1) - F (I, 0) (0, I) + I * (F (1, 0) (0, I) + F (I, 0) (0, 1))
    let T := F (1, 0) (I, 0) + F (0, 1) (0, I)
    G (1, 0) (0, 1) - G (I, 0) (0, I) + I * (G (1, 0) (0, I) + G (I, 0) (0, 1)) =
        a ^ 2 * P + b ^ 2 * conj P - 2 * I * a * b * T ∧
      G (1, 0) (I, 0) + G (0, 1) (0, I) =
        (a * conj a - b * conj b) * T - I * (a * conj b * P - conj a * b * conj P) := by
  simp only [connectionCurvature_eq, turn_apply, Complex.ext_iff]
  simp [pow_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

end Equations

/-- **Other linear coordinates**: the equations do not change under rotations and dilations. -/
theorem IsSolutionOn.comp_turn {κ : ℝ} {U : Set (ℂ × ℂ)} (hU : IsOpen U) {s t α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (l : ℝ) (a b : ℂ) (p₀ : ℂ × ℂ)
    (h : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β) :
    let φ := fun x => p₀ + l • turn a b x
    let fst := fun (η θ : ℂ × ℂ → ℂ) x => conj a * η (φ x) + conj b * θ (φ x)
    let snd := fun (η θ : ℂ × ℂ → ℂ) x => a * θ (φ x) - b * η (φ x)
    IsSolutionOn (l ^ 2 * κ) (fun p => ‖fst s t p‖ ^ 2 - ‖snd s t p‖ ^ 2)
      (fun p => conj (fst s t p) * snd s t p) (φ ⁻¹' U) (fun x => l • (A (φ x)).comp (turn a b))
        (fst α β) (snd α β) := by
  intro φ fst snd
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ × ℂ → E} {p : ℂ × ℂ}
      (hf : ContDiffOn ℝ ∞ f U) (hp : p ∈ φ ⁻¹' U) : DifferentiableAt ℝ f (φ p) :=
    (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ × ℂ → E}
      (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun x => f (φ x)) (φ ⁻¹' U) :=
    hf.comp hφ.contDiffOn (Set.mapsTo_preimage φ U)
  have hfst {p : ℂ × ℂ} (hp : p ∈ φ ⁻¹' U) (x : ℂ × ℂ) :
      covariantDeriv (fun x => l • (A (φ x)).comp (turn a b)) (fst α β) p x =
        l * (conj a * covariantDeriv A α (φ p) (turn a b x) +
          conj b * covariantDeriv A β (φ p) (turn a b x)) :=
    covariantDeriv_comp_turn (hd h.contDiffOn_first hp) (hd h.contDiffOn_second hp) _ _ x
  have hsnd {p : ℂ × ℂ} (hp : p ∈ φ ⁻¹' U) (x : ℂ × ℂ) :
      covariantDeriv (fun x => l • (A (φ x)).comp (turn a b)) (snd α β) p x =
        l * (a * covariantDeriv A β (φ p) (turn a b x) +
          -b * covariantDeriv A α (φ p) (turn a b x)) := by
    rw [← covariantDeriv_comp_turn (hd h.contDiffOn_second hp) (hd h.contDiffOn_first hp)]
    simp only [snd, φ, neg_mul, sub_eq_add_neg]
  have hF {p : ℂ × ℂ} (hp : p ∈ φ ⁻¹' U) (x y : ℂ × ℂ) :
      connectionCurvature (fun x => l • (A (φ x)).comp (turn a b)) p x y =
        l ^ 2 * connectionCurvature A (φ p) (turn a b x) (turn a b y) :=
    connectionCurvature_comp_turn (hd h.contDiffOn_form hp) x y
  refine ⟨?_, ?_, ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact ((hc h.contDiffOn_form).clm_comp contDiffOn_const).const_smul l
  · exact (contDiffOn_const.mul (hc h.contDiffOn_first)).add
      (contDiffOn_const.mul (hc h.contDiffOn_second))
  · exact (contDiffOn_const.mul (hc h.contDiffOn_second)).sub
      (contDiffOn_const.mul (hc h.contDiffOn_first))
  · have h1 := h.dbarAlong_fst (φ p) hp
    obtain ⟨c, hc⟩ := exists_covariantDeriv_eq A (φ p) α
    obtain ⟨d, hd⟩ := exists_covariantDeriv_eq A (φ p) β
    simp only [dbarAlong, delAlong, hfst hp, hsnd hp, hc, hd, turn_apply, Complex.ext_iff] at h1 ⊢
    simp at h1 ⊢
    constructor
    · linear_combination l * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * h1.1
    · linear_combination l * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * h1.2
  · have h1 := h.dbarAlong_snd (φ p) hp
    obtain ⟨c, hc⟩ := exists_covariantDeriv_eq A (φ p) α
    obtain ⟨d, hd⟩ := exists_covariantDeriv_eq A (φ p) β
    simp only [dbarAlong, delAlong, hfst hp, hsnd hp, hc, hd, turn_apply, Complex.ext_iff] at h1 ⊢
    simp at h1 ⊢
    constructor
    · linear_combination l * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * h1.1
    · linear_combination l * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * h1.2
  · have h1 := h.curvature_eq (φ p) hp
    have h2 := congrArg conj h1
    have h3 := congrArg (fun r : ℝ => (r : ℂ)) (h.trace_eq (φ p) hp)
    have h4 := (connectionCurvature_turn A (φ p) a b).1
    simp only [hF hp, fst, snd]
    simp [← conj_mul', conj_ofNat] at h1 h2 h3 h4 ⊢
    linear_combination l ^ 2 * (h4 + a ^ 2 * h1 + b ^ 2 * h2 - 2 * I * a * b * h3)
  · have h1 := h.curvature_eq (φ p) hp
    have h2 := congrArg conj h1
    have h3 := congrArg (fun r : ℝ => (r : ℂ)) (h.trace_eq (φ p) hp)
    have h4 := (connectionCurvature_turn A (φ p) a b).2
    apply ofReal_injective
    simp only [hF hp, fst, snd]
    simp [← conj_mul', conj_ofNat] at h1 h2 h3 h4 ⊢
    linear_combination l ^ 2 * (h4 + (a * conj a - b * conj b) * h3 - I * (a * conj b * h1 -
      conj a * b * h2)) - 2 * l ^ 2 * κ * (a * conj b * (conj (α (φ p)) * β (φ p) - conj (s (φ p)) *
        t (φ p)) + conj a * b * (α (φ p) * conj (β (φ p)) - s (φ p) * conj (t (φ p)))) * I_sq

private theorem conj_mul_add_conj_mul {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    conj a * a + conj b * b = 1 := by
  rw [conj_mul', conj_mul']
  exact_mod_cast hab

private theorem norm_sq_add_norm_sq {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (u v : ℂ) :
    ‖conj a * u + conj b * v‖ ^ 2 + ‖a * v - b * u‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  apply ofReal_injective
  simp [← conj_mul']
  linear_combination (conj u * u + conj v * v) * conj_mul_add_conj_mul hab

/-- The parts of the spinor, the complex structure and the frame in the other coordinates. -/
theorem firstPart_comp_turn {l : ℝ} {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    {s t α β : ℂ × ℂ → ℂ} (p₀ x y : ℂ × ℂ) :
    let φ := fun x => p₀ + l • turn a b x
    let fst := fun (η θ : ℂ × ℂ → ℂ) x => conj a * η (φ x) + conj b * θ (φ x)
    let snd := fun (η θ : ℂ × ℂ → ℂ) x => a * θ (φ x) - b * η (φ x)
    firstPart (fst s t) (snd s t) (fst α β) (snd α β) x = firstPart s t α β (φ x) ∧
      turn a b (fieldStructure (fst s t) (snd s t) x y) = fieldStructure s t (φ x) (turn a b y) ∧
      turn a b (fieldFrame (fst s t) (snd s t) x y) = fieldFrame s t (φ x) y := by
  intro φ fst snd
  have h1 := conj_mul_add_conj_mul hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [firstPart, fst, snd, norm_sq_add_norm_sq hab]
    generalize α (φ x) = x₁, β (φ x) = x₂, s (φ x) = u, t (φ x) = v
    congr 1
    simp
    linear_combination (conj u * x₁ + conj v * x₂) * h1
  · simp only [fieldStructure, fst, snd, norm_sq_add_norm_sq hab]
    generalize s (φ x) = u, t (φ x) = v
    generalize ‖u‖ ^ 2 + ‖v‖ ^ 2 = r
    ext1
    · simp [turn_apply, ← conj_mul', conj_ofNat]
      linear_combination (I / r * (((conj u * u - conj v * v) * conj a + 2 * conj u * v * conj b) *
        y.1 + ((conj u * u - conj v * v) * b - 2 * conj u * v * a) * conj y.2)) * h1
    · simp [turn_apply, ← conj_mul', conj_ofNat]
      linear_combination (I / r * (((conj u * u - conj v * v) * conj a + 2 * conj u * v * conj b) *
        y.2 - ((conj u * u - conj v * v) * b - 2 * conj u * v * a) * conj y.1)) * h1
  · simp only [fieldFrame, fst, snd, norm_sq_add_norm_sq hab]
    generalize s (φ x) = u, t (φ x) = v
    generalize ‖u‖ ^ 2 + ‖v‖ ^ 2 = r
    simp [turn_apply]
    constructor
    · linear_combination (r⁻¹ * (conj u * y.1 + v * conj y.2)) * h1
    · linear_combination (r⁻¹ * (conj u * y.2 - v * conj y.1)) * h1

section Bounds

variable {l : ℝ} {a b : ℂ}

theorem turn_turn (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (x : ℂ × ℂ) :
    turn (conj a) (-b) (turn a b x) = x := by
  have h := conj_mul_add_conj_mul hab
  ext1
  · simp [turn_apply]
    linear_combination x.1 * h
  · simp [turn_apply]
    linear_combination x.2 * h

theorem norm_turn_le (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ‖turn a b‖ ≤ 2 := by
  have ha : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖b‖]
  have hb : ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b, sq_nonneg ‖a‖]
  have h (z w : ℂ) (x : ℂ × ℂ) (hz : ‖z‖ ≤ ‖x‖) (hw : ‖w‖ ≤ ‖x‖) :
      ‖conj a * z‖ + ‖b * w‖ ≤ 2 * ‖x‖ := by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg z, norm_nonneg w]
  refine ContinuousLinearMap.opNorm_le_bound _ two_pos.le fun x => ?_
  rw [turn_apply, Prod.norm_mk]
  refine max_le ((norm_add_le _ _).trans (h _ _ x (norm_fst_le x) ?_))
    ((norm_sub_le _ _).trans (h _ _ x (norm_snd_le x) ?_))
  · simpa using norm_snd_le x
  · simpa using norm_fst_le x

theorem abs_det_turn (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    |LinearMap.det (turn a b : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)| = 1 := by
  let e := WithLp.linearEquiv 2 ℝ (ℂ × ℂ)
  let f : WithLp 2 (ℂ × ℂ) →ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) :=
    ⟨e.symm.toLinearMap ∘ₗ (turn a b : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ e.toLinearMap, fun x => by
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
      exact congrArg Real.sqrt ((norm_sq_turn a b (e x)).trans (by rw [hab, one_mul]; rfl))⟩
  rw [← LinearMap.det_conj _ e.symm]
  exact (LinearMap.normDet_eq_abs_det f.toLinearMap).symm.trans f.normDet_eq_one

/-- The change of variables. -/
theorem integral_comp_turn (hl : 0 < l) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (p₀ : ℂ × ℂ)
    {Q : Set (ℂ × ℂ)} (hQ : MeasurableSet Q) (g : ℂ × ℂ → ℝ) :
    ∫ x in Q, g (p₀ + l • turn a b x) =
      (l ^ 4)⁻¹ * ∫ x in (fun x => p₀ + l • turn a b x) '' Q, g x := by
  have hi : Set.InjOn (fun x => p₀ + l • turn a b x) Q := fun x _ y _ hxy => by
    have h := smul_right_injective (ℂ × ℂ) hl.ne' (add_left_cancel hxy)
    rw [← turn_turn hab x, ← turn_turn hab y, h]
  have hd : |(l • turn a b).det| = l ^ 4 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, abs_mul,
      abs_det_turn hab]
    simp [abs_of_pos hl]
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hQ
    (fun x _ => hasFDerivAt_add_turn.hasFDerivWithinAt) hi]
  simp only [hd, smul_eq_mul]
  rw [integral_const_mul, inv_mul_cancel_left₀ (by positivity)]

/-- The derivatives of a function in other coordinates. -/
theorem norm_iteratedFDeriv_comp_turn_le (hl : 0 < l) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (p₀ : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (n : ℕ) (x : ℂ × ℂ) :
    ‖iteratedFDeriv ℝ n (fun x => f (p₀ + l • turn a b x)) x‖ ≤
      (2 * l) ^ n * ‖iteratedFDeriv ℝ n f (p₀ + l • turn a b x)‖ := by
  let e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.equivOfInverse (l • turn a b)
    (l⁻¹ • turn (conj a) (-b)) (fun x => by simp [turn_turn hab, hl.ne']) (fun x => by
      have h := turn_turn (a := conj a) (b := -b) (by simpa using hab) x
      simpa [hl.ne'] using h)
  have h1 := e.iteratedFDerivWithin_comp_right (fun y => f (p₀ + y)) uniqueDiffOn_univ
    (Set.mem_univ (e x)) n
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    iteratedFDeriv_comp_add_left] at h1
  refine (congrArg norm h1).trans_le
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
  rw [Finset.prod_const, Finset.card_fin, mul_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ n) (norm_nonneg _)
  refine (norm_smul_le l (turn a b)).trans ?_
  rw [Real.norm_of_nonneg hl.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_turn_le hab) hl.le

private theorem norm_iteratedFDeriv_add_mul_le {c d : ℂ} (hcd : ‖c‖ ^ 2 + ‖d‖ ^ 2 = 1)
    {η θ : ℂ × ℂ → ℂ} {p : ℂ × ℂ} {n : ℕ} (hη : ContDiffAt ℝ n η p) (hθ : ContDiffAt ℝ n θ p) :
    ‖iteratedFDeriv ℝ n (fun q => c * η q + d * θ q) p‖ ≤
      ‖iteratedFDeriv ℝ n η p‖ + ‖iteratedFDeriv ℝ n θ p‖ := by
  have hc : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c, sq_nonneg ‖d‖]
  have hd : ‖d‖ ≤ 1 := by nlinarith [norm_nonneg d, sq_nonneg ‖c‖]
  have h := fun_iteratedFDeriv_add_apply (hη.const_smul c) (hθ.const_smul d)
  rw [iteratedFDeriv_const_smul_apply' hη, iteratedFDeriv_const_smul_apply' hθ] at h
  refine (congrArg norm h).trans_le ((norm_add_le _ _).trans (add_le_add ?_ ?_)) <;>
    rw [norm_smul]
  · exact mul_le_of_le_one_left (norm_nonneg _) hc
  · exact mul_le_of_le_one_left (norm_nonneg _) hd

end Bounds

/-- **Bounded mass** in other linear coordinates. -/
theorem exists_isThickSolution_comp_turn (D : ℝ) {l : ℝ} (hl : 0 < l) : ∃ D' : ℝ, ∀ {κ : ℝ}
    {a b : ℂ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (p₀ : ℂ × ℂ),
    ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 → IsThickSolution s t α β A D κ U →
    let φ := fun x => p₀ + l • turn a b x
    let fst := fun (η θ : ℂ × ℂ → ℂ) x => conj a * η (φ x) + conj b * θ (φ x)
    let snd := fun (η θ : ℂ × ℂ → ℂ) x => a * θ (φ x) - b * η (φ x)
    IsThickSolution (fst s t) (snd s t) (fst α β) (snd α β)
      (fun x => l • (A (φ x)).comp (turn a b)) D' (l ^ 2 * κ) (φ ⁻¹' U) := by
  obtain ⟨M, hM, hM', hM₁, hM₂⟩ : ∃ M, 1 ≤ M ∧ (∀ n ≤ 3, 2 * (2 * l) ^ n ≤ M) ∧
      (l ^ 2)⁻¹ ≤ M ∧ 768 * (l ^ 4)⁻¹ ≤ M := by
    have h1 : 0 < (l ^ 2)⁻¹ := by positivity
    have h2 : 0 < (l ^ 4)⁻¹ := by positivity
    have h3 : 1 ≤ (1 + 2 * l) ^ 3 := one_le_pow₀ (by linarith)
    refine ⟨2 * (1 + 2 * l) ^ 3 + (l ^ 2)⁻¹ + 768 * (l ^ 4)⁻¹, by linarith, fun n hn => ?_,
      by linarith, by linarith⟩
    have h4 : (2 * l) ^ n ≤ (1 + 2 * l) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) (by linarith) n).trans
        (pow_le_pow_right₀ (by linarith) hn)
    linarith
  refine ⟨D * M, ?_⟩
  intro κ a b U s t α β A p₀ hab h φ fst snd
  have hU := h.isVacuumOn.isOpen
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hD : 0 ≤ D := by simpa using h.integral_defect_le ∅ isCompact_empty (Set.empty_subset U)
  have hDκ : 0 ≤ D * κ := by
    simpa using h.integral_curvature_le ∅ isCompact_empty (Set.empty_subset U)
  have hc {f : ℂ × ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (c : ℂ) :
      ContDiffOn ℝ ∞ (fun x => c * f (φ x)) (φ ⁻¹' U) :=
    contDiffOn_const.mul (hf.comp hφ.contDiffOn (Set.mapsTo_preimage φ U))
  have hs := h.isVacuumOn.contDiffOn_fst
  have ht := h.isVacuumOn.contDiffOn_snd
  refine ⟨⟨hU.preimage hφ.continuous, (hc hs _).add (hc ht _), (hc ht _).sub (hc hs _),
    fun p hp => ?_, fun p hp n hn => ?_⟩,
    IsSolutionOn.comp_turn hU l a b p₀ h.isSolutionOn, fun Q hQ hQU => ?_, fun Q hQ hQU => ?_⟩
  · simp only [fst, snd, norm_sq_add_norm_sq hab]
    exact (h.isVacuumOn.one_le (φ p) hp).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD hM) (by positivity))
  · have h1 {c d : ℂ} (hcd : ‖c‖ ^ 2 + ‖d‖ ^ 2 = 1) {η θ : ℂ × ℂ → ℂ} (hη : ContDiffOn ℝ ∞ η U)
        (hθ : ContDiffOn ℝ ∞ θ U) (hη' : ‖iteratedFDeriv ℝ n η (φ p)‖ ≤ D)
        (hθ' : ‖iteratedFDeriv ℝ n θ (φ p)‖ ≤ D) :
        ‖iteratedFDeriv ℝ n (fun x => c * η (φ x) + d * θ (φ x)) p‖ ≤ D * M := by
      have h2 {f : ℂ × ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) : ContDiffAt ℝ n f (φ p) :=
        (hf.contDiffAt (hU.mem_nhds hp)).of_le (mod_cast le_top)
      refine (norm_iteratedFDeriv_comp_turn_le hl hab p₀ (fun q => c * η q + d * θ q) n p).trans ?_
      have h3 := norm_iteratedFDeriv_add_mul_le hcd (h2 hη) (h2 hθ)
      calc _ ≤ (2 * l) ^ n * (D + D) := by gcongr; linarith
        _ = D * (2 * (2 * l) ^ n) := by ring
        _ ≤ D * M := by gcongr; exact hM' n hn
    obtain ⟨h2, h3⟩ := h.isVacuumOn.norm_iteratedFDeriv_le (φ p) hp n hn
    refine ⟨h1 (by simpa using hab) hs ht h2 h3, ?_⟩
    simpa only [snd, neg_mul, ← sub_eq_add_neg] using
      h1 (c := a) (d := -b) (by simpa using hab) ht hs h3 h2
  · have h1 := h.integral_defect_le (φ '' Q) (hQ.image hφ.continuous) (Set.image_subset_iff.2 hQU)
    have h2 := integral_comp_turn hl hab p₀ hQ.measurableSet fun q => κ * |defect s t α β q|
    calc _ = l ^ 2 * ∫ x in Q, κ * |defect s t α β (φ x)| := by
          simp only [defect, fst, snd, norm_sq_add_norm_sq hab, mul_assoc, ← integral_const_mul]
      _ ≤ l ^ 2 * ((l ^ 4)⁻¹ * D) := by rw [h2]; gcongr
      _ = D * (l ^ 2)⁻¹ := by field_simp
      _ ≤ D * M := by gcongr
  · have h1 := h.integral_curvature_le (φ '' Q) (hQ.image hφ.continuous)
      (Set.image_subset_iff.2 hQU)
    have h2 := integral_comp_turn hl hab p₀ hQ.measurableSet
      fun q => ∑ i, ∑ j, |curvature A i j q|
    have h3 (x : ℂ × ℂ) (hx : x ∈ Q) :
        ∑ i, ∑ j, |curvature (fun x => l • (A (φ x)).comp (turn a b)) i j x| ≤
          768 * l ^ 2 * ∑ i, ∑ j, |curvature A i j (φ x)| := by
      have h4 (i : Fin 4) : ‖turn a b (axis i)‖ ≤ 2 := by
        refine ((turn a b).le_of_opNorm_le (norm_turn_le hab) _).trans_eq ?_
        fin_cases i <;> simp [axis]
      have h5 (i j : Fin 4) : |curvature A i j (φ x)| ≤ ∑ i, ∑ j, |curvature A i j (φ x)| :=
        (Finset.single_le_sum (f := fun j => |curvature A i j (φ x)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum
            (f := fun i => ∑ j, |curvature A i j (φ x)|) (fun _ _ => by positivity)
              (Finset.mem_univ i))
      have h6 (i j : Fin 4) : |curvature (fun x => l • (A (φ x)).comp (turn a b)) i j x| ≤
          l ^ 2 * (12 * (∑ i, ∑ j, |curvature A i j (φ x)|) * 2 * 2) := by
        rw [curvature, connectionCurvature_comp_turn ((h.isSolutionOn.contDiffOn_form.contDiffAt
          (hU.mem_nhds (hQU hx))).differentiableAt (by simp)), abs_mul, abs_of_nonneg (sq_nonneg l)]
        refine mul_le_mul_of_nonneg_left ((abs_connectionCurvature_le h5 _ _).trans ?_)
          (sq_nonneg l)
        gcongr <;> exact h4 _
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h6 i j).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have h4 : ContinuousOn (fun q => ∑ i, ∑ j, |curvature A i j q|) U := by
      have h5 := h.isSolutionOn.contDiffOn_form.continuousOn_fderiv_of_isOpen hU (by simp)
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (((h5.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
          ((h5.clm_apply continuousOn_const).clm_apply continuousOn_const)).abs
    calc _ ≤ ∫ x in Q, 768 * l ^ 2 * ∑ i, ∑ j, |curvature A i j (φ x)| := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) ?_
            (ae_restrict_of_forall_mem hQ.measurableSet h3)
          exact ((h4.comp hφ.continuous.continuousOn hQU).const_mul _).integrableOn_compact hQ
      _ ≤ 768 * l ^ 2 * ((l ^ 4)⁻¹ * (D * κ)) := by
          rw [integral_const_mul, h2]
          gcongr
      _ = 768 * (l ^ 4)⁻¹ * (D * κ * l ^ 2) := by ring
      _ ≤ M * (D * κ * l ^ 2) := by gcongr
      _ = D * M * (l ^ 2 * κ) := by ring

end SeibergWitten.MovingField
