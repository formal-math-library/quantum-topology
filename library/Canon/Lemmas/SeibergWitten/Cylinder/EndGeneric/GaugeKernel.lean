/-
The gauge directions and the symmetry of the linearised equations on a framed manifold which need
not be compact.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.Generic.GaugeKernel
import Canon.Lemmas.SeibergWitten.GaugeGroup.Equivariance

/-!
# Gauge directions and symmetry without compactness

Differentiating the equivariance of the equations along a one-parameter group of gauge
transformations shows at the point that the linearised equations send a gauge direction to the
spinor of the residual times the function, and so vanish on it at a solution; neither compactness
nor integration enters.  The linearised operator with gauge
fixing is symmetric as soon as one of the two smooth triples has compact support, and so is the
exterior derivative on one-forms.

## Main results

* `SeibergWitten.tripleToPair_linearizationSymbol_gaugeDirectionJet_eq`: at a point, at any jet.
* `SeibergWitten.tripleToPair_linearizationSymbol_gaugeDirectionField_eq`: on fields.
* `SeibergWitten.tripleToPair_linearizationSymbol_gaugeDirectionJet`: at a point.
* `SeibergWitten.tripleToPair_linearizationSymbol_gaugeDirectionField_of_monopole`: on fields.
* `SeibergWitten.integral_inner_linearizedValue_of_hasCompactSupport`: symmetry.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)

/-- Where a curve passes through the origin, the linear part of a linear map plus a quadratic one
sends its velocity to that of the value. -/
private theorem eq_deriv_of_linear_add_quadratic {V U Z Y W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (L : V →L[ℝ] W) (π : V →L[ℝ] U) (ι : U →L[ℝ] Z) (B : U →L[ℝ] Z →L[ℝ] Y)
    (T : Y →L[ℝ] W) {P : ℝ → V} {G J : V} (hP : HasDerivAt P G 0) (h0 : P 0 = J)
    {F : ℝ → W} {D : W} (hF : HasDerivAt F D 0)
    (h : ∀ t, L (P t - J) + (1 / 2 : ℝ) • T (B (π (P t - J)) (ι (π (P t - J)))) = F t) :
    L G = D := by
  have hd := hP.sub_const J
  have hp := π.hasFDerivAt.comp_hasDerivAt 0 hd
  have hQ : HasDerivAt (fun t => T (B (π (P t - J)) (ι (π (P t - J))))) 0 0 :=
    (T.hasFDerivAt.comp_hasDerivAt 0 ((B.hasFDerivAt.comp_hasDerivAt 0 hp).clm_apply
      (ι.hasFDerivAt.comp_hasDerivAt 0 hp))).congr_deriv (by simp [h0])
  have h1 := (L.hasFDerivAt.comp_hasDerivAt 0 hd).add (hQ.const_smul (1 / 2 : ℝ))
  rw [smul_zero, add_zero] at h1
  exact h1.unique (hF.congr_of_eventuallyEq (Eventually.of_forall h))

/-- The jet transformed by the gauge transformations of the multiples of a function. -/
private def gaugeCurve (n : Fin 3 → ℝ) (dn : Fin 3 → Fin 3 → ℝ) (J : C₇ × (Fin 3 → C₇)) (k : ℝ)
    (dk : Fin 3 → ℝ) (ddk : Fin 3 → Fin 3 → ℝ) (t : ℝ) : C₇ × (Fin 3 → C₇) :=
  let w : ℍ[ℝ] := Real.cos (t * k) • (1 : ℍ[ℝ]) + Real.sin (t * k) • imQ n
  ((J.1.1 * w, J.1.2 + t • ((2 : ℝ) • dk)),
    fun j => ((t * dk j) • (J.1.1 * (w * imQ n)) +
        ((J.2 j).1 * w + Real.sin (t * k) • (J.1.1 * imQ (dn j))),
      (J.2 j).2 + t • ((2 : ℝ) • ddk j)))

/-- Its derivative is the gauge direction. -/
private theorem hasDerivAt_gaugeCurve (n : Fin 3 → ℝ) (dn : Fin 3 → Fin 3 → ℝ)
    (J : C₇ × (Fin 3 → C₇)) (k : ℝ) (dk : Fin 3 → ℝ) (ddk : Fin 3 → Fin 3 → ℝ) :
    HasDerivAt (gaugeCurve n dn J k dk ddk) (gaugeDirectionJet n dn J k dk ddk) 0 := by
  have hk : HasDerivAt (fun t : ℝ => t * k) k 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const k
  have hs : HasDerivAt (fun t : ℝ => Real.sin (t * k)) k 0 := by simpa using hk.sin
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t * k)) 0 0 := by simpa using hk.cos
  have hwd : HasDerivAt (fun t : ℝ => Real.cos (t * k) • (1 : ℍ[ℝ]) + Real.sin (t * k) • imQ n)
      (k • imQ n) 0 :=
    ((hc.smul_const (1 : ℍ[ℝ])).add (hs.smul_const (imQ n))).congr_deriv
      (by rw [zero_smul, zero_add])
  have ha : ∀ a v : Fin 3 → ℝ, HasDerivAt (fun t : ℝ => a + t • v) v 0 := fun a v =>
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a).congr_deriv (one_smul _ _)
  have hψ : ∀ ψ : ℍ[ℝ], HasDerivAt
      (fun t : ℝ => ψ * (Real.cos (t * k) • (1 : ℍ[ℝ]) + Real.sin (t * k) • imQ n))
      (k • (ψ * imQ n)) 0 := fun ψ => (hwd.const_mul ψ).congr_deriv (mul_smul_comm _ _ _)
  refine ((hψ J.1.1).prodMk (ha J.1.2 ((2 : ℝ) • dk))).prodMk (hasDerivAt_pi.2 fun j => ?_)
  refine HasDerivAt.prodMk ?_ (ha (J.2 j).2 ((2 : ℝ) • ddk j))
  refine ((((hasDerivAt_id (0 : ℝ)).mul_const (dk j)).smul
    ((hwd.mul_const (imQ n)).const_mul J.1.1)).add
      ((hψ (J.2 j).1).add (hs.smul_const (J.1.1 * imQ (dn j))))).congr_deriv ?_
  simp [smul_add]

/-- Along the transformed jets the spinor of the residual is turned. -/
private theorem seibergWittenAt_gaugeCurve (hu : ∀ y, u y ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {x : M} {dn : Fin 3 → Fin 3 → ℝ}
    (hdn : ∀ j, frameDeriv e j (fun y => imQ (direction he u y)) x = imQ (dn j))
    (J : C₇ × (Fin 3 → C₇)) (k : ℝ) (dk : Fin 3 → ℝ) (ddk : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j, ddk i j - ddk j i = ∑ l, structureFunction he i j l x * dk l) (t : ℝ) :
    seibergWittenAt he u η x (gaugeCurve (direction he u x) dn J k dk ddk t) =
      ((seibergWittenAt he u η x J).1 *
          (Real.cos (t * k) • (1 : ℍ[ℝ]) + Real.sin (t * k) • imQ (direction he u x)),
        (seibergWittenAt he u η x J).2) := by
  set n := direction he u x with hn
  have hNN : imQ n * imQ n = -1 := imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu x))
  set z : ℂ := ⟨Real.cos (t * k), -Real.sin (t * k)⟩ with hz
  have hcoe : ∀ r : ℝ, (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := fun r => by
    rw [← mul_one (r : ℍ[ℝ]), Quaternion.coe_mul_eq_smul]
  have hzi : z.im = -Real.sin (t * k) := rfl
  have hzr : z.re = Real.cos (t * k) := rfl
  have hzq : ∀ ψ, spinorSMul n z ψ =
      ψ * (Real.cos (t * k) • (1 : ℍ[ℝ]) + Real.sin (t * k) • imQ n) := fun ψ => by
    simp only [spinorSMul, hzi, hzr, neg_smul, sub_neg_eq_add, hcoe]
  have hθ : ∀ θ : ℝ, spinorSMul n (-Complex.I * θ * z) J.1.1 = θ •
      (J.1.1 * ((Real.cos (t * k) • (1 : ℍ[ℝ]) + Real.sin (t * k) • imQ n) * imQ n)) := fun θ => by
    have h1 : (-Complex.I * (θ : ℂ) * z).re = -(θ * Real.sin (t * k)) := by simp [hz]
    have h2 : (-Complex.I * (θ : ℂ) * z).im = -(θ * Real.cos (t * k)) := by simp [hz]
    rw [spinorSMul, h1, h2, hcoe]
    simp only [add_mul, smul_mul_assoc, one_mul, hNN, mul_one, mul_add, mul_sub, mul_smul_comm,
      mul_neg]
    module
  have h := seibergWittenAt_gaugeJet he u hu η x z
    (by simp [hz, Real.cos_sq_add_sin_sq]) (t • dk) (fun j => t • ddk j)
    (fun i j => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, hsym i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring)
    J.1.1 J.1.2 (fun j => (J.2 j).1) fun j => (J.2 j).2
  refine Eq.trans (congrArg _ ?_) (h.trans (Prod.ext (hzq _) rfl))
  simp only [gaugeCurve, ← hn, hzq, hθ, hdn, Pi.smul_apply, smul_eq_mul, hzi, neg_smul,
    sub_neg_eq_add, smul_comm t (2 : ℝ)]

/-- **The gauge directions go to the spinor of the residual**, on jets at a point. -/
theorem tripleToPair_linearizationSymbol_gaugeDirectionJet_eq (hu : ∀ y, u y ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {x : M} {dn : Fin 3 → Fin 3 → ℝ}
    (hdn : ∀ j, frameDeriv e j (fun y => imQ (direction he u y)) x = imQ (dn j))
    (J : C₇ × (Fin 3 → C₇)) (k : ℝ) (dk : Fin 3 → ℝ) (ddk : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j, ddk i j - ddk j i = ∑ l, structureFunction he i j l x * dk l) :
    tripleToPair (linearizationSymbol he u x J.1.1 J.1.2
      (pairJetToTriple (gaugeDirectionJet (direction he u x) dn J k dk ddk))) =
        (k • ((seibergWittenAt he u η x J).1 * imQ (direction he u x)), 0) := by
  set r := (seibergWittenAt he u η x J).1
  set m := imQ (direction he u x)
  have hk : HasDerivAt (fun t : ℝ => t * k) k 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const k
  have hF : HasDerivAt (fun t : ℝ =>
      ((r * (Real.cos (t * k) • (1 : ℍ[ℝ]) + Real.sin (t * k) • m) - r, 0) : C₇))
      (k • (r * m), 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    refine ((((hk.cos).smul_const (1 : ℍ[ℝ])).add ((hk.sin).smul_const m)).const_mul r
      |>.sub_const r).congr_deriv ?_
    simp
  have h := eq_deriv_of_linear_add_quadratic
    (tripleToPair ∘L
      ((linearizationAt he u x J.1.1 J.1.2).toContinuousLinearMap ∘L pairJetToTriple))
    (ContinuousLinearMap.fst ℝ C₇ (Fin 3 → C₇)) pairToTriple
    (linearizationCross (direction he u x)) tripleToPair (J := J)
    (hasDerivAt_gaugeCurve (direction he u x) dn J k dk ddk) (by simp [gaugeCurve]) hF fun t => by
      have h := seibergWittenAt_add he u η x J
        (gaugeCurve (direction he u x) dn J k dk ddk t - J)
      rw [add_sub_cancel, seibergWittenAt_gaugeCurve he hu hdn J k dk ddk hsym] at h
      refine (eq_sub_of_add_eq' ((add_assoc _ _ _).symm.trans h.symm)).trans ?_
      exact Prod.ext rfl (sub_self _)
  exact h

/-- **The gauge directions are killed at a solution**, on jets at a point. -/
theorem tripleToPair_linearizationSymbol_gaugeDirectionJet (hu : ∀ y, u y ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {x : M} {dn : Fin 3 → Fin 3 → ℝ}
    (hdn : ∀ j, frameDeriv e j (fun y => imQ (direction he u y)) x = imQ (dn j))
    {J : C₇ × (Fin 3 → C₇)} (hJ : seibergWittenAt he u η x J = 0) (k : ℝ) (dk : Fin 3 → ℝ)
    (ddk : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j, ddk i j - ddk j i = ∑ l, structureFunction he i j l x * dk l) :
    tripleToPair (linearizationSymbol he u x J.1.1 J.1.2
      (pairJetToTriple (gaugeDirectionJet (direction he u x) dn J k dk ddk))) = 0 := by
  rw [tripleToPair_linearizationSymbol_gaugeDirectionJet_eq he hu hdn J k dk ddk hsym (η := η), hJ]
  simp

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

include hu in
/-- **The gauge directions go to the spinor of the residual**, compact or not. -/
theorem tripleToPair_linearizationSymbol_gaugeDirectionField_eq [FiniteDimensional ℝ E]
    [BoundarylessManifold I M]
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (x : M) {k : M → ℝ} (hk : ContMDiff I 𝓘(ℝ) ∞ k) :
    tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (gaugeDirectionField he u f k x,
        fun i => frameDeriv e i (gaugeDirectionField he u f k) x))) =
      (k x • ((seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)).1 *
        imQ (direction he u x)), 0) := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  rw [(gaugeDirectionField_jet he hdir (hf.of_le (by simp)) hk).2 x]
  refine tripleToPair_linearizationSymbol_gaugeDirectionJet_eq he hu.2
    (fun j => frameDeriv_imQ_direction_of_contMDiff he (hdir.of_le (by simp)) j x)
    (f x, fun i => frameDeriv e i f x) _ _ _ fun i j => ?_
  simpa using frameDeriv_frameDeriv_sub he i j hk x

include hu in
/-- **The gauge directions are killed at a monopole**, compact or not. -/
theorem tripleToPair_linearizationSymbol_gaugeDirectionField_of_monopole [FiniteDimensional ℝ E]
    [BoundarylessManifold I M]
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) {x : M}
    (hf0 : seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    {k : M → ℝ} (hk : ContMDiff I 𝓘(ℝ) ∞ k) :
    tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (gaugeDirectionField he u f k x,
        fun i => frameDeriv e i (gaugeDirectionField he u f k) x))) = 0 := by
  rw [tripleToPair_linearizationSymbol_gaugeDirectionField_eq he hu hf x hk (η := η), hf0]
  simp

section Integral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- A sum of divergences of continuously differentiable functions with compact support has
integral zero. -/
theorem integral_sum_frameDeriv_add_frameDivergence_mul {W : Fin 3 → M → ℝ}
    (hW : ∀ i, ContMDiff I 𝓘(ℝ) 1 (W i)) (hs : ∀ i, HasCompactSupport (W i)) :
    ∫ x, ∑ i, (frameDeriv e i (W i) x + frameDivergence he i x * W i x) ∂frameVolume e = 0 := by
  simp only [← smul_eq_mul]
  rw [integral_finsetSum _ fun i _ =>
    integrable_frameDeriv_add_frameDivergence_smul he i (hW i) (hs i)]
  exact Finset.sum_eq_zero fun i _ =>
    integral_frameDeriv_add_frameDivergence_smul he i (hW i) (hs i)

/-- **The exterior derivative of one-forms is symmetric** when one of them has compact support. -/
theorem integral_sum_mul_frameCurl_of_hasCompactSupport {b c : M → Fin 3 → ℝ}
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
    (hs : HasCompactSupport c) :
    ∫ x, ∑ k, b x k * frameCurl he (fun i y => c y i) k x ∂frameVolume e =
      ∫ x, ∑ k, c x k * frameCurl he (fun i y => b y i) k x ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hbl : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => b y l := fun l => contMDiff_pi_space.1 hb l
  have hcl : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => c y l := fun l => contMDiff_pi_space.1 hc l
  have hsl : ∀ l, HasCompactSupport fun y => c y l := fun l =>
    hs.comp_left (g := fun v : Fin 3 → ℝ => v l) rfl
  have hW : ∀ i : Fin 3, ContMDiff I 𝓘(ℝ) 1
      fun y => c y (i + 1) * b y (i + 2) - c y (i + 2) * b y (i + 1) := fun i =>
    ((((hcl _).mul (hbl _)).sub ((hcl _).mul (hbl _))).of_le (by simp))
  have hWs : ∀ i : Fin 3, HasCompactSupport
      fun y => c y (i + 1) * b y (i + 2) - c y (i + 2) * b y (i + 1) := fun i =>
    (hsl _).mul_right.sub (hsl _).mul_right
  have hcc : Continuous fun x k => frameCurl he (fun i y => c y i) k x :=
    (Manifold.FrameHodge.contMDiff_frameCurl_pi he hc).continuous
  have hbc : Continuous fun x k => frameCurl he (fun i y => b y i) k x :=
    (Manifold.FrameHodge.contMDiff_frameCurl_pi he hb).continuous
  have hcs : HasCompactSupport fun x k => frameCurl he (fun i y => c y i) k x :=
    hs.mono' fun x hx => by
      by_contra hn
      refine hx (funext fun k => ?_)
      have h0 := notMem_tsupport_iff_eventuallyEq.1 hn
      show frameCurl he (fun i y => c y i) k x = 0
      rw [frameCurl_congr he (μ' := fun _ _ => 0) (fun l => h0.mono fun y hy => by simp [hy]) k]
      simp [frameCurl, Manifold.FrameHodge.frameDeriv_constant]
  have i1 : Integrable (fun x => ∑ k, b x k * frameCurl he (fun i y => c y i) k x)
      (frameVolume e) := integrable_finsetSum _ fun k _ =>
    (((continuous_apply k).comp hb.continuous).mul
      ((continuous_apply k).comp hcc)).integrable_of_hasCompactSupport
        ((hcs.comp_left (g := fun v : Fin 3 → ℝ => v k) rfl).mul_left)
  have i2 : Integrable (fun x => ∑ k, c x k * frameCurl he (fun i y => b y i) k x)
      (frameVolume e) := integrable_finsetSum _ fun k _ =>
    (((continuous_apply k).comp hc.continuous).mul
      ((continuous_apply k).comp hbc)).integrable_of_hasCompactSupport (hsl k).mul_right
  rw [← sub_eq_zero, ← integral_sub i1 i2,
    ← integral_sum_frameDeriv_add_frameDivergence_mul he hW hWs]
  exact integral_congr_ae (ae_of_all _ fun x => sum_mul_frameCurl_sub he
    (fun l => (hbl l).mdifferentiableAt (by simp)) fun l => (hcl l).mdifferentiableAt (by simp))

include hu in
/-- **The linearised operator is symmetric** on smooth triples one of which has compact support. -/
theorem integral_inner_linearizedValue_of_hasCompactSupport {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) {b c : M → V₈} (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b)
    (hc : ContMDiff I 𝓘(ℝ, V₈) ∞ c) (hs : HasCompactSupport c) :
    ∫ x, ⟪tripleEquiv (linearizedValue he u f b x), tripleEquiv (c x)⟫ ∂frameVolume e =
      ∫ x, ⟪tripleEquiv (b x), tripleEquiv (linearizedValue he u f c x)⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set B : Fin 3 → V₈ →L[ℝ] V₈ →L[ℝ] ℝ := fun i =>
    (innerSL ℝ).bilinearComp (doubleFunction ∘L frameClifford i ∘L doubleFunction ∘L
      (tripleEquiv : V₈ →L[ℝ] TripleSpace)) (tripleEquiv : V₈ →L[ℝ] TripleSpace) with hB
  have hW : ∀ i, ContMDiff I 𝓘(ℝ) 1 fun y => B i (b y) (c y) := fun i =>
    (contMDiff_bilin (B i) hb hc).of_le (by simp)
  have hWs : ∀ i, HasCompactSupport fun y => B i (b y) (c y) := fun i =>
    hs.mono fun y hy h0 => hy (by simp [h0])
  have hcs : HasCompactSupport fun x => linearizedValue he u f c x := by
    refine hs.mono' fun x hx => ?_
    by_contra hn
    refine hx ?_
    show linearizationSymbol he u x (f x).1 (f x).2 (c x, fun i => frameDeriv e i c x) = 0
    rw [show (fun i => frameDeriv e i c x) = 0 from funext fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport e i hn, image_eq_zero_of_notMem_tsupport hn]
    exact (linearizationAt he u x (f x).1 (f x).2).map_zero
  have i1 : Integrable (fun x => ⟪tripleEquiv (linearizedValue he u f b x), tripleEquiv (c x)⟫)
      (frameVolume e) := Continuous.integrable_of_hasCompactSupport
    ((tripleEquiv.continuous.comp (contMDiff_linearizedValue he hu hf hb).continuous).inner
      (tripleEquiv.continuous.comp hc.continuous))
    (hs.mono fun y hy h0 => hy (by simp [h0]))
  have i2 : Integrable (fun x => ⟪tripleEquiv (b x), tripleEquiv (linearizedValue he u f c x)⟫)
      (frameVolume e) := Continuous.integrable_of_hasCompactSupport
    ((tripleEquiv.continuous.comp hb.continuous).inner
      (tripleEquiv.continuous.comp (contMDiff_linearizedValue he hu hf hc).continuous))
    (hcs.mono fun y hy h0 => hy (by simp [h0]))
  rw [← sub_eq_zero, ← integral_sub i1 i2,
    ← integral_sum_frameDeriv_add_frameDivergence_mul he hW hWs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  refine (linearizationSymbol_green he hu.2 (contMDiff_direction he u hu.1 hu.2) x (f x).1 (f x).2
    (b x, fun i => frameDeriv e i b x) (c x, fun i => frameDeriv e i c x)).trans
      (Finset.sum_congr rfl fun i _ => ?_)
  rw [frameDeriv_fun_bilin (e := e) (i := i) (B i) (hb.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
  simp only [hB, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, linearizationSymbol_principal]

end Integral

end SeibergWitten
