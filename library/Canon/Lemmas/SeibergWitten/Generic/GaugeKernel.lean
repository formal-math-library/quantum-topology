/-
The infinitesimal gauge transformations lie in the kernel of the linearised equations at a
monopole.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.GaugeOrthogonal
import Canon.Lemmas.SeibergWitten.Generic.Regularity
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# Gauge directions at a monopole

At a smooth monopole `f` the identity `∫ (SW_η (g), G_g k) = -2 ∫ dk ∧ η` for all configurations
`g` gives, in the linear term along `g = f + t v`, that the linearised equations at `f` are
orthogonal to the gauge direction `G_f k`; by symmetry they vanish on it.

## Main results

* `SeibergWitten.integral_configurationPairing_linearization_gaugeDirectionField`.
* `SeibergWitten.tripleToPair_linearizationSymbol_gaugeDirectionField`.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The derivative of a cubic polynomial at zero from four of its values, for pairings with an
expansion to second order and one to first order, the constant term of the first being zero. -/
theorem configurationPairing_linear_term (A B G H : C₇) :
    configurationPairing A G =
      configurationPairing ((1 : ℝ) • A + ((1 : ℝ) * 1 / 2) • B) (G + (1 : ℝ) • H) -
        configurationPairing ((-1 : ℝ) • A + ((-1 : ℝ) * (-1) / 2) • B) (G + (-1 : ℝ) • H) / 3 -
        configurationPairing ((2 : ℝ) • A + ((2 : ℝ) * 2 / 2) • B) (G + (2 : ℝ) • H) / 6 := by
  simp [configurationPairing, dotProduct, Fin.sum_univ_three]
  ring

/-- The symbol at the jet of a function alone is its gauge direction. -/
theorem linearizationCross_function (n : Fin 3 → ℝ) (p : C₇) (k : ℝ) :
    linearizationCross n p ((0, 0, k) : V₈) = (k • (p.1 * imQ n), 0, 0) := by
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
  rw [linearizationCross_apply]
  refine Prod.ext ?_ (Prod.ext (funext fun l => ?_) ?_)
  · simp [linearizationCrossFun, clifford, spinorSMul, h0]
  · simp [linearizationCrossFun, quadraticPolar_im, spinorInner, clifford, spinorSMul]
  · simp [linearizationCrossFun, spinorInner, spinorSMul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)

/-- The linearised operator at the jet of a function alone is its gauge direction. -/
theorem linearizationSymbol_function_jet (x : M) (p : C₇) (k : ℝ) (dk : Fin 3 → ℝ) :
    linearizationSymbol he u x p.1 p.2 (((0, 0, k) : V₈), fun i => (0, 0, dk i)) =
      (k • (p.1 * imQ (direction he u x)), (2 : ℝ) • dk, 0) := by
  rw [linearizationSymbol_eq_add_cross, linearizationCross_function]
  simp [linearizationSymbol, linearizationSpinor, linearizationFunction, dirac, spinorDeriv,
    clifford, spinorSMul, spinorInner]
  funext l
  simp [linearizationForm, quadraticPolar_im, clifford, spinorSMul, spinorInner]

omit [IsManifold I ∞ M] in
/-- The derivatives of a smooth pair with a function, in the components. -/
theorem frameDeriv_triple (i : Fin 3) {v : M → C₇} {g : M → ℝ} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ, C₇) v x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    frameDeriv e i (fun y => pairToTriple (v y) + ((0, 0, g y) : V₈)) x =
      pairToTriple (frameDeriv e i v x) + ((0, 0, frameDeriv e i g x) : V₈) := by
  set L : ℝ →L[ℝ] V₈ := (ContinuousLinearMap.inr ℝ ℍ[ℝ] _) ∘L
    ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ
  have h1 := frameDeriv_fun_add (V := V₈) e i (x := x)
    (f := fun y => pairToTriple (v y)) (g := fun y => L (g y))
    (pairToTriple.hasMFDerivAt.mdifferentiableAt.comp x hv)
    (L.hasMFDerivAt.mdifferentiableAt.comp x hg)
  rw [frameDeriv_clm_apply e i pairToTriple hv, frameDeriv_clm_apply e i L hg] at h1
  exact h1

/-- The linearised equations at a configuration and at the jet of a pair with a function. -/
theorem linearizationSymbol_pair_add_function (x : M) (p : C₇) {v : M → C₇} {g : M → ℝ}
    (hv : MDifferentiableAt I 𝓘(ℝ, C₇) v x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    linearizationSymbol he u x p.1 p.2 (pairToTriple (v x) + ((0, 0, g x) : V₈),
        fun i => frameDeriv e i (fun y => pairToTriple (v y) + ((0, 0, g y) : V₈)) x) =
      linearizationSymbol he u x p.1 p.2 (pairJetToTriple (v x, fun i => frameDeriv e i v x)) +
        (g x • (p.1 * imQ (direction he u x)), (2 : ℝ) • fun i => frameDeriv e i g x, 0) := by
  rw [← linearizationSymbol_function_jet he x p (g x) fun i => frameDeriv e i g x,
    ← linearizationSymbol_add]
  refine congrArg _ (Prod.ext rfl (funext fun i => ?_))
  exact frameDeriv_triple i hv hg

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

include hu in
/-- The gauge direction of a smooth pair is smooth. -/
theorem contMDiff_gaugeDirectionField [FiniteDimensional ℝ E] {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) {k : M → ℝ} (hk : ContMDiff I 𝓘(ℝ) ∞ k) :
    ContMDiff I 𝓘(ℝ, C₇) ∞ (gaugeDirectionField he u f k) :=
  (hk.smul (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf)
      (imQCLM.contMDiff.comp (contMDiff_direction he u hu.1 hu.2)))).prodMk_space
    ((contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => (2 : ℝ)).smul (contMDiff_pi_space.2 fun i =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hk))

/-- The linearised operator at the configuration `f` on the triple `b`. -/
def linearizedValue (u : (x : M) → TangentSpace I x) (f : M → C₇) (b : M → V₈) (x : M) : V₈ :=
  linearizationSymbol he u x (f x).1 (f x).2 (b x, fun i => frameDeriv e i b x)

/-- The linearised operator is the operator of the trivial configuration and the potential. -/
theorem tripleEquiv_linearizedValue [FiniteDimensional ℝ E] (u : (x : M) → TangentSpace I x)
    (f : M → C₇) (b : M → V₈) (x : M) :
    tripleEquiv (linearizedValue he u f b x) =
      operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) +
        potentialAt (direction he u x) (f x) (b x) := by
  rw [linearizedValue, linearizationSymbol_eq_add_cross, map_add, operatorZeroAt_apply,
    potentialAt_apply]

/-- The linearised operator on a pair. -/
theorem linearizedValue_pairToTriple (f : M → C₇) {v : M → C₇}
    (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v) (x : M) :
    linearizedValue he u f (fun y => pairToTriple (v y)) x =
      linearizationSymbol he u x (f x).1 (f x).2
        (pairJetToTriple (v x, fun i => frameDeriv e i v x)) := by
  refine congrArg (linearizationSymbol he u x (f x).1 (f x).2) (Prod.ext rfl (funext fun i => ?_))
  exact frameDeriv_clm_apply e i pairToTriple (hv.mdifferentiableAt (by simp))

section Integral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
  {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
  (hf0 : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
include hu hf in
/-- The linearised operator on a smooth triple is smooth. -/
theorem contMDiff_linearizedValue {b : M → V₈} (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b) :
    ContMDiff I 𝓘(ℝ, V₈) ∞ (linearizedValue he u f b) := by
  refine ((tripleEquiv.symm : TripleSpace →L[ℝ] V₈).contMDiff.comp
    (((contMDiff_operatorZeroAt he hu).clm_apply
      (hb.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i) hb))).add
    (((contMDiff_potentialAt he hu).clm_apply hf).clm_apply hb))).congr fun x => ?_
  refine (tripleEquiv.symm_apply_apply _).symm.trans ?_
  rw [tripleEquiv_linearizedValue]
  rfl

include hu hf in
/-- **The linearised operator is symmetric on smooth triples.** -/
theorem integral_inner_linearizedValue (hE : finrank ℝ E = 3) {b c : M → V₈}
    (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b) (hc : ContMDiff I 𝓘(ℝ, V₈) ∞ c) :
    ∫ x, ⟪tripleEquiv (linearizedValue he u f b x), tripleEquiv (c x)⟫ ∂frameVolume e =
      ∫ x, ⟪tripleEquiv (b x), tripleEquiv (linearizedValue he u f c x)⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ {g : M → ℝ}, Continuous g → Integrable g (frameVolume e) := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hO : ∀ {b : M → V₈}, ContMDiff I 𝓘(ℝ, V₈) ∞ b → Continuous fun x =>
      operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) := fun {b} hb =>
    ((contMDiff_operatorZeroAt he hu).clm_apply
      (hb.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i) hb))).continuous
  have hP : ∀ {b : M → V₈}, ContMDiff I 𝓘(ℝ, V₈) ∞ b → Continuous fun x =>
      potentialAt (direction he u x) (f x) (b x) := fun {b} hb =>
    (((contMDiff_potentialAt he hu).clm_apply hf).clm_apply hb).continuous
  have hbe := tripleEquiv.continuous.comp hb.continuous
  have hce := tripleEquiv.continuous.comp hc.continuous
  simp only [tripleEquiv_linearizedValue, inner_add_left, inner_add_right]
  refine (integral_add (hint ((hO hb).inner hce)) (hint ((hP hb).inner hce))).trans
    (Eq.trans ?_ (integral_add (hint (hbe.inner (hO hc))) (hint (hbe.inner (hP hc)))).symm)
  refine congr_arg₂ (· + ·) (integral_inner_operatorZeroAt he hu hE hb hc)
    (integral_congr_ae (ae_of_all _ fun x => ?_))
  exact inner_potentialAt he hu x _ _ _

include hu hη hf hf0 in
/-- **The linearised equations at a monopole are orthogonal to the gauge directions.** -/
theorem integral_configurationPairing_linearization_gaugeDirectionField
    {v : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v) {k : M → ℝ} (hk : ContMDiff I 𝓘(ℝ) ∞ k) :
    ∫ x, configurationPairing (tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
        (pairJetToTriple (v x, fun i => frameDeriv e i v x))))
      (gaugeDirectionField he u f k x) ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hn := fun x => direction_sq_add_sq_add_sq he u (hu.2 x)
  have hunit : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x => by
    simp only [dotProduct, Fin.sum_univ_three]
    linarith [hn x]
  have hnd : ∀ i x, direction he u x ⬝ᵥ frameDeriv e i (direction he u) x = 0 := fun i x =>
    direction_dotProduct_frameDeriv_of_unit hdir hunit i x
  have hη1 : ∀ k : Fin 3, Integrable (fun x => η x ![e (k + 1) x, e (k + 2) x]) (frameVolume e) :=
    fun k => (hη _ _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set P : ℝ → M → ℝ := fun t x => configurationPairing
    (seibergWittenAt he u η x (f x + t • v x, fun i => frameDeriv e i (fun y => f y + t • v y) x))
    (gaugeDirectionField he u (fun y => f y + t • v y) k x)
  have hsm : ∀ t : ℝ, ContMDiff I 𝓘(ℝ, C₇) ∞ fun y => f y + t • v y := fun t =>
    hf.add ((contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => t).smul hv)
  -- every pairing has the integral of the perturbation
  have hP : ∀ t, ∫ x, P t x ∂frameVolume e = -2 * ∫ x, ∑ l, frameDeriv e l k x *
      η x ![e (l + 1) x, e (l + 2) x] ∂frameVolume e := fun t =>
    integral_configurationPairing_seibergWittenAt_gaugeDirectionField he hdir hn hnd hη1
      ((hsm t).of_le (by simp)) hk
  have hP0 : ∀ x, P 0 x = 0 := fun x => by
    simp [P, hf0 x, configurationPairing]
  have hc : ∀ t, ∫ x, P t x ∂frameVolume e = 0 := fun t => by
    rw [hP t, ← hP 0, integral_eq_zero_of_ae (ae_of_all _ hP0)]
  -- the expansion along the segment
  set A : M → C₇ := fun x => tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
    (pairJetToTriple (v x, fun i => frameDeriv e i v x)))
  set B : M → C₇ := fun x =>
    tripleToPair (linearizationCross (direction he u x) (v x) (pairToTriple (v x)))
  set H' : M → C₇ := fun x => (k x • ((v x).1 * imQ (direction he u x)), 0)
  have hexp : ∀ t x, P t x = configurationPairing (t • A x + (t * t / 2) • B x)
      (gaugeDirectionField he u f k x + t • H' x) := fun t x => by
    have hd : (fun i => frameDeriv e i (fun y => f y + t • v y) x) =
        (fun i => frameDeriv e i f x) + t • fun i => frameDeriv e i v x := by
      funext i
      rw [frameDeriv_fun_add (g := fun y => t • v y) e i (hf.mdifferentiableAt (by simp))
        (((contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => t).smul hv).mdifferentiableAt (by simp))]
      exact congrArg (frameDeriv e i f x + ·) (frameDeriv_clm_apply e i
        (t • ContinuousLinearMap.id ℝ C₇) (hv.mdifferentiableAt (by simp)))
    refine congr_arg₂ configurationPairing ?_ ?_
    · rw [hd, show ((f x + t • v x, (fun i => frameDeriv e i f x) + t • fun i => frameDeriv e i v x)
          : C₇ × (Fin 3 → C₇)) = (f x, fun i => frameDeriv e i f x) +
            t • (v x, fun i => frameDeriv e i v x) from rfl, seibergWittenAt_add, hf0 x, zero_add,
        map_smul pairJetToTriple, linearizationSymbol_smul]
      simp only [Prod.smul_fst, map_smul, _root_.smul_apply, A, B, smul_smul]
      congr 2
      ring
    · refine Prod.ext ?_ ?_
      · simp [gaugeDirectionField, H', add_mul, smul_smul, mul_comm]
      · simp [gaugeDirectionField, H']
  have hAc : ∀ t : ℝ, Continuous fun x => configurationPairing (t • A x + (t * t / 2) • B x)
      (gaugeDirectionField he u f k x + t • H' x) := by
    have hA : Continuous A :=
      (tripleToPair.continuous.comp (contMDiff_linearizedValue he hu hf
        (pairToTriple.contMDiff.comp hv)).continuous).congr fun x =>
        congrArg tripleToPair (linearizedValue_pairToTriple he f hv x)
    have hB : Continuous B := tripleToPair.continuous.comp
      (((contMDiff_linearizationCross_direction he hu).clm_apply hv).clm_apply
        (pairToTriple.contMDiff.comp hv)).continuous
    have hG := (contMDiff_gaugeDirectionField he hu hf hk).continuous
    have hH : Continuous H' := (hk.continuous.smul ((continuous_fst.comp hv.continuous).mul
      (imQCLM.continuous.comp hdir.continuous))).prodMk continuous_const
    intro t
    simp only [← inner_tripleEquiv_pairToTriple]
    fun_prop
  have hPi : ∀ t, Integrable (P t) (frameVolume e) := fun t => by
    rw [funext (hexp t)]
    exact (hAc t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ x, configurationPairing (A x) (gaugeDirectionField he u f k x) ∂frameVolume e
      = ∫ x, P 1 x - P (-1) x / 3 - P 2 x / 6 ∂frameVolume e :=
        integral_congr_ae (ae_of_all _ fun x => by
          simp only [hexp]
          exact configurationPairing_linear_term _ _ _ _)
    _ = 0 := by
        have i1 : Integrable (fun x => P 1 x - P (-1) x / 3) (frameVolume e) :=
          (hPi 1).sub ((hPi (-1)).div_const 3)
        rw [integral_sub i1 ((hPi 2).div_const 6),
          integral_sub (hPi 1) ((hPi (-1)).div_const 3), integral_div, integral_div, hc, hc, hc]
        ring

include hu hη hf hf0 in
/-- **The gauge directions are in the kernel of the linearised equations at a monopole.** -/
theorem tripleToPair_linearizationSymbol_gaugeDirectionField (hE : finrank ℝ E = 3)
    {k : M → ℝ} (hk : ContMDiff I 𝓘(ℝ) ∞ k) (x : M) :
    tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (gaugeDirectionField he u f k x,
        fun i => frameDeriv e i (gaugeDirectionField he u f k) x))) = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  set G := gaugeDirectionField he u f k
  have hG : ContMDiff I 𝓘(ℝ, C₇) ∞ G := contMDiff_gaugeDirectionField he hu hf hk
  set Gt : M → V₈ := fun y => pairToTriple (G y)
  have hGt : ContMDiff I 𝓘(ℝ, V₈) ∞ Gt := pairToTriple.contMDiff.comp hG
  set v₀ : M → C₇ := fun y => tripleToPair (linearizedValue he u f Gt y)
  have hv₀ : ContMDiff I 𝓘(ℝ, C₇) ∞ v₀ :=
    tripleToPair.contMDiff.comp (contMDiff_linearizedValue he hu hf hGt)
  have hvt : ContMDiff I 𝓘(ℝ, V₈) ∞ fun y => pairToTriple (v₀ y) :=
    pairToTriple.contMDiff.comp hv₀
  have hin : ∀ (a : V₈) (c : C₇), ⟪tripleEquiv a, tripleEquiv (pairToTriple c)⟫ =
      configurationPairing (tripleToPair a) c := fun a c => by
    rw [← inner_tripleEquiv_pairToTriple]
    simp [inner_tripleEquiv 0]
  have h0 := integral_configurationPairing_linearization_gaugeDirectionField he hu hη hf hf0 hv₀ hk
  have hsymm := integral_inner_linearizedValue he hu hf hE hGt hvt
  simp only [hin, Gt] at hsymm
  have hsq : ∫ y, configurationPairing (v₀ y) (v₀ y) ∂frameVolume e = 0 := by
    refine hsymm.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h0)
    dsimp only
    rw [real_inner_comm, hin, linearizedValue_pairToTriple he f hv₀]
  have hv₀' : ∀ y, v₀ y = tripleToPair (linearizationSymbol he u y (f y).1 (f y).2
      (pairJetToTriple (G y, fun i => frameDeriv e i G y))) := fun y =>
    congrArg tripleToPair (linearizedValue_pairToTriple he f hG y)
  rw [← hv₀' x]
  have hc : Continuous fun y => configurationPairing (v₀ y) (v₀ y) := by
    simp only [← inner_tripleEquiv_pairToTriple]
    exact (tripleEquiv.continuous.comp hvt.continuous).inner
      (tripleEquiv.continuous.comp hvt.continuous)
  have hnn : ∀ y, 0 ≤ configurationPairing (v₀ y) (v₀ y) := fun y => by
    rw [← inner_tripleEquiv_pairToTriple]
    exact real_inner_self_nonneg
  have hz := congrFun ((hc.ae_eq_iff_eq _ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg hnn
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hsq)) x
  rw [← inner_tripleEquiv_pairToTriple] at hz
  have h := congrArg tripleToPair
    (tripleEquiv.injective ((inner_self_eq_zero.1 hz).trans (map_zero tripleEquiv).symm))
  rwa [map_zero, pairToTriple_apply, tripleToPair_apply] at h

end Integral

end SeibergWitten
