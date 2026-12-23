/-
The gradient on triples is smooth in every order.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AllOrders
import Canon.Lemmas.MonopoleFloer.BlownUp.PairField
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame

/-!
# The gradient on triples in every order

The gradient with the direction of the gauge orbit is minus the free operator up to a constant, a
product of sections, the mean of `ξ` and the perturbation.  So these terms are smooth in every order
from the second on.

## Main results

* `MonopoleFloer.extendedSection_pairField`: the terms of order zero.
* `MonopoleFloer.exists_quadraticMap`: all but the perturbation.
* `MonopoleFloer.exists_isPairFlow_smul`: they are smooth in every order.
* `MonopoleFloer.IsPairFlow.exists_norm_le`: they grow at most quadratically.
* `MonopoleFloer.IsPairFlow.isScaleField`: they are one vector field.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsScaleField)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- What the gradient on triples adds to the free operator. -/
theorem extendedSection_pairField {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (v : FrameFields he SpinorPair) (p : Field Y → Field Y) :
    extendedSection (pairField he u p (extendedSection.symm ⇑v)) + ⇑(freeOperator hn v) =
      extendedSection (fun _ => ∫ z, (extendedSection.symm ⇑v).1 z ∂frameVolume e,
        gradient he u (fun _ => 0) 0 + quadraticTerm he u (extendedSection.symm ⇑v) +
          p (extendedSection.symm ⇑v).2) := by
  have hx : IsSmoothField (extendedSection.symm ⇑v).2 := (isSmoothExtended_symm v.contMDiff).2
  have h1 : ⇑(freeOperator hn v) =
    -extendedSection (pairHessian he u (fun _ => 0) 0 (extendedSection.symm ⇑v)) := rfl
  have h2 := fieldDerivative_gradient_zero (he := he) (u := u) hx
  rw [h1, ← sub_eq_add_neg, ← map_sub]
  refine congrArg _ (Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_)))
  · simp [pairField, pairHessian]
  · simp [pairField, pairHessian, h2, gradient, orbitDirection, quadraticTerm,
      SeibergWitten.im_quadratic_eq_cliffordCLM, quadraticPart]
    ring
  · have h3 : SeibergWitten.spinorSMul (direction he u y) Complex.I 0 = 0 := zero_mul _
    simp [pairField, pairHessian, h2, gradient, orbitDirection, quadraticTerm, quadraticPart, h3]
    module

/-- Quadratic maps grow at most quadratically. -/
private theorem exists_norm_le_of_quadratic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b c : H) (R J : H →L[ℝ] H) (B : H →L[ℝ] H →L[ℝ] H) :
    ∃ C, ∀ x, ‖⟪a, R x⟫ • b + c + B x (J x)‖ ≤ C * (1 + ‖x‖ ^ 2) := by
  refine ⟨‖a‖ * ‖R‖ * ‖b‖ + ‖c‖ + ‖B‖ * ‖J‖, fun x => ?_⟩
  have h1 : ‖⟪a, R x⟫ • b + c + B x (J x)‖ ≤ ‖⟪a, R x⟫ • b‖ + ‖c‖ + ‖B x (J x)‖ := norm_add₃_le
  have h2 : ‖⟪a, R x⟫ • b‖ ≤ ‖a‖ * ‖R‖ * ‖b‖ * ‖x‖ := by
    rw [norm_smul]
    have h3 := (norm_inner_le_norm (𝕜 := ℝ) a (R x)).trans
      (mul_le_mul_of_nonneg_left (R.le_opNorm x) (norm_nonneg _))
    linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg b)]
  have h3 : ‖B x (J x)‖ ≤ ‖B‖ * ‖J‖ * ‖x‖ ^ 2 := by
    refine (B.le_opNorm₂ x (J x)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (J.le_opNorm x)
      (mul_nonneg (norm_nonneg B) (norm_nonneg x))]
  have h4 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ‖a‖ * ‖R‖ * ‖b‖)
  have h6 : 0 ≤ ‖c‖ * ‖x‖ ^ 2 := by positivity
  have h7 : 0 ≤ ‖B‖ * ‖J‖ := by positivity
  linarith

/-- For each perturbation of a family the vector fields in all orders are one. -/
theorem IsPairFlow.isScaleField {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {q : P → Field Y → Field Y}
    {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} (hN : IsPairFlow hT q N) {ι : Type*}
    {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
    (hb : ∀ k, ∃ v : FrameFields e.isFrame SpinorPair, b k = v ∧
      freeOperator hn v = -lam k • v) (ε : P) : IsScaleField hT b lam univ fun n => N n ε := by
  have h1 (n : ℕ) : ContDiff ℝ ∞ (N n ε) := (hN.contDiff n).comp (contDiff_prodMk_right ε)
  refine ⟨hb, isOpen_univ, fun x => by simp, fun n => (h1 n).contDiffOn, fun n x _ => ?_⟩
  refine congrFun ((hT.denseRange_embed (n + 3)).equalizer
    (hT.inclusion.continuous.comp (h1 (n + 1)).continuous)
    ((h1 n).continuous.comp hT.inclusion.continuous) (funext fun v => ?_)) x
  obtain ⟨w, -, hw⟩ := hN.exists_value ε v
  have h2 := hT.inclusion_embed (n + 2) v
  simp only [Function.comp_apply]
  rw [h2, hw n]
  exact (congrArg hT.inclusion (hw (n + 1))).trans (hT.inclusion_embed (n + 2) _)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
include hu hu0

/-- **The quadratic part of the gradient** is smooth in every order. -/
theorem exists_quadraticMap : ∃ G : ℕ → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair), (∀ n, ContDiff ℝ ∞ (G n)) ∧
      (∀ n, ∃ C, ∀ x, ‖G n x‖ ≤ C * (1 + ‖x‖ ^ 2)) ∧ ∀ v : FrameFields e.isFrame SpinorPair,
        ∃ w : FrameFields e.isFrame SpinorPair, ⇑w = extendedSection
          (fun _ => ∫ z, (extendedSection.symm ⇑v).1 z ∂frameVolume e.toFun,
            gradient e.isFrame u (fun _ => 0) 0 +
              quadraticTerm e.isFrame u (extendedSection.symm ⇑v)) ∧
          ∀ n, G n (hT.embed (n + 2) v) = hT.embed (n + 2) w := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨J, hJ⟩ := exists_phaseOperator hu0 hT
  obtain ⟨β, hβ⟩ := exists_quadratic
  choose B hB using fun n => exists_bilinear_lift h β (Nat.le_add_left 2 n)
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  let k : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
    (contMDiff_extendedSection ⟨contMDiff_const, h0⟩)
  let c : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (0, gradient e.isFrame u (fun _ => 0) 0))
    (contMDiff_extendedSection ⟨contMDiff_const, isSmoothField_gradient e.isFrame hn h0⟩)
  have hi (n : ℕ) (v : FrameFields e.isFrame SpinorPair) :
      (hT.inclusion ^ n) (hT.embed n v) = (v : Completion _) :=
    (congrArg (fun m => (hT.inclusion ^ n) (hT.embed m v)) n.zero_add.symm).trans
      (hT.inclusion_pow_embed 0 n v)
  refine ⟨fun n x => ⟪(k : Completion _), (hT.inclusion ^ (n + 2)) x⟫ • hT.embed (n + 2) k +
    hT.embed (n + 2) c + B n x (J x), fun n => ?_, fun n => ?_, fun v => ?_⟩
  · exact (((contDiff_const.inner ℝ (hT.inclusion ^ (n + 2)).contDiff).smul
      contDiff_const).add contDiff_const).add ((B n).contDiff.clm_apply J.contDiff)
  · exact exists_norm_le_of_quadratic _ _ _ (hT.inclusion ^ (n + 2)) J (B n)
  · obtain ⟨j, hj, hJv⟩ := hJ v
    refine ⟨⟪k, v⟫ • k + c + .mk e.isFrame
      (fun y => β (v y) (j y)) (contMDiff_bilin β v.contMDiff j.contMDiff), ?_, fun n => ?_⟩
    · have h1 : ⟪k, v⟫ = ∫ z, (extendedSection.symm ⇑v).1 z ∂frameVolume e.toFun := by
        rw [FrameFields.inner_def]
        refine integral_congr_ae (ae_of_all _ fun a => ?_)
        beta_reduce
        conv_lhs => rw [← extendedSection.apply_symm_apply ⇑v]
        rw [show ⇑k = extendedSection (1, 0) from rfl, inner_extendedSection]
        simp
      funext y
      have h2 : β (v y) (j y) =
          extendedSection (0, quadraticTerm e.isFrame u (extendedSection.symm ⇑v)) y := by
        have h3 := extendedSection_quadraticTerm e.isFrame u (extendedSection.symm ⇑v) y
        rw [LinearEquiv.apply_symm_apply] at h3
        have h4 : (j y).snd =
            SeibergWitten.spinorSMul (direction e.isFrame u y) Complex.I (v y).snd := by
          rw [hj, orbitDirection_one]
          rfl
        rw [h3, hβ, h4]
        rfl
      have h3 (r : ℝ) (a b : Field Y) : r • extendedSection ((1 : Y → ℝ), 0) +
          extendedSection ((0 : Y → ℝ), a) + extendedSection (0, b) =
            extendedSection (fun _ => r, a + b) := by
        rw [← map_smul, ← map_add, ← map_add]
        exact congrArg _ (Prod.ext (by ext; simp) (by simp))
      rw [← h1, ← h3]
      exact congrArg (fun r => (⟪k, v⟫ • k + c) y + r) h2
    · beta_reduce
      rw [hi, hJv, hB, Completion.inner_coe]
      simp only [map_add, map_smul]

/-- **The gradient is smooth in every order**: what it adds to the free operator, also if a part of
the perturbation has a weight. -/
theorem exists_isPairFlow_smul {q₀ q : Field Y → Field Y} (hq₀ : IsTame e.isFrame u q₀)
    (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : TameFamily e.isFrame u E) :
    ∃ N, IsPairFlow hT (fun p : ℝ × E => q₀ + p.1 • (q + Q.map p.2)) N := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨G, hG, -, hGv⟩ := exists_quadraticMap hu hu0 (hT := hT)
  choose P hP hPv using fun n => exists_contDiff_familyMap h hq Q (Nat.le_add_left 2 n)
  choose P₀ hP₀ hP₀v _ using fun n => exists_contDiff_pairMap h hq₀ (Nat.le_add_left 2 n)
  refine ⟨fun n p x => G n x + (P₀ n x + p.1 • P n (p.2, x)), fun n =>
    ((hG n).comp contDiff_snd).add (((hP₀ n).comp contDiff_snd).add
      ((contDiff_fst.comp contDiff_fst).smul ((hP n).comp
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))), fun p v => ?_⟩
  obtain ⟨s, hs, hGs⟩ := hGv v
  have hp : IsSmoothMap (q + Q.map p.2) := fun n z hz =>
    isSmoothFamily_add (hq.smooth n z hz) ((Q.isTame p.2).smooth n z hz)
  let a {p : Field Y → Field Y} (hp : IsSmoothMap p) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (contMDiff_extendedSection (w := (0, p (extendedSection.symm ⇑v).2))
      ⟨contMDiff_const, isSmoothField_apply hp (isSmoothExtended_symm v.contMDiff).2⟩)
  refine ⟨s + (a hq₀.smooth + p.1 • a hp) - freeOperator hn v, ?_, fun n => ?_⟩
  · have hz : ⇑(a hq₀.smooth + p.1 • a hp) = extendedSection
        (0, (q₀ + p.1 • (q + Q.map p.2)) (extendedSection.symm ⇑v).2) := by
      rw [FrameFields.coe_add, FrameFields.coe_smul]
      simp only [a, FrameFields.coe_mk, ← map_smul, ← map_add]
      exact congrArg _ (Prod.ext (by simp) rfl)
    rw [FrameFields.coe_sub, sub_eq_iff_eq_add, extendedSection_pairField, FrameFields.coe_add, hs,
      hz]
    refine (map_add extendedSection _ _).symm.trans (congrArg _ (Prod.ext ?_ rfl))
    exact add_zero _
  · rw [sub_add_cancel, hGs, hPv n p.2 v (a hp) rfl, hP₀v n v (a hq₀.smooth) rfl, map_add, map_add,
      map_smul]

/-- The gradient is smooth in every order. -/
theorem exists_isPairFlow {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (Q : TameFamily e.isFrame u E) :
    ∃ N, IsPairFlow hT (fun ε => q + Q.map ε) N := by
  obtain ⟨N, hN⟩ := exists_isPairFlow_smul hu hu0 (hT := hT) (isTame_zero_of_frame hu hu0) hq Q
  refine ⟨fun n ε => N n (1, ε), fun n => (hN.contDiff n).comp
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd), fun ε v => ?_⟩
  have h := hN.exists_value (1, ε) v
  rwa [one_smul, zero_add] at h

/-- The gradient grows at most quadratically, up to the perturbation. -/
theorem IsPairFlow.exists_norm_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q : P → Field Y → Field Y} {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} (hN : IsPairFlow hT q N) (n : ℕ) :
    ∃ C, ∀ ε (v z : FrameFields e.isFrame SpinorPair),
      ⇑z = extendedSection (0, q ε (extendedSection.symm ⇑v).2) →
        ‖N n ε (hT.embed (n + 2) v)‖ ≤
          C * (1 + ‖hT.embed (n + 2) v‖ ^ 2) + ‖hT.embed (n + 2) z‖ := by
  obtain ⟨G, -, hG, hGv⟩ := exists_quadraticMap hu hu0 (hT := hT)
  refine (hG n).imp fun C hC ε v z hz => ?_
  obtain ⟨s, hs, hGs⟩ := hGv v
  obtain ⟨w, hw, hNw⟩ := hN.exists_value ε v
  have h1 : w + freeOperator hn v = s + z := FrameFields.ext' (by
    rw [FrameFields.coe_add, FrameFields.coe_add, hw, extendedSection_pairField, hs, hz, ← map_add]
    exact congrArg _ (Prod.ext (add_zero _).symm rfl))
  rw [hNw, h1, map_add, ← hGs]
  exact (norm_add_le _ _).trans (add_le_add_left (hC _) _)

end MonopoleFloer
