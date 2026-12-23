/-
The segment between two turn defects in halved coordinates.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.HalvedFlow
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Flow
import Canon.Lemmas.SeibergWitten.TurnDefect.DefectExcision

/-!
# Halved segments between two defects

In halved coordinates the operator at a configuration with the whole defect of a field is the
scaled symbol plus that defect, and commutes with the turn by the field where the spinor carries
the direction to it.  So a segment between two defects with a gap has the form to which excision
of defects applies, with the same flow.

## Main results

* `SeibergWitten.Cylinder.exists_halved_defects`: the halved segment.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {q : M → Fin 3 → ℝ} {ρ : M → C₇}

omit [T2Space M] in
/-- The operator with a defect, pointwise. -/
private theorem coeFn_defect (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hD : MemLp (defectTerm he q) ∞ (frameVolume e)) (J : ↥(frameSobolevJets V₈ he)) :
    (boundedLinearization he u ρ hρ +
        fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he) J =ᵐ[frameVolume e]
      fun x => tripleEquiv (linearizationSymbol he u x (ρ x).1 (ρ x).2 (J.1 x) +
        scaleFunction 2 (turnDefect he q x (scaleFunction 2 (J.1 x).1))) := by
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_add (boundedLinearization he u ρ hρ J)
      (fieldMulL (frameVolume e) (defectTerm he q) hD (tripleIncl he J)),
    coeFn_boundedLinearization hρ J, coeFn_fieldMulL hD (tripleIncl he J),
    coeFn_tripleIncl he J] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4, map_add]
  simp [defectTerm]

/-- Halving undoes the scalings of a defect. -/
private theorem halved_scaled (D : V₈ →L[ℝ] V₈) (a v : V₈) :
    scaleFunction 2⁻¹ (a + scaleFunction 2 (D (scaleFunction 2 (scaleFunction 2⁻¹ v)))) =
      scaleFunction 2⁻¹ a + D v := by
  have h2 : ∀ w : V₈, scaleFunction 2⁻¹ (scaleFunction 2 w) = w := fun w => by simp
  have h2' : ∀ w : V₈, scaleFunction 2 (scaleFunction 2⁻¹ w) = w := fun w => by simp
  rw [map_add, h2', h2]

omit [T2Space M] in
/-- The halved operator with a defect, pointwise. -/
private theorem coeFn_halved_defect (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hD : MemLp (defectTerm he q) ∞ (frameVolume e)) (a : ↥(frameSobolevJets V₈ he)) :
    SpectralFlow.CompactResolvent.congruence
        (boundedLinearization he u ρ hρ +
          fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he)
        (lpScale (frameVolume e) (1 - 1 / 2)) (jetScale he (1 - 1 / 2)) a =ᵐ[frameVolume e]
      fun x => tripleEquiv (scaledSymbol he u x (ρ x) (a.1 x) + turnDefect he q x (a.1 x).1) :=
  (coeFn_congruence_halved (σ := fun x K => linearizationSymbol he u x (ρ x).1 (ρ x).2 K +
      scaleFunction 2 (turnDefect he q x (scaleFunction 2 K.1))) (coeFn_defect hρ hD) a).mono
    fun x hx => hx.trans (congrArg tripleEquiv (halved_scaled (turnDefect he q x) _ _))

omit [TopologicalSpace M] [BorelSpace M] [T2Space M] in
/-- Maps given by the turn pointwise square to minus one. -/
private theorem turn_turn {μ : Measure M} {n : M → Fin 3 → ℝ} (hn : ∀ x, n x ⬝ᵥ n x = 1)
    (hq : ∀ x, q x ⬝ᵥ q x = 1) {J : Lp TripleSpace 2 μ →ₗ[ℝ] Lp TripleSpace 2 μ}
    (hJ : ∀ v, J v =ᵐ[μ] fun x => tripleEquiv (turnPair (n x, q x) (tripleEquiv.symm (v x))))
    (v : Lp TripleSpace 2 μ) : J (J v) = -v := by
  refine Lp.ext ?_
  filter_upwards [hJ (J v), hJ v, Lp.coeFn_neg v] with x h1 h2 h3
  rw [h1, h2, h3, Pi.neg_apply, tripleEquiv.symm_apply_apply, turnPair_turnPair (hn x) (hq x),
    map_neg, tripleEquiv.apply_symm_apply]

/-- The halved operator at a configuration which carries the direction to the field commutes
with the turn. -/
private theorem commutesWithTurn_halved
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B)
    (hint : ∀ x, (ρ x).1 * imQ (direction he u x) = imQ (q x) * (ρ x).1)
    {A : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hA : ∀ a, A a =ᵐ[frameVolume e] fun x =>
      tripleEquiv (scaledSymbol he u x (ρ x) (a.1 x) + turnDefect he q x (a.1 x).1)) :
    CommutesWithTurn he u q A := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  obtain ⟨hB0, hdp, hB1⟩ := exists_turn_bound hu hdir hq hq1 hdn hdq
  obtain ⟨KL, KX, hKL, hKX⟩ :=
    exists_bilinear_maps (he := he) turnPair (hdir.prodMk_space hq) hB0 hB1
  simp only [hdp] at hKX
  refine ⟨KL.toLinearMap, KX,
    turn_turn (fun x => dotProduct_direction_self he u (hu.2 x)) hq1 hKL,
    fun a => Lp.ext ?_, fun a => Lp.ext ?_, hKL⟩
  · filter_upwards [coeFn_tripleIncl he (KX a), coeFn_tripleIncl he a, hKX a,
      hKL (tripleIncl he a)] with x h1 h2 h3 h4
    rw [h1, h3, ContinuousLinearMap.coe_coe, h4, h2, tripleEquiv.symm_apply_apply]
    rfl
  · filter_upwards [hA (KX a), hA a, hKX a, hKL (A a)] with x h1 h2 h3 h4
    rw [h1, ContinuousLinearMap.coe_coe, h4, h2, tripleEquiv.symm_apply_apply, h3]
    exact congrArg tripleEquiv (scaledSymbol_turn_of_intertwined hu.2 hdir (hq1 x)
      (dotProduct_frameDeriv_of_unit hq hq1 · x) (ρ x) (hint x) (a.1 x))

/-- Congruence of a segment. -/
private theorem congruence_lineMap {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] (S T : X →L[ℝ] 𝓗)
    (Φ : 𝓗 →L[ℝ] 𝓗) (ΦX : X →L[ℝ] X) (t : ℝ) :
    SpectralFlow.CompactResolvent.congruence (lineMap S T t) Φ ΦX =
      SpectralFlow.CompactResolvent.congruence S Φ ΦX +
        t • (SpectralFlow.CompactResolvent.congruence T Φ ΦX -
          SpectralFlow.CompactResolvent.congruence S Φ ΦX) := by
  ext a
  simp [SpectralFlow.CompactResolvent.congruence, lineMap_apply_module]
  module

variable {q' : M → Fin 3 → ℝ} [CompleteSpace ↥(frameSobolevJets V₈ he)]

/-- **The halved segment between two defects**: it is affine with the scaled symbol plus the first
defect and the difference of the defects as data, keeps a gap, has the same flow and commutes
with the turns at its ends. -/
theorem exists_halved_defects
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    (hq' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q') (hq'1 : ∀ x, q' x ⬝ᵥ q' x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hdq' : ∀ i x, ‖frameDeriv e i q' x‖ ≤ B)
    (hint : ∀ x, (ρ x).1 * imQ (direction he u x) = imQ (q x) * (ρ x).1)
    (hint' : ∀ x, (ρ x).1 * imQ (direction he u x) = imQ (q' x) * (ρ x).1)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    (hD' : MemLp (defectTerm he q') ∞ (frameVolume e)) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he)
      (lineMap (boundedLinearization he u ρ hρ +
          fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he)
        (boundedLinearization he u ρ hρ +
          fieldMulL (frameVolume e) (defectTerm he q') hD' ∘L tripleIncl he) t) g) :
    ∃ (A C : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)),
      (∀ a, A a =ᵐ[frameVolume e] fun x =>
        tripleEquiv (scaledSymbol he u x (ρ x) (a.1 x) + turnDefect he q x (a.1 x).1)) ∧
      (∀ a, C a =ᵐ[frameVolume e] fun x =>
        tripleEquiv (turnDefect he q' x (a.1 x).1 - turnDefect he q x (a.1 x).1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        SpectralFlow.GapResolvent (tripleIncl he) (A + t • C) (g / 2 ^ 2)) ∧
      CommutesWithTurn he u q A ∧ CommutesWithTurn he u q' (A + C) ∧
      SpectralFlow.segmentFlow (tripleIncl he) (fun t : ℝ => A + t • C) 0 1 =
        SpectralFlow.segmentFlow (tripleIncl he)
          (lineMap (boundedLinearization he u ρ hρ +
              fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he)
            (boundedLinearization he u ρ hρ +
              fieldMulL (frameVolume e) (defectTerm he q') hD' ∘L tripleIncl he)) (0 : ℝ) 1 := by
  refine ⟨_, SpectralFlow.CompactResolvent.congruence
      (boundedLinearization he u ρ hρ +
        fieldMulL (frameVolume e) (defectTerm he q') hD' ∘L tripleIncl he)
      (lpScale (frameVolume e) (1 - 1 / 2)) (jetScale he (1 - 1 / 2)) -
      SpectralFlow.CompactResolvent.congruence
        (boundedLinearization he u ρ hρ +
          fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he)
        (lpScale (frameVolume e) (1 - 1 / 2)) (jetScale he (1 - 1 / 2)),
    coeFn_halved_defect hρ hD, fun a => ?_,
    fun t ht => ?_,
    commutesWithTurn_halved hu hq hq1 hdn hdq hint (coeFn_halved_defect hρ hD),
    ?_, ?_⟩
  · rw [_root_.sub_apply]
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [coeFn_halved_defect hρ hD' a, coeFn_halved_defect hρ hD a] with x h2 h3
    rw [Pi.sub_apply, h2, h3, ← map_sub, add_sub_add_left_eq_sub]
  · rw [← congruence_lineMap]
    exact gapResolvent_halved hg (hgap t ht)
  · rw [add_sub_cancel]
    exact commutesWithTurn_halved hu hq' hq'1 hdn hdq' hint' (coeFn_halved_defect hρ hD')
  · have h := segmentFlow_halved (he := he) (convex_Icc (0 : ℝ) 1)
      lineMap_continuous.continuousOn hg hgap
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    exact (SpectralFlow.segmentFlow_congr (tripleIncl he) fun t =>
      (congruence_lineMap _ _ _ _ _).symm).trans h

end SeibergWitten.Cylinder

end
