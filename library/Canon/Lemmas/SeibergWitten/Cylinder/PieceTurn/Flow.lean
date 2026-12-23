/-
The flow between turned configurations with the whole defect is even on a manifold with ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedSign.TurnedFactor
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Maps
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Symbol

/-!
# Turned configurations on a piece

On a piece a configuration is turned by a unit field `q` when at each point its spinor is zero,
or `q` is the direction and the spinor is complex for it.  More generally its spinor `ψ` may carry
the direction `n` to `q`, `ψ n = q ψ`.  The operators at such configurations with the whole turn
defect of `q` are congruent to operators which commute with a turn, so where they have a gap their
flow is even.

## Main definitions and results

* `SeibergWitten.Cylinder.IsTurnedPiece`: turned configurations on a piece.
* `SeibergWitten.Cylinder.even_segmentFlow_intertwined_shift`: the flow between configurations
  which carry the direction to the field is even.
* `SeibergWitten.Cylinder.even_segmentFlow_turned_shift`,
  `SeibergWitten.Cylinder.even_segmentFlow_turned`: the flow between turned ones is even.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory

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
  {u : (x : M) → TangentSpace I x} {q : M → Fin 3 → ℝ}

/-- A configuration on a piece is **turned** by `q` when at each point its spinor is zero, or `q`
is the direction and the spinor commutes with it. -/
def IsTurnedPiece (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (q : M → Fin 3 → ℝ) (c : M → C₇) : Prop :=
  ∀ x, (c x).1 = 0 ∨ q x = direction he u x ∧ Commute (c x).1 (imQ (q x))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] [T2Space M] in
/-- The turned configurations form a convex set. -/
theorem IsTurnedPiece.combination {c c' : M → C₇} (h : IsTurnedPiece he u q c)
    (h' : IsTurnedPiece he u q c') (a b : ℝ) :
    IsTurnedPiece he u q fun x => a • c x + b • c' x := fun x => by
  rcases h x with h0 | ⟨hq, hc⟩
  · rcases h' x with h0' | ⟨hq', hc'⟩
    · exact Or.inl (by simp [h0, h0'])
    · exact Or.inr ⟨hq', by simpa [h0] using hc'.smul_left b⟩
  · refine Or.inr ⟨hq, ?_⟩
    rcases h' x with h0' | ⟨-, hc'⟩
    · simpa [h0'] using hc.smul_left a
    · simpa using (hc.smul_left a).add_left (hc'.smul_left b)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] [T2Space M] in
/-- The spinor of a turned configuration carries the direction to the field. -/
theorem IsTurnedPiece.mul_imQ {c : M → C₇} (h : IsTurnedPiece he u q c) (x : M) :
    (c x).1 * imQ (direction he u x) = imQ (q x) * (c x).1 :=
  (h x).elim (fun h0 => by simp [h0]) fun ⟨hqn, hcomm⟩ => hqn ▸ hcomm.eq

/-- The operator with the whole defect at a point, on jets. -/
private def defectSymbol (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (q : M → Fin 3 → ℝ) (x : M) (a : C₇) (K : V₈ × (Fin 3 → V₈)) : V₈ :=
  linearizationSymbol he u x a.1 a.2 K + scaleFunction 2 (turnDefect he q x (scaleFunction 2 K.1))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] [T2Space M] in
/-- The halved operator with defect commutes with the turn. -/
private theorem halved_turn
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {c : M → C₇}
    (hc : ∀ x, (c x).1 * imQ (direction he u x) = imQ (q x) * (c x).1) (x : M)
    (J : V₈ × (Fin 3 → V₈)) :
    scaleFunction 2⁻¹
        (defectSymbol he u q x (c x)
          (scaleFunction 2⁻¹ (turnPair (direction he u x, q x) J.1), fun i => scaleFunction 2⁻¹
            (turnPair (direction he u x, q x) (J.2 i) +
              turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) J.1))) =
      turnPair (direction he u x, q x) (scaleFunction 2⁻¹
        (defectSymbol he u q x (c x)
          (scaleFunction 2⁻¹ J.1, fun i => scaleFunction 2⁻¹ (J.2 i)))) := by
  have h2 : ∀ v : V₈, scaleFunction 2⁻¹ (scaleFunction 2 v) = v := fun v => by simp
  have h2' : ∀ v : V₈, scaleFunction 2 (scaleFunction 2⁻¹ v) = v := fun v => by simp
  have hσ : ∀ L : V₈ × (Fin 3 → V₈), scaleFunction 2⁻¹
      (defectSymbol he u q x (c x)
        (scaleFunction 2⁻¹ L.1, fun i => scaleFunction 2⁻¹ (L.2 i))) =
      scaledSymbol he u x (c x) L + turnDefect he q x L.1 := fun L => by
    simp only [defectSymbol, map_add, h2', h2]
    rfl
  refine (hσ (turnPair (direction he u x, q x) J.1, fun i =>
    turnPair (direction he u x, q x) (J.2 i) +
      turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) J.1)).trans ?_
  rw [hσ J]
  exact scaledSymbol_turn_of_intertwined hu.2 hdir (hq1 x)
    (dotProduct_frameDeriv_of_unit hq hq1 · x)
    (c x) (hc x) J

omit [T2Space M] in
/-- The operator with defect is pointwise. -/
private theorem coeFn_withDefect {c : M → C₇}
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hD : MemLp (defectTerm he q) ∞ (frameVolume e)) (J : ↥(frameSobolevJets V₈ he)) :
    (boundedLinearization he u c hc + fieldMulL (frameVolume e) (defectTerm he q) hD ∘L
        tripleIncl he) J =ᵐ[frameVolume e] fun x =>
      tripleEquiv (defectSymbol he u q x (c x) (J.1 x)) := by
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_add (boundedLinearization he u c hc J)
      (fieldMulL (frameVolume e) (defectTerm he q) hD (tripleIncl he J)),
    coeFn_boundedLinearization hc J, coeFn_fieldMulL hD (tripleIncl he J),
    coeFn_tripleIncl he J] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4, defectSymbol, map_add]
  simp [defectTerm]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] [T2Space M] in
/-- The pair of the direction and the field is bounded with its derivatives. -/
theorem exists_turn_bound
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) :
    (∀ x, ‖(direction he u x, q x)‖ ≤ max 1 B) ∧ (∀ i x,
      frameDeriv e i (fun y => (direction he u y, q y)) x =
        (frameDeriv e i (direction he u) x, frameDeriv e i q x)) ∧
      ∀ i x, ‖frameDeriv e i (fun y => (direction he u y, q y)) x‖ ≤ max 1 B := by
  have hle : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 → ‖w‖ ≤ max 1 B := fun w hw =>
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
      rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
      exact hw ▸ Finset.single_le_sum (f := fun k => w k * w k) (fun k _ => mul_self_nonneg _)
        (Finset.mem_univ k)).trans (le_max_left _ _)
  have hdp : ∀ i x, frameDeriv e i (fun y => (direction he u y, q y)) x =
      (frameDeriv e i (direction he u) x, frameDeriv e i q x) := fun i x => by
    have hm : MDifferentiableAt I 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
        (fun y => (direction he u y, q y)) x :=
      (hdir.prodMk_space hq).mdifferentiableAt (by simp)
    exact Prod.ext (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ _ _) hm).symm
      (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ _ _) hm).symm
  refine ⟨fun x => norm_prod_le_iff.2
    ⟨hle _ (dotProduct_direction_self he u (hu.2 x)), hle _ (hq1 x)⟩, hdp, fun i x => ?_⟩
  rw [hdp]
  exact norm_prod_le_iff.2 ⟨(hdn i x).trans (le_max_right _ _),
    (hdq i x).trans (le_max_right _ _)⟩

variable [CompleteSpace ↥(frameSobolevJets V₈ he)]

/-- **The flow between configurations which carry the direction to the field, with the whole
defect and multiples of the fourfold scaling of the function, is even**: halved, these multiples
are scalars, which commute with the turn. -/
theorem even_segmentFlow_intertwined_shift
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : Set Y} (hC : Convex ℝ C)
    {c : Y → M → C₇} (hc : ∀ p, MemLp (linearizationField he u (c p)) ∞ (frameVolume e))
    (hint : ∀ p ∈ C, ∀ x, (c p x).1 * imQ (direction he u x) = imQ (q x) * (c p x).1)
    (a : Y → ℝ)
    (hS : ContinuousOn (fun p => boundedLinearization he u (c p) (hc p) +
      fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he +
        a p • (lpScale (frameVolume e) 4 ∘L tripleIncl he)) C) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ p ∈ C, SpectralFlow.GapResolvent (tripleIncl he)
      (boundedLinearization he u (c p) (hc p) +
        fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he +
          a p • (lpScale (frameVolume e) 4 ∘L tripleIncl he)) g)
    {y z : Y} (hy : y ∈ C) (hz : z ∈ C) :
    Even (SpectralFlow.segmentFlow (tripleIncl he) (fun p => boundedLinearization he u (c p) (hc p)
      + fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he +
        a p • (lpScale (frameVolume e) 4 ∘L tripleIncl he)) y z) := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  obtain ⟨hB0, hdp, hB1⟩ := exists_turn_bound hu hdir hq hq1 hdn hdq
  obtain ⟨KL, KX, hKL, hKX⟩ :=
    exists_bilinear_maps (he := he) turnPair (hdir.prodMk_space hq) hB0 hB1
  simp only [hdp] at hKX
  refine even_segmentFlow_of_halved hC hS hg hgap
    (σ := fun p x J => defectSymbol he u q x (c p x) J + a p • scaleFunction 4 J.1)
    (κ := fun x => bilinearJet turnPair (direction he u x, q x)
      (fun i => (frameDeriv e i (direction he u) x, frameDeriv e i q x)))
    (fun p _ J => ?_)
    (fun x => turnPair (direction he u x, q x))
    (ae_of_all _ fun x v => turnPair_turnPair (dotProduct_direction_self he u (hu.2 x)) (hq1 x) v)
    KL.toLinearMap hKL KX hKX (ae_of_all _ fun x J => rfl)
    (fun p hp' => ae_of_all _ fun x J => ?_) hy hz
  · rw [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_add ((boundedLinearization he u (c p) (hc p) +
        fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he) J)
        (a p • lpScale (frameVolume e) 4 (tripleIncl he J)),
      coeFn_withDefect (hc p) hD J,
      Lp.coeFn_smul (a p) (lpScale (frameVolume e) 4 (tripleIncl he J)),
      coeFn_lpScale 4 (tripleIncl he J), coeFn_tripleIncl he J] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, h5, tripleScale_tripleEquiv, map_add,
      map_smul]
  · have h4 : ∀ v : V₈, scaleFunction 2⁻¹ (scaleFunction 4 (scaleFunction 2⁻¹ v)) = v := fun v => by
      simp [← mul_assoc]
      norm_num
    have hh := halved_turn hu hdir hq hq1 (hint p hp') x J
    simp only [map_add, map_smul, h4]
    exact congrArg (· + _) hh

/-- **The flow between turned configurations with the whole defect and multiples of the fourfold
scaling of the function is even**: halved, these multiples are scalars, which commute with the
turn. -/
theorem even_segmentFlow_turned_shift
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : Set Y} (hC : Convex ℝ C)
    {c : Y → M → C₇} (hc : ∀ p, MemLp (linearizationField he u (c p)) ∞ (frameVolume e))
    (hturn : ∀ p ∈ C, IsTurnedPiece he u q (c p)) (a : Y → ℝ)
    (hS : ContinuousOn (fun p => boundedLinearization he u (c p) (hc p) +
      fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he +
        a p • (lpScale (frameVolume e) 4 ∘L tripleIncl he)) C) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ p ∈ C, SpectralFlow.GapResolvent (tripleIncl he)
      (boundedLinearization he u (c p) (hc p) +
        fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he +
          a p • (lpScale (frameVolume e) 4 ∘L tripleIncl he)) g)
    {y z : Y} (hy : y ∈ C) (hz : z ∈ C) :
    Even (SpectralFlow.segmentFlow (tripleIncl he) (fun p => boundedLinearization he u (c p) (hc p)
      + fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he +
        a p • (lpScale (frameVolume e) 4 ∘L tripleIncl he)) y z) :=
  even_segmentFlow_intertwined_shift hu hq hq1 hdn hdq hD hC hc
    (fun p hp x => (hturn p hp).mul_imQ x) a hS hg hgap hy hz

/-- **The flow between turned configurations with the whole defect is even**, along a convex set
of them with a gap, when the direction and the field have bounded derivatives. -/
theorem even_segmentFlow_turned
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : Set Y} (hC : Convex ℝ C)
    {c : Y → M → C₇} (hc : ∀ p, MemLp (linearizationField he u (c p)) ∞ (frameVolume e))
    (hturn : ∀ p ∈ C, IsTurnedPiece he u q (c p))
    (hS : ContinuousOn (fun p => boundedLinearization he u (c p) (hc p) +
      fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he) C) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ p ∈ C, SpectralFlow.GapResolvent (tripleIncl he)
      (boundedLinearization he u (c p) (hc p) +
        fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he) g)
    {y z : Y} (hy : y ∈ C) (hz : z ∈ C) :
    Even (SpectralFlow.segmentFlow (tripleIncl he) (fun p => boundedLinearization he u (c p) (hc p)
      + fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he) y z) := by
  have h := even_segmentFlow_turned_shift hu hq hq1 hdn hdq hD hC hc hturn (fun _ => 0)
    (hS.congr fun p _ => by simp) hg (fun p hp => by simpa using hgap p hp) hy hz
  simpa using h

end SeibergWitten.Cylinder

end
