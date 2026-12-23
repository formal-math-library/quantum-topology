/-
The signs of the borders which orient critical points of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MovedPoints
import Canon.Lemmas.MonopoleFloer.Signs.PointDegrees

/-!
# Signs of the orientations of critical points

A border orients a critical point of the blow-up, on the boundary as well.  For signs over the
cylinder in normal form it has one sign for all small weights, and its gauge transforms have the
same sign.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_pointSign`
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Manifold MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr_coe)
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {γ γ' : EReal → BlownUp D.Slice}
  {K K' N N' : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B B' : C(EReal × EReal, D.TripleTerm)} {a a' : EReal}

private theorem turnFields_haveOperators {s : ℝ} (h : HaveOperators D.perturbation γ hn s K)
    (h' : HaveOperators D.perturbation γ' hn s K') (g : D.turns) {x : D.Point} (hγ : γ a = x.1)
    (hγ' : γ' a' = (g • x).1) (v : FrameFields D.isLocalFrameOn SpinorPair) :
    K' a' (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g) v) -
        freeOperator hn (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g) v) =
      turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g) (K a v - freeOperator hn v) := by
  refine FrameFields.ext' ?_
  rw [← h' a', coe_turnFields, coe_turnFields, ← h a, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, hγ, hγ', Point.coe_smul, deformedHessian_gauge D.contMDiff_field
      D.field_ne_zero D.isTame (coe_mem_gaugeGroup g) x.2.1 (isSmoothExtended_symm v.contMDiff)]

/-- **Gauge transformations of critical points** carry the switched operators along. -/
theorem carriesTerm_point (h : AreSwitchedTerms hT D.perturbation γ K N k B)
    (h' : AreSwitchedTerms hT D.perturbation γ' K' N' k' B') (g : D.turns) {x : D.Point}
    (hγ : γ a = x.1) (hγ' : γ' a' = (g • x).1) (t : EReal) :
    CarriesTerm (-freeOperator hn) (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g))
      (B (t, a)) (B' (t, a')) := by
  intro v
  have h1 := turnFields_haveOperators h.haveOperators_zero h'.haveOperators_zero g hγ hγ' v
  have h2 := turnFields_haveOperators h.haveOperators_one h'.haveOperators_one g hγ hγ' v
  have h3 (K N T : FrameFields D.isLocalFrameOn SpinorPair) (s : ℝ) : K + s • (N - K) + -T =
      (1 - s) • (K - T) + s • (N - T) := by module
  rw [h.isSquareTerm.apply_coe, h'.isSquareTerm.apply_coe, ← Completion.coe_add,
    ← Completion.coe_add, completionCongr_coe]
  refine congrArg _ ((h3 _ _ _ _).trans (Eq.trans ?_ (congrArg _ (h3 _ _ _ _)).symm))
  rw [map_add, map_smul, map_smul, ← h1, ← h2]

/-- The late limit at a critical point after small weights. -/
theorem eventually_moved_one_eq
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (h : AreSwitchedTerms hT D.perturbation γ K N k B) {x : D.Point} (hγ : γ a = x.1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), PointLabel.moved δ 1 (.inl x) = D.sliceTerms B δ (⊤, a) := by
  filter_upwards [eventually_moved_eq hD x] with δ hx
  rw [hx, sliceTerms_top_point h hγ, Icc.coe_one, one_mul]

/-- Operators that orient a point have the sign plus or minus one. -/
private theorem eventually_isSigned (h : AreSwitchedTerms hT D.perturbation γ K N k B)
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {τ : D.PointLabel → D.PointLabel → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)} {ς : ℝ → D.PointLabel → D.PointLabel →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved δ 1) (t.moved δ 1)) D.jetTurns
        D.lpTurns (range .inr) τ (ς δ)) {x : D.Point} (hγ : γ ⊥ = x.1)
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation x.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (β : D.ComplexTerm), β.1 = D.sliceTerms B δ (⊥, ⊥) →
      ∃ m : ℤ, m * m = 1 ∧ IsSigned hδ (D.cylinderOperator B δ 0 ⊥)
        ((ς δ (.inl x) (.inr β)).carried D.pairJets D.pairLp) f m := by
  rw [← hγ, ← switchedOperator_zero_bot] at hf
  have h1 := eventually_exists_isSigned h.haveOperators_zero h.haveOperators_one h.isSquareTerm
    h.adjoint_apply 0 ⊥ hf
  filter_upwards [h1, eventually_moved_one_eq hD h hγ] with δ h1 h3 hδ β hβ
  obtain ⟨m, hm⟩ := h1 hδ ((ς δ (.inl x) (.inr β)).carried D.pairJets D.pairLp)
  refine ⟨m, ?_, hm⟩
  have h2 := areSigns_carried (isInvertible_line_moved hD δ 1) (hς δ)
  have h4 (l : Filter ℝ) : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  exact hm.hasSign.mul_self (h2.orients (.inl x) (.inr β)) (cylinderOperator_mem
    (tendsto_coe_add_atTop EReal.zero_ne_bot) (h4 _) (tendsto_coe_add_atBot EReal.zero_ne_top)
      (h4 _) h3 hβ)

/-- The transform of a border has the same sign. -/
private theorem isSigned_smul (h : AreSwitchedTerms hT D.perturbation γ K N k B)
    (h' : AreSwitchedTerms hT D.perturbation γ' K' N' k' B') {δ : ℝ} (hδ : 0 < δ)
    {τ ς : D.PointLabel → D.PointLabel → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved δ 1) (t.moved δ 1)) D.jetTurns
        D.lpTurns (range .inr) τ ς) {x : D.Point} (g : D.turns)
    (ha : ∀ t : ℝ, t + a = a) (ha' : ∀ t : ℝ, t + a' = a') (hγ : γ a = x.1)
    (hγ' : γ' a' = (g • x).1)
    (hx : PointLabel.moved δ 1 (.inl x) = D.sliceTerms B δ (⊤, a)) {β β' : D.ComplexTerm}
    (hβ : β.1 = D.sliceTerms B δ (⊥, a)) (hβ' : β'.1 = D.sliceTerms B' δ (⊥, a'))
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {m : ℤ}
    (hf : IsSigned hδ (D.cylinderOperator B δ 0 a)
      ((ς (.inl x) (.inr β)).carried D.pairJets D.pairLp) f m) :
    IsSigned hδ (D.cylinderOperator B' δ 0 a')
      ((ς (.inl (g • x)) (.inr β')).carried D.pairJets D.pairLp)
      (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) m := by
  have hc := carriesTerm_point h h' g hγ hγ'
  have h2 := isSigned_gaugePath hς g ha ha' (fun t => hc t) hδ (y := .inr β) hx hβ hf
  have h3 : g • β = β' := Sum.inr_injective (smul_complexTerm_eq g (hc ⊥) hβ hβ')
  exact h3 ▸ h2

/-- The border `f` orients the critical point `x` with the sign `m` for the signs `ς δ` after small
weights `δ`, and so do the gauge transforms. -/
def HasPointSign (hT : SolvableOperator (freeOperator hn)) (U : Ultrafilter ℝ)
    (ς : ℝ → D.PointLabel → D.PointLabel → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)) (x : D.Point)
    (f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)) (m : ℤ) : Prop :=
  ∀ (g : D.turns) {γ : EReal → BlownUp D.Slice}
    {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B : C(EReal × EReal, D.TripleTerm)},
    AreSwitchedTerms hT D.perturbation γ K N k B → ∀ {a : EReal}, (∀ t : ℝ, t + a = a) →
    γ a = (g • x).1 → ∀ᶠ δ in (U : Filter ℝ), ∀ (hδ : 0 < δ) (β : D.ComplexTerm),
      β.1 = D.sliceTerms B δ (⊥, a) → IsSigned hδ (D.cylinderOperator B δ 0 a)
        ((ς δ (.inl (g • x)) (.inr β)).carried D.pairJets D.pairLp)
        (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
          (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) m

/-- **The sign of the orientation of a critical point** is the same for all weights which belong to
an ultrafilter, and the gauge transforms have this sign, too. -/
theorem exists_pointSign (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (hT : SolvableOperator (freeOperator hn)) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    {τ : D.PointLabel → D.PointLabel → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)} {ς : ℝ → D.PointLabel → D.PointLabel →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved δ 1) (t.moved δ 1)) D.jetTurns
        D.lpTurns (range .inr) τ (ς δ)) (x : D.Point)
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation x.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∃ m : ℤ, m * m = 1 ∧ HasPointSign hT U ς x f m := by
  obtain ⟨K₀, N₀, k₀, B₀, h₀⟩ :=
    exists_areSwitchedTerms_point D.contMDiff_field D.field_ne_zero D.isTame hT x.2.1
  have h2 := exists_sign_of_eventually Subtype.val_injective (eventually_isSigned h₀ hD hς rfl hf)
    (eventually_exists_complexTerm h₀ ⊥) hU
  obtain ⟨m, hm, h2⟩ := h2
  refine ⟨m, hm, fun g γ K N k B h a ha hγ => ?_⟩
  filter_upwards [h2, hU (eventually_moved_one_eq hD h₀ (a := ⊥) rfl),
    hU (eventually_exists_complexTerm h₀ ⊥)] with δ h2 hx h3 hδ β hβ
  obtain ⟨β₀, hβ₀⟩ := h3
  exact isSigned_smul h₀ h hδ (hς δ) g (fun t => EReal.add_bot _) ha rfl hγ hx hβ₀ hβ
    (h2 hδ β₀ hβ₀)

end FurtherProofs.MonopoleKnot.SliceDatum
