/-
The operators of critical points of the blow-up as limits of operators over the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingPoints
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms
import Canon.Lemmas.MonopoleFloer.Signs.PointLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceSigns

/-!
# Operators of critical points over the cylinder

The operator of a critical point of the blow-up is one of Dirac type up to a bounded term of order
zero, on the boundary as well.  Gauge transformations carry these terms to each other.  If the
perturbation is admissible, the constant equations over the cylinder are invertible, and they stay
so after small weights.  So the operators over the cylinder with such limits have signs in normal
form.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isPointTerm`: the term of a critical point.
* `FurtherProofs.MonopoleKnot.SliceDatum.carriesTerm_smul_point`: gauge transformations.
* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_line_point`: constant equations.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isPointLine`: **signs in normal form** exist.
-/

open scoped Manifold ContDiff
open Set Filter Module Manifold MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (HasGap switchTime)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

include hu hu0 hq

/-- **The late limits at non-degenerate points** have a gap. -/
theorem hasGap_of_areSwitchedTerms {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp Y}
    {K N : EReal → End ℝ (FrameFields he SpinorPair)}
    {k : EReal → EReal → End ℝ (FrameFields he SpinorPair)}
    {B : C(EReal × EReal, Completion (FrameFields he SpinorPair) →L[ℝ]
      Completion (FrameFields he SpinorPair))} (h : AreSwitchedTerms hT q γ K N k B) {a : EReal}
    (ha : IsNondegenerate he u q (γ a)) : HasGap (freeOperator hn) 0 (B (⊤, a)) := by
  have hB (v : FrameFields he SpinorPair) : B (⊤, a) v = K a v :=
    (h.isSquareTerm.apply_coe ⊤ a v).trans (by
      rw [show switchTime ⊤ = 0 from rfl, zero_smul, add_zero])
  refine ⟨K a, k ⊤ a, hB, h.adjoint_apply ⊤ a, fun m τ x y hm => ?_⟩
  obtain rfl := abs_nonpos_iff.1 hm
  refine eq_zero_of_isWeakEigenvector hu hu0 hq ha (h.haveOperators_zero a)
    fun v w => ?_
  rw [← Completion.inner_coe, ← hB, ← ContinuousLinearMap.adjoint_inner_right, h.adjoint_apply,
    Completion.inner_coe]

/-- **The switched terms at a single point** of the blow-up, also on the boundary. -/
theorem exists_areSwitchedTerms_point (hT : SolvableOperator (freeOperator hn)) {c : BlownUp Y}
    (hc : IsConfiguration e c) : ∃ K N k B, AreSwitchedTerms hT q (fun _ => c) K N k B := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h := exists_haveOperators_of_isConvergingFamily (hT := hT) hu hu0 hq (fun _ => hc)
    (fun n => .const _) (.const _)
  obtain ⟨K, hK, h0⟩ := h 0
  obtain ⟨N, hN, h1⟩ := h 1
  obtain ⟨k', B, hB, hB'⟩ := exists_isSquareTerm hK hN isConverging_switchTime
  exact ⟨K, N, k', B, h0, h1, hB, hB'⟩

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- A weight on the other side of an isometry. -/
private theorem termCongr_sub_smul {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')
    (b : Completion S →L[ℝ] Completion S) (δ : ℝ) :
    termCongr U (b - δ • .id ℝ _) = termCongr U b - δ • .id ℝ _ := by
  rw [map_sub, map_smul]
  exact congrArg (fun x => termCongr U b - δ • x)
    (ContinuousLinearMap.ext fun x => (completionCongr U).apply_symm_apply x)

/-- Terms of order zero in operators which are carried to each other. -/
private theorem carriesTerm_of_forall {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A : End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {b b' : Completion S →L[ℝ] Completion S}
    (h : ∀ v : S, ∃ w : S, b v = (w - A v : S) ∧ b' (U v) = (U w - A (U v) : S)) :
    CarriesTerm A U b b' := fun v => by
  obtain ⟨w, h1, h2⟩ := h v
  rw [h1, h2, ← Completion.coe_add, ← Completion.coe_add, sub_add_cancel, sub_add_cancel,
    completionCongr_coe]

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)}

/-- The late limits of switched terms are the operators of the points. -/
theorem _root_.FurtherProofs.MonopoleKnot.AreSwitchedTerms.isPointTerm
    {γ : EReal → BlownUp D.Slice} {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair))}
    (h : AreSwitchedTerms hT D.perturbation γ K N k B) (a : EReal) :
    D.IsPointTerm (γ a) (termCongr D.sectionEquiv (B (⊤, a))) := fun v => by
  refine ⟨K a v - freeOperator hn v, ?_, ?_⟩
  · rw [← h.haveOperators_zero a v]
    simp [deformedHessian]
  · have h1 : switchTime ⊤ = 0 := rfl
    rw [← completionCongr_coe, termCongr_apply, h.isSquareTerm.apply_coe, h1, zero_smul, add_zero,
      completionCongr_coe, map_sub, sectionEquiv_freeOperator, sub_neg_eq_add, add_sub_cancel_right]

/-- The part of order zero is unique. -/
theorem IsPointTerm.eq {c : BlownUp D.Slice} {β β' : D.ZeroTerm} (h : D.IsPointTerm c β)
    (h' : D.IsPointTerm c β') : β = β' :=
  eq_of_forall_coe (D.sectionEquiv.surjective.forall.2 fun v => by
    obtain ⟨w, hw, h1⟩ := h v
    obtain ⟨w', hw', h2⟩ := h' v
    rw [h1, h2, FrameFields.ext' (hw.trans hw'.symm)])

/-- The part of order zero exists at critical points. -/
theorem exists_isPointTerm (c : D.Point) : ∃ β, D.IsPointTerm c.1 β := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨K, N, k, B, h⟩ := exists_areSwitchedTerms_point D.contMDiff_field D.field_ne_zero D.isTame
    (solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn) c.2.1
  exact ⟨_, h.isPointTerm ⊤⟩

theorem isPointTerm_pointTerm (c : D.Point) : D.IsPointTerm c.1 (D.pointTerm c.1) := by
  rw [pointTerm, dif_pos (exists_isPointTerm c)]
  exact (exists_isPointTerm c).choose_spec

/-- **Gauge transformations carry the operators of points** to each other. -/
theorem IsPointTerm.carriesTerm (g : D.turns) {c : BlownUp D.Slice}
    (hc : IsConfiguration D.frame c) {β β' : D.ZeroTerm} (h : D.IsPointTerm c β)
    (h' : D.IsPointTerm (c.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)) β') :
    CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g) β β' := by
  refine carriesTerm_of_forall (D.sectionEquiv.surjective.forall.2 fun v => ?_)
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨w, hw, h1⟩ := h v
  obtain ⟨w', hw', h2⟩ := h' (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g) v)
  obtain rfl : w' = turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g) w := by
    refine FrameFields.ext' (hw'.trans ?_)
    rw [coe_turnFields, coe_turnFields, LinearEquiv.symm_apply_apply, hw,
      LinearEquiv.symm_apply_apply, extendedHessian_gauge D.contMDiff_field D.field_ne_zero
        D.isTame (coe_mem_gaugeGroup g) hc (isSmoothExtended_symm v.contMDiff).2]
  rw [sectionEquiv_turnFields, sectionEquiv_turnFields] at h2
  exact ⟨_, h1, h2⟩

/-- **Gauge transformations carry the limits** to each other. -/
theorem carriesTerm_smul_point (g : D.turns) (s : D.PointLabel) :
    CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g) s.term
      (g • s).term :=
  match s with
  | .inl c => (isPointTerm_pointTerm c).carriesTerm g c.2.1 (isPointTerm_pointTerm (g • c))
  | .inr β => carriesTerm_smul g (.inr β : D.Label)

/-- No gauge transformation but one fixes a point of the blow-up. -/
theorem Point.eq_one_of_smul_eq {g : D.turns} {c : D.Point} (h : g • c = c) : g = 1 :=
  Subtype.ext <| funext fun y => Circle.ext <| congrFun (eq_one_of_gaugeField_eq
    (he := D.isLocalFrameOn) (u := D.field) (x := (c.1.form, c.1.spinor)) (coe_mem_gaugeGroup g)
      (fun h => by simpa [show c.1.spinor = 0 from h] using c.2.1.2.2)
        (congrArg (fun c : D.Point => (c.1.form, c.1.spinor)) h)) y

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

include hD

/-- **The operators of critical points stay invertible** over the cylinder after small weights. -/
theorem exists_isInvertible_line_sub (c : D.Point) : ∃ g > 0, ∀ δ : ℝ, |δ| ≤ g →
    (D.line (.const ℝ (D.pointTerm c.1 - δ • .id ℝ _))).IsInvertible := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  obtain ⟨K, N, k, B, h⟩ := exists_areSwitchedTerms_point D.contMDiff_field D.field_ne_zero D.isTame
    hT c.2.1
  obtain ⟨g, hg, h1⟩ := (hasGap_of_areSwitchedTerms D.contMDiff_field D.field_ne_zero D.isTame h
    (a := ⊤) (hD.1 c.1 c.2)).exists_pos hT.toRegularOperator
  refine ⟨g, hg, fun δ hδ => (isInvertible_line_iff _).2 ?_⟩
  rw [← (h.isPointTerm ⊤).eq (isPointTerm_pointTerm c), ← termCongr_sub_smul]
  exact h1.isInvertible_evolution_const D.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol (fun v => by
      rw [sectionEquiv_freeOperator, LinearMap.neg_apply]) hT.toRegularOperator hδ

/-- **The operators over the cylinder are invertible** at all limits. -/
theorem isInvertible_line_point (s : D.PointLabel) : (D.line (.const ℝ s.term)).IsInvertible := by
  match s with
  | .inl c =>
    obtain ⟨g, hg, h⟩ := exists_isInvertible_line_sub hD c
    have h1 := h 0 (abs_zero.trans_le hg.le)
    rwa [zero_smul, sub_zero] at h1
  | .inr β => exact β.2.2

/-- The normal form for an end of any sign. -/
private theorem exists_isNormalLine_point (ε : ℝ) (hε : ε * ε = 1) :
    ∃ ρ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts ε hε a)
      (fun s t : D.PointLabel => D.lines ε hε s.term t.term) D.jetTurns D.lpTurns (range .inr)
      (fun _ _ => complexSigns D.jetsI D.lpI) ρ := by
  refine MetricBundle.exists_isNormalLine (Ψ := D.metric.cylinderEnd ε hε)
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    D.isIdentification_pairs (A := D.jetsI) (A' := D.lpI) (Y := fun _ => pairI)
    (Y' := fun _ => pairI) coeFn_jetValue_jetsI coeFn_lpI
    jetsI_comp_jetsI lpI_comp_lpI (𝓛 := D.PointLabel) (β := PointLabel.term)
    (isInvertible_line_point hD) (isLineAction ε hε carriesTerm_smul_point) (C := range .inr)
    (range_nonempty _) ?_ ?_ (fun g => turnJets_jetsI (D.constantTurn g))
    (fun g => turnLp_lpI (D.constantTurn g)) ?_
  · rintro g _ ⟨β, rfl⟩
    exact ⟨g • β, rfl⟩
  · rintro _ ⟨β, rfl⟩
    exact line_comp_jetsI β.2.1
  · rintro (c | β) hs g hg
    · rw [Point.eq_one_of_smul_eq (Sum.inl_injective hg)]
      exact ⟨map_one _, map_one _, one_smul _⟩
    · exact (hs ⟨β, rfl⟩).elim

/-- **Signs in normal form exist** for the critical points of the blow-up. -/
theorem exists_isPointLine : ∃ ρ, D.IsPointLine ρ :=
  exists_isNormalLine_point hD (-1) (by norm_num)

end FurtherProofs.MonopoleKnot.SliceDatum
