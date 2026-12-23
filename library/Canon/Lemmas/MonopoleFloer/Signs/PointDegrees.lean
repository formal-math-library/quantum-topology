/-
Parities of the framings of critical points of the blow-up and of trajectories between them.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingTrajectories
import Canon.Lemmas.MonopoleFloer.Reducible.Framing
import Canon.Lemmas.MonopoleFloer.Signs.PointOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TermDegrees
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Signs.PointDegrees.Basic

/-!
# Degrees of critical points

The operators of the critical points of the blow-up have degrees modulo two, as they are limits of
operators over the cylinder.  The degree of a point, on the boundary as well, is the parity of the
framings that orient it, and the parity of a border along a trajectory is the sum of the degrees of
the two ends.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsDegree.eq_framing_point`: **framings of points**.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsDegree.apply_smul_point`: gauge transformations.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsDegree.eq_border`: **borders along trajectories**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace MonopoleFloer Module
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {d : D.InvertibleTerm → ZMod 2} (hd : D.IsDegree d)

include hd

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, D.TripleTerm)}

/-- **The parity of a framing** of a switched operator is the sum of the degrees of its limits after
each small weight. -/
theorem IsDegree.eventually_eq (h : AreSwitchedTerms hT D.perturbation γ K N k B) {p q : EReal}
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (switchedOperator D.isLocalFrameOn D.field D.perturbation γ p q)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) {z z' : EReal × EReal}
    (hz : Tendsto (fun t : ℝ => ((t : EReal) + p, (t : EReal) + q)) atBot (𝓝 z))
    (hz' : Tendsto (fun t : ℝ => ((t : EReal) + p, (t : EReal) + q)) atTop (𝓝 z')) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s t : D.InvertibleTerm, s.1 = D.sliceTerms B δ z →
      t.1 = D.sliceTerms B δ z' → ((f.m + f.n : ℕ) : ZMod 2) = d s + d t := by
  filter_upwards [eventually_exists_isSigned h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply p q hf, self_mem_nhdsWithin] with δ h1 hδ s t hs ht
  obtain ⟨_, -, S, hS, -⟩ := h1 hδ ⟨fun _ => 0⟩
  have h2 := hS.toHasVectors.corner_eq.trans ((cylinderOperator_eq D B δ p q).trans
    (congrArg (D.pairs.evolution slicePairSymbol) (weightedTerm_diagonal
      (Ψ := D.metric.earlyEnd) (F := D.pairs) (U := D.sectionEquiv) (B := B) δ p q)))
  have h3 {l : Filter ℝ} {z : EReal × EReal}
      (h : Tendsto (fun t : ℝ => ((t : EReal) + p, (t : EReal) + q)) l (𝓝 z)) :
      Tendsto (diagonal (D.sliceTerms B δ) p q) l (𝓝 (D.sliceTerms B δ z)) :=
    ((D.sliceTerms B δ).continuous.tendsto z).comp h
  exact hd.eq_of_corner_eq (hs ▸ h3 hz) (ht ▸ h3 hz') h2 hS.isInvertible

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

/-- Small weights do not change the degree of a critical point. -/
theorem IsDegree.eventually_eq_point (h : AreSwitchedTerms hT D.perturbation γ K N k B) {a : EReal}
    {c : D.Point} (hc : γ a = c.1) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ s : D.InvertibleTerm,
      s.1 = D.sliceTerms B δ (⊤, a) ∧
        d s = d ⟨PointLabel.term (.inl c), isInvertible_line_point hD _⟩ := by
  obtain ⟨g, hg, h1⟩ := exists_isInvertible_line_sub hD c
  filter_upwards [Ioc_mem_nhdsGT hg] with δ hδ
  have h2 (z : unitInterval) := h1 (z * δ) (by
    rw [abs_of_nonneg (mul_nonneg z.2.1 hδ.1.le)]
    exact (mul_le_of_le_one_left hδ.1.le z.2.2).trans hδ.2)
  have h3 : Continuous fun z : unitInterval =>
      D.pointTerm c.1 - ((z : ℝ) * δ) • .id ℝ _ := by fun_prop
  have h4 := (hd.isLocallyConstant.comp_continuous
    (h3.subtype_mk h2)).apply_eq_of_preconnectedSpace 1 0
  refine ⟨⟨_, h2 1⟩, ?_, h4.trans (congrArg d (Subtype.ext ?_))⟩
  · rw [sliceTerms_top_point h hc]
    simp
  · simp [PointLabel.term]

/-- **The parity of a framing of a critical point** is the degree of the point. -/
theorem IsDegree.eq_framing_point (c : D.Point)
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation c.1)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ((f.m + f.n : ℕ) : ZMod 2) = d ⟨PointLabel.term (.inl c), isInvertible_line_point hD _⟩ := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨K, N, k, B, h⟩ := exists_areSwitchedTerms_point D.contMDiff_field D.field_ne_zero D.isTame
    (solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn) c.2.1
  rw [← switchedOperator_zero_bot (γ := fun _ => c.1)] at hf
  have h1 (l : Filter ℝ) : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  obtain ⟨δ, h2, ⟨s, hs, hs0⟩, t, ht, htd⟩ := ((hd.eventually_eq h hf
    ((tendsto_coe_add_atBot EReal.zero_ne_top).prodMk_nhds (h1 _))
      ((tendsto_coe_add_atTop EReal.zero_ne_bot).prodMk_nhds (h1 _))).and
        ((hd.eventually_eq_zero h ⊥).and (hd.eventually_eq_point hD h (a := ⊥) rfl))).exists
  rw [h2 s t hs ht, hs0, htd, zero_add]

/-- Gauge transformations keep the degrees of critical points. -/
theorem IsDegree.apply_smul_point (g : D.turns) (c : D.Point) :
    d ⟨PointLabel.term (.inl (g • c)), isInvertible_line_point hD _⟩ =
      d ⟨PointLabel.term (.inl c), isInvertible_line_point hD _⟩ := by
  obtain ⟨f, hf⟩ : ∃ f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice),
      f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation c.1) (weightedPaths D.Slice)
        (weightedPaths D.Slice) (evalForms D.Slice) := by
    by_cases h0 : c.1.radius = 0
    · exact exists_isFraming_endOperator_reducible D.contMDiff_field D.field_ne_zero D.isTame
        (hD.1 _ c.2) h0
    · exact exists_isFraming_endOperator (hD.1 _ c.2) h0
  have h1 := hd.eq_framing_point hD c hf
  have h2 := hd.eq_framing_point hD (g • c) (isFraming_endOperator_gauge D.contMDiff_field
    D.field_ne_zero D.isTame (coe_mem_gaugeGroup g) c.2.1 hf)
  exact h2.symm.trans h1

/-- **The parity of a border along a trajectory** is the sum of the degrees of its ends. -/
theorem IsDegree.eq_border
    {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
    {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ)
    {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
    {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hβ : β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ((β.m + β.n : ℕ) : ZMod 2) = d ⟨PointLabel.term (.inl x), isInvertible_line_point hD _⟩ +
      d ⟨PointLabel.term (.inl y), isInvertible_line_point hD _⟩ := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨K, N, k, B, h⟩ := exists_areSwitchedTerms_of_isTrajectory D.contMDiff_field
    D.field_ne_zero D.isTame (solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero
      hn) hγ x.2 y.2 h₀ h₁
  have h2 (l : Filter ℝ) : Tendsto (fun t : ℝ => (t : EReal) + ⊤) l (𝓝 ⊤) :=
    tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm
  obtain ⟨δ, h3, ⟨s, hs, hsd⟩, t, ht, htd⟩ := ((hd.eventually_eq h (p := ⊤) (q := 0)
    ((congrArg (fun P => β.IsFraming P _ _ _) switchedOperator_top_zero).mpr hβ)
    ((h2 _).prodMk_nhds (tendsto_coe_add_atBot EReal.zero_ne_top))
      ((h2 _).prodMk_nhds (tendsto_coe_add_atTop EReal.zero_ne_bot))).and
        ((hd.eventually_eq_point hD h (a := ⊥) rfl).and
          (hd.eventually_eq_point hD h (a := ⊤) rfl))).exists
  rw [h3 s t hs ht, hsd, htd]

end FurtherProofs.MonopoleKnot.SliceDatum
