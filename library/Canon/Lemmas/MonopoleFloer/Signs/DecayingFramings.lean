/-
Borders of the linearised equation along a trajectory on paths which decay at both ends.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Homology
import Canon.Lemmas.MonopoleFloer.Signs.Kernel
import Canon.Lemmas.MonopoleFloer.Signs.PointOperators

/-!
# Framings on decaying paths

The linearised equation with gauge fixing along a trajectory of the blow-up acts on the paths which
decay at late times.  Its solutions decay at both ends if the right-hand side does: this is shown
at late times, and then for the trajectory run backwards.  So a border with decaying vectors frames
the equation if and only if it does so on the paths which decay at both ends.

## Main results

* `MonopoleFloer.gains_decayingPaths`: **solutions decay** with the right-hand side.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isGappedTerm`: the terms of order zero along a
  trajectory.
* `FurtherProofs.MonopoleKnot.SliceDatum.isFraming_decayingPaths_iff`: **framings**.
-/

open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction
open Filter Manifold Module MonopoleFloer Set UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (exists_orientedFrame isLocalFrameOn_neg_fun)
open SeibergWitten (contMDiff_direction direction)
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

section Reverse

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {w : ExtendedPath Y}

/-- Paths decay at both ends if they decay late in both directions of time. -/
theorem mem_decayingPaths_iff :
    w ∈ decayingPaths Y ↔ w ∈ slowPaths Y 0 ∧ reverseExtended w ∈ slowPaths Y 0 := by
  refine ⟨fun h => ⟨h.1, (reverseExtended_mem_decayingPaths h).1⟩, fun ⟨h, h'⟩ =>
    ⟨h, ?_, ⟨?_, h'.2.1.2⟩, ?_, ?_⟩⟩
  · simpa [reverseExtended, oppositeExtended] using h'.1.neg
  · simpa [reverseExtended, oppositeExtended, oppositeField] using h'.2.1.1.neg
  · simpa [reverseExtended, oppositeExtended, oppositeField] using h'.2.2.1
  · simpa [reverseExtended, oppositeExtended, oppositeField] using h'.2.2.2

/-- Slow paths grow less than every exponential if they are run backwards. -/
private theorem reverseExtended_mem_slowPaths (hw : w ∈ slowPaths Y 0) {δ : ℝ} (hδ : δ < 0) :
    reverseExtended w ∈ slowPaths Y δ := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 (t : ℝ) (y : Y) : |(reverseExtended w t).1 y| + ‖(reverseExtended w t).2.1 y‖ +
      ‖(reverseExtended w t).2.2 y‖ = |(w (-t)).1 y| + ‖(w (-t)).2.1 y‖ + ‖(w (-t)).2.2 y‖ := by
    simp [reverseExtended, oppositeExtended, oppositeField]
  obtain ⟨r, hr, C, hC⟩ := hw.2.2.1
  obtain ⟨D, hD⟩ := hw.2.2.2 (-(δ / 2)) (by linarith)
  refine ⟨(hw.1.comp h1).neg, ⟨(hw.2.1.1.comp h1).neg, hw.2.1.2.comp h1⟩,
    ⟨δ / 2, by linarith, D, fun t ht y => ?_⟩, fun η hη => ⟨|C|, fun t ht y => ?_⟩⟩
  · exact (h2 t y).trans_le ((hD (-t) (neg_nonpos.2 ht) y).trans_eq (by ring_nf))
  · exact (h2 t y).trans_le ((hC (-t) (neg_nonneg.2 ht) y).trans (mul_le_mul (le_abs_self C)
      (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (abs_nonneg C)))

end Reverse

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' h₀ h₁

/-- **Late**, solutions decay with the right-hand side. -/
private theorem mem_slowPaths_zero {w : ExtendedPath Y} (hw : ∀ δ < 0, w ∈ slowPaths Y δ)
    (h : pathOperator he u q γ (fun _ => 0) w ∈ slowPaths Y 0) : w ∈ slowPaths Y 0 := by
  obtain ⟨o, e, rfl⟩ := exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨B₀, K, B, -, hB, hK, -⟩ :=
    exists_isGappedTerm_of_isTrajectory hu hu0 hq hγ hc hc' h₀ h₁ hT
  obtain ⟨B₁, -, Q', hB₁, -, hQ', hgap⟩ := hB.exists_tendsto_atTop
  have hQ (x : Completion (FrameFields e.isFrame SpinorPair))
      (v : FrameFields e.isFrame SpinorPair) :
      ⟪B₁ x, (v : Completion (FrameFields e.isFrame SpinorPair))⟫ =
        ⟪x, (Q' v : Completion (FrameFields e.isFrame SpinorPair))⟫ := by
    rw [← hQ', ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨η, hη, h1⟩ := exists_slowSections_eq hu hu0 hT B₀
  obtain ⟨s, hs, h2⟩ := hT.toRegularOperator.exists_isBigO_atTop hQ hgap
  have hs0 : -s < 0 := neg_lt_zero.2 hs
  let v : slowPaths Y (-s) := ⟨w, hw _ hs0⟩
  let f : slowPaths Y 0 := ⟨_, h⟩
  have hv := hB.isOrderZero.isWeak
    ((pathOperator_eq_iff hu hu0 hK v ⟨f, slowPaths_le hs0.le f.2⟩).1 rfl)
  have hcont {δ : ℝ} (v : slowPaths Y δ) : Continuous fun t =>
      (slowSections e.isFrame δ v t : Completion (FrameFields e.isFrame SpinorPair)) := by
    simpa only [hT.embed_zero] using
      (isJetScale_freeOperator hu hu0 hn hT).continuous_embed (isSmoothFamily_slowSections v) 0
  -- the square means of fields with exponential bounds
  have hO {p : ℝ → FrameFields e.isFrame SpinorPair} {C : ℝ} {a b : ℝ → ℝ} {l : Filter ℝ}
      (h : ∀ᶠ t in l, a t ≤ b t ∧ ∀ y, ‖p t y‖ ≤ C * Real.exp (a t)) :
      (fun t => (p t : Completion (FrameFields e.isFrame SpinorPair))) =O[l]
        fun t => Real.exp (b t) :=
    .of_bound (√((frameVolume e.toFun).real univ) * |C|) (h.mono fun t ht => by
      rw [Completion.norm_coe, Real.norm_eq_abs, Real.abs_exp, mul_assoc]
      exact norm_le_of_forall_norm_le (by positivity) fun y => (ht.2 y).trans
        (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ht.1) (Real.exp_pos _).le (abs_nonneg C)))
  obtain ⟨-, ⟨r, hr, C, hC⟩, -⟩ := (mem_range_slowSections_iff e.isFrame 0).1 ⟨f, rfl⟩
  obtain ⟨-, ⟨r', hr', C', hC'⟩, h3⟩ := (mem_range_slowSections_iff e.isFrame (-s)).1 ⟨v, rfl⟩
  obtain ⟨C₀, hC₀⟩ := h3 η hη
  have h4 := h2 hv B.continuous (hcont _) (hcont v) hB₁
    (hO ((eventually_ge_atTop 0).mono fun t ht => ⟨by nlinarith, hC' t ht⟩)) (min r s)
    (min_le_right r s) (hO ((eventually_ge_atTop 0).mono fun t ht =>
      ⟨by nlinarith [min_le_left r s], hC t ht⟩)) 0 (lt_min hr hs)
  obtain ⟨z, hz, -⟩ := h1 hB.isOrderZero hB.tendsto_atBot hB₁ hQ hgap hη le_rfl f _
    (mem_weightedBounded_of_isBigO (hcont v)
      (hO ((eventually_le_atBot 0).mono fun t ht => ⟨le_rfl, hC₀ t ht⟩)) h4) hv
  have h5 : z.1 = w := funext fun t => extendedSection.injective
    (congrArg DFunLike.coe (Completion.coe_injective _ (hz t)))
  exact h5 ▸ z.2

/-- **Solutions of the linearised equation** along a trajectory decay at both ends if the right-hand
side does. -/
theorem gains_decayingPaths :
    Gains (slowPaths Y 0) (decayingPaths Y) (pathOperator he u q γ fun _ => 0) := fun w hw h => by
  have h' := areOpposite_neg e u q
  have he' := isLocalFrameOn_neg_fun he
  refine mem_decayingPaths_iff.2 ⟨hw, mem_slowPaths_zero (he := he') (u := fun y => -u y)
    hu.neg_section (fun y => neg_ne_zero.2 (hu0 y)) (h'.isTame he he' hq)
    (h'.isTrajectory he he' hγ) (h'.isNondegenerate he he' hc') (h'.isNondegenerate he he' hc)
    (h'.tendsToPoint tendsto_neg_atBot_atTop h₁) (h'.tendsToPoint tendsto_neg_atTop_atBot h₀)
    (fun _ => reverseExtended_mem_slowPaths hw) ?_⟩
  rw [h'.pathOperator he he']
  exact neg_mem (reverseExtended_mem_decayingPaths h).1

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  {γ : ℝ → BlownUp D.Slice}
  (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ) {x y : D.Point}
  (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)

include hD hγ h₀ h₁

/-- **The terms of order zero along a trajectory** converge at both ends to operators with a gap. -/
theorem exists_isGappedTerm :
    ∃ (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field))
      (hT : SolvableOperator (freeOperator hn))
      (B₀ : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
        Completion (FrameFields D.isLocalFrameOn SpinorPair))
      (K : ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair))
      (B : ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
        Completion (FrameFields D.isLocalFrameOn SpinorPair)),
      IsGappedTerm hT 0 B₀ K B ∧ HasGap (freeOperator hn) 0 B₀ ∧
      (∀ t (v : FrameFields D.isLocalFrameOn SpinorPair), extendedSection
        (deformedHessian D.isLocalFrameOn D.field D.perturbation 0 (γ t)
          (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v)) ∧
      ∀ t, D.IsPointTerm (γ t) (termCongr D.sectionEquiv (B t)) := by
  have hn := contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  obtain ⟨K, N, k, B, h⟩ := exists_areSwitchedTerms_of_isTrajectory D.contMDiff_field
    D.field_ne_zero D.isTame hT hγ x.2 y.2 h₀ h₁
  have hgap {t : EReal} := hasGap_of_areSwitchedTerms D.contMDiff_field D.field_ne_zero D.isTame h
    (a := t)
  obtain ⟨Q, Q', hQ, hQ', hg⟩ := hgap (t := ⊤) (hD.1 y.1 y.2)
  have h2 : switchTime ⊤ = 0 := rfl
  exact ⟨hn, hT, B (⊤, ⊥), fun t => K t, diagonal B ⊤ 0, ⟨by
      simpa [h2] using h.isSquareTerm.isOrderZero ⊤ 0,
    tendsto_diagonal (by simp) (tendsto_coe_add_atBot EReal.zero_ne_top), B (⊤, ⊤), Q, Q',
    tendsto_diagonal (by simp) (tendsto_coe_add_atTop EReal.zero_ne_bot), hQ, hQ',
    fun τ x y => hg 0 τ x y abs_zero.le⟩, hgap (hD.1 x.1 x.2), fun t v => h.haveOperators_zero t v,
    fun t => by simpa [diagonal_apply] using h.isPointTerm t⟩

/-- **Framings of the linearised equation along a trajectory** with decaying vectors are those on
the paths which decay at both ends. -/
theorem isFraming_decayingPaths_iff {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hψ : ∀ j, β.ψ j ∈ decayingPaths D.Slice) :
    β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
        (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) ↔
      β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
        (decayingPaths D.Slice) (decayingPaths D.Slice) (evalForms D.Slice) := by
  have hg := gains_decayingPaths D.contMDiff_field D.field_ne_zero D.isTame hγ (hD.1 _ x.2)
    (hD.1 _ y.2) h₀ h₁
  refine ⟨fun h => hg.isFraming inf_le_left h hψ, fun h => ?_⟩
  obtain ⟨hn, hT, B₀, K, B, hB, ⟨Q, Q', hQ, hQ', -⟩, hK, -⟩ := exists_isGappedTerm hD hγ h₀ h₁
  obtain ⟨η₁, hη₁, h1⟩ := exists_isFredholm hT B₀ hQ hQ'
  obtain ⟨η₂, hη₂, h2⟩ := exists_realises hT B₀
  have hη := lt_min hη₁ hη₂
  have hφ := hasRates_weightExponent (min η₁ η₂) 0
  -- decaying paths are dense
  let i := Submodule.inclusion (inf_le_left : decayingPaths D.Slice ≤ slowPaths D.Slice 0)
  have h3 : IsSquareSpace (pathsCongr D.sectionEquiv (slowSections D.isLocalFrameOn 0 ∘ₗ i))
      (weightExponent (min η₁ η₂) 0) :=
    { isSquareSpace_decayingPaths with
      memLp := fun v => (isSquareSpace_slowSections hη hφ).memLp (i v) }
  exact (h2 0 K B hB _ hη (min_le_right _ _) hφ _
    (isLinearMap_pathOperator D.contMDiff_field D.field_ne_zero hK)
      (pathOperator_eq_iff D.contMDiff_field D.field_ne_zero hK)).isFraming_of_le
        (h1 0 K B hB _ hη (min_le_left _ _) hφ) hg inf_le_left
          (h3.weakSpaces hφ.contDiff).denseRange_value (fun l hl => ⟨fun v w =>
            (isLinearMap_of_mem_evalForms hl).map_add v w, fun c v =>
              (isLinearMap_of_mem_evalForms hl).map_smul c v⟩) h

end FurtherProofs.MonopoleKnot.SliceDatum
