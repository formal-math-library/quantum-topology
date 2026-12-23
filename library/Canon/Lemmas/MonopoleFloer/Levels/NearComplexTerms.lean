/-
Complex linear limits at near times of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GreenData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NearLinearTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceSigns

/-!
# Complex linear limits at near times

A complex linear limit of the linearised equations is a term of order zero over the slice.  Near a
complex linear limit for one datum of a path there is one for every datum at a near time.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_complexTerm_near`.
-/

open scoped ContDiff Manifold Topology NNReal
open UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem exists_mul_le_of_pos (C : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ (C * ρ : ℝ) ≤ ε := by
  lift ε to ℝ≥0 using hε.le
  refine ⟨ε / (C + 1), div_pos hε (by positivity), ?_⟩
  have h1 : (C + 1) * (ε / (C + 1)) = ε := mul_div_cancel₀ _ (by positivity)
  exact_mod_cast (mul_le_mul_left le_self_add (ε / (C + 1))).trans_eq h1

private theorem SliceDatum.exists_isComplexTerm_near (N : SliceDatum) {β : N.ZeroTerm}
    (hβ : N.IsComplexTerm β) : ∃ C : ℝ≥0, ∀ {T : MetricFrame (𝓡 3) N.Slice 3}
      {F : MetricBundle T SlicePair} {δ δ' : ℝ≥0} (h : N.pairs.IsNear F δ), N.pairs.IsNear F δ' →
      ∀ {hI : IsComplexField F slicePairSymbol fun _ => slicePairI}
      {hF : IsParallelSymbol F F slicePairSymbol}
      {b₀ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)},
      hI.IsLinearTerm hF b₀ → ∃ b, hI.IsLinearTerm hF b ∧
        ‖h.sliceChange.symm.arrowCongr h.sliceChange.symm b - β‖ ≤ C * δ' :=
  IsComplexField.IsLinearTerm.exists_near hβ

private theorem SliceDatum.exists_isInvertible_near (N : SliceDatum) {β : N.ZeroTerm}
    (hβ : (N.line (.const ℝ β)).IsInvertible) : ∃ ρ : ℝ≥0, 0 < ρ ∧
      ∀ {T : MetricFrame (𝓡 3) N.Slice 3} {F : MetricBundle T SlicePair}
      {G : MetricBundle T.cylinder PairSpace} {δ δ' : ℝ≥0} (h : N.pairs.IsNear F δ),
      N.pairs.cylinder.IsNear F.cylinder δ' → N.spinc.pairs.IsNear G ρ →
      ∀ {b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)},
      ‖h.sliceChange.symm.arrowCongr h.sliceChange.symm b - β‖ ≤ ρ →
      (G.diracOperator pairSymbol
        ((slicePair.symm.toContinuousLinearEquiv : SlicePair →L[ℝ] PairSpace).compLpL 2 _ ∘L
          F.sliceTerm (.const ℝ b) ∘L (slicePair.toContinuousLinearEquiv :
            PairSpace →L[ℝ] SlicePair).compLpL 2 _)).IsInvertible :=
  MetricBundle.exists_isInvertible_diracOperator (N.isLineGreen_green hβ).isInvertible

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

private theorem exists_isComplexTerm_near {t : V} {β : (P.datum t).ZeroTerm}
    (hβ : (P.datum t).IsComplexTerm β) : ∃ C : ℝ≥0, ∀ {s : V} {δ : ℝ≥0},
      (P.datum t).spinc.pairs.IsNear (P.datum s).spinc.pairs δ → ∀ {b₀ : (P.datum s).ZeroTerm},
      (P.datum s).IsComplexTerm b₀ → ∃ b : (P.datum s).ZeroTerm, (P.datum s).IsComplexTerm b ∧
        ‖(P.sliceChange t s).symm.arrowCongr (P.sliceChange t s).symm b - β‖ ≤ C * δ :=
  ((P.datum t).exists_isComplexTerm_near hβ).imp fun _ h {s _} hs {_} hb₀ =>
    h (P.exists_isNear_pairs t s).choose_spec (P.isNear_cylinder hs).of_cylinder hb₀

private theorem exists_isInvertible_near {t : V} {β : (P.datum t).ZeroTerm}
    (hβ : ((P.datum t).line (.const ℝ β)).IsInvertible) : ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ {s : V},
      (P.datum t).spinc.pairs.IsNear (P.datum s).spinc.pairs ρ → ∀ {b : (P.datum s).ZeroTerm},
      ‖(P.sliceChange t s).symm.arrowCongr (P.sliceChange t s).symm b - β‖ ≤ ρ →
        ((P.datum s).line (.const ℝ b)).IsInvertible :=
  ((P.datum t).exists_isInvertible_near hβ).imp fun _ h => ⟨h.1, fun {s} hs {_} hb =>
    h.2 (P.exists_isNear_pairs t s).choose_spec (P.isNear_cylinder hs) hs hb⟩

/-- **Complex linear limits at near times.** -/
theorem exists_complexTerm_near (t : V) (y : (P.datum t).ComplexTerm) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∃ b : (P.datum s).ComplexTerm,
      ‖(P.sliceChange s t).arrowCongr (P.sliceChange s t) b.1 - y.1‖ ≤ ε := by
  have h1 := P.exists_isComplexTerm_near y.2.1
  have h2 := P.exists_isInvertible_near y.2.2
  obtain ⟨C, h1⟩ := h1
  obtain ⟨r, hr, h2⟩ := h2
  have h3 := exists_mul_le_of_pos C (lt_min hε hr)
  obtain ⟨ρ, hρ, h3⟩ := h3
  filter_upwards [P.eventually_isNear t hρ, P.eventually_isNear t hr] with s h4 h5
  have h6 := h1 h4 (Classical.arbitrary (P.datum s).ComplexTerm).2.1
  obtain ⟨b, hb, h6⟩ := h6
  exact ⟨⟨b, hb, h2 h5 (h6.trans (h3.trans (min_le_right _ _)))⟩, le_of_eq_of_le
    (congrArg (‖· - y.1‖) (P.arrowCongr_sliceChange s t b))
      (h6.trans (h3.trans (min_le_left _ _)))⟩

end DataPath

end FurtherProofs.MonopoleKnot
