/-
Operators over short slow lines as operators on paths.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LinePieces

/-!
# Operators over short slow lines on paths

Pairs over a moving cylinder are paths of pairs over the slice at one time, and so operators over
the cylinder, read by the values of an invertible one, are operators on paths.  If both operators
are near constant ones, then the operator on paths is near an operator `1 + b R` with a Green
operator `R` and a constant term `b`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_paths_sub_le`: cylinders with a near metric.
* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_linePaths_sub_le`: moving cylinders.
-/

open scoped ContDiff Manifold NNReal BoundedContinuousFunction
open MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Quotients of operators are continuous, also if they are carried over by isomorphisms. -/
private theorem exists_norm_comp_sub_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (V : F ≃L[ℝ] G) {X Z : E →L[ℝ] F}
    (hX : X.IsInvertible) {Q : G →L[ℝ] G} (hQ : ∀ u, Q (V (X u)) = V (Z u))
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [NormedAddCommGroup F'] [NormedSpace ℝ F'] (J : E ≃L[ℝ] E') (B : F' ≃L[ℝ] F)
      (K : E' ≃L[ℝ] F') (S : E' →L[ℝ] F'),
      ‖B.toContinuousLinearMap ∘L K.toContinuousLinearMap ∘L J.toContinuousLinearMap - X‖ ≤ η →
      ‖B.toContinuousLinearMap ∘L S ∘L J.toContinuousLinearMap - Z‖ ≤ η →
        ‖(B.trans V).toContinuousLinearMap ∘L S ∘L
          (K.trans (B.trans V)).symm.toContinuousLinearMap - Q‖ ≤ ε := by
  obtain ⟨X, rfl⟩ := hX
  let Φ (p : (E →L[ℝ] F) × (E →L[ℝ] F)) : G →L[ℝ] G :=
    V.toContinuousLinearMap ∘L p.2 ∘L p.1.inverse ∘L V.symm.toContinuousLinearMap
  have h1 : ContinuousAt Φ (X, Z) := by
    have h2 : ContinuousAt (fun p : (E →L[ℝ] F) × (E →L[ℝ] F) => p.1.inverse)
        ((X : E →L[ℝ] F), Z) :=
      ContinuousAt.comp (f := Prod.fst) (x := ((X : E →L[ℝ] F), Z))
        (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) X).continuousAt continuousAt_fst
    exact continuousAt_const.clm_comp (continuousAt_snd.clm_comp (h2.clm_comp continuousAt_const))
  have h2 : Φ (X, Z) = Q := by
    refine ContinuousLinearMap.ext fun f => ?_
    have h3 := hQ (X.symm (V.symm f))
    simpa [Φ] using h3.symm
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 h1 ε hε
  refine ⟨η / 2, by positivity, fun {E' F'} _ _ _ _ J B K S hK hS => ?_⟩
  have h3 := h (x := (((J.trans K).trans B).toContinuousLinearMap, B ∘L S ∘L J))
    (max_lt (by rw [dist_eq_norm]; exact hK.trans_lt (by linarith))
      (by rw [dist_eq_norm]; exact hS.trans_lt (by linarith)))
  rw [dist_eq_norm, h2] at h3
  refine (congrArg (fun T => ‖T - Q‖) ?_).trans_le h3.le
  ext f
  simp [Φ]

variable {D : SliceDatum} {β : D.ZeroTerm}

/-- Operators over the cylinder are operators `1 + b R` on paths. -/
private theorem greenOperator_valuePaths (hβ : (D.line (.const ℝ β)).IsInvertible)
    (b : ℝ →ᵇ D.ZeroTerm) (G : D.spinc.pairs.jets) :
    greenOperator (D.green β) (b - .const ℝ β) (D.valuePaths (D.line (.const ℝ β) G)) =
      D.valuePaths (D.line b G) :=
  MetricBundle.greenOperator_lineGreen (Ψ := D.metric.cylinderEnd 1 (by norm_num)) hβ b G

/-- **Operators near those over the cylinder** of a slice, over a near metric. -/
theorem SliceDatum.exists_norm_paths_sub_le (hβ : (D.line (.const ℝ β)).IsInvertible)
    (β' : D.ZeroTerm) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0,
      ∀ {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × D.Slice) 4} {S : SpincBundle T} {δ : ℝ≥0}
      (h : D.spinc.pairs.IsNear S.pairs δ)
      (K : S.pairs.jets ≃L[ℝ] Lp PairSpace 2 T.volume)
      (A : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume),
      ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L K.toContinuousLinearMap ∘L
        h.jetEquiv.toContinuousLinearMap - D.line (.const ℝ β)‖ ≤ η →
      ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L A ∘L
        h.jetEquiv.toContinuousLinearMap - D.line (.const ℝ β')‖ ≤ η →
      ‖((h.lpEquiv PairSpace).symm.trans D.valuePaths).toContinuousLinearMap ∘L A ∘L
        (K.trans ((h.lpEquiv PairSpace).symm.trans D.valuePaths)).symm.toContinuousLinearMap -
          greenOperator (D.green β) (.const ℝ (β' - β))‖ ≤ ε := by
  have h0 := exists_norm_comp_sub_le D.valuePaths hβ (greenOperator_valuePaths hβ (.const ℝ β')) hε
  obtain ⟨η, hη, h1⟩ := h0
  exact ⟨η, hη, fun {T S δ} h K A => h1 h.jetEquiv (h.lpEquiv PairSpace).symm K A⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {t : ℝ}

/-- **Operators over a short slow line** near those over the constant one are near operators
`1 + b R` on paths. -/
theorem DataPath.exists_norm_linePaths_sub_le {β : (P.datum t).ZeroTerm}
    (hβ : ((P.datum t).line (.const ℝ β)).IsInvertible) (β' : (P.datum t).ZeroTerm) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ {s s' : ℝ} {L : TimeLine s s'} {δ : ℝ≥0}
      (h : (P.datum t).spinc.pairs.IsNear (P.line L).pairs δ)
      (K : (P.line L).pairs.jets ≃L[ℝ] Lp PairSpace 2 (P.lineFrame L).volume)
      (A : (P.line L).pairs.jets →L[ℝ] Lp PairSpace 2 (P.lineFrame L).volume),
      ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L K.toContinuousLinearMap ∘L
        h.jetEquiv.toContinuousLinearMap - (P.datum t).line (.const ℝ β)‖ ≤ η →
      ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L A ∘L
        h.jetEquiv.toContinuousLinearMap - (P.datum t).line (.const ℝ β')‖ ≤ η →
      ‖(linePaths h).toContinuousLinearMap ∘L A ∘L
        (K.trans (linePaths h)).symm.toContinuousLinearMap -
          greenOperator ((P.datum t).green β) (.const ℝ (β' - β))‖ ≤ ε := by
  have h0 := @SliceDatum.exists_norm_paths_sub_le (P.datum t) β hβ β' ε hε
  obtain ⟨η, hη, h1⟩ := h0
  exact ⟨η, hη, fun {s s' L δ} h K A => h1 h K A⟩

end FurtherProofs.MonopoleKnot
