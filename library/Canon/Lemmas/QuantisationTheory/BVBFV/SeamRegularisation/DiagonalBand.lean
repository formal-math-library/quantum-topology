/-
The band around the corner at the diagonal of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandBound
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalStage

/-!
# The band at the diagonal

The routes around the corner of a form stable at the diagonal on the side heights are small of
exponent one, as is the loop on the wrong quadrant.  A primitive of the loop small of exponent two
gives a joining form small of exponent one, so the band changes the form by a small one: if the
form has a trace on the side heights and the reference primitive is stable, the base form has that
trace at all heights of the windows.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isDiagonalSmall_loopIntegral`
* `QuantisationTheory.BVBFV.SeamRegularisation.hasDiagonalTrace_cornerExtension`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- Pushed heights exceed the width. -/
theorem width_lt_abs_pushed {h : ℝ × ℝ × ℝ} (hw : 0 < h.2.2) :
    h.2.2 < |pushedFirst h| ∧ h.2.2 < |pushedSecond h| := by
  have hh := pushed_mem (δ := 9 * h.2.2 + |h.1| + |h.2.1|) (h := h)
    ⟨by linarith [abs_nonneg h.2.1], by linarith [abs_nonneg h.1], hw,
      by linarith [abs_nonneg h.1, abs_nonneg h.2.1]⟩
  exact ⟨hh.2.1, hh.2.2.2⟩

/-- The cut-offs are homogeneous of degree zero. -/
theorem cut_smul {w : ℝ} (hw : 0 < w) (h : ℝ × ℝ × ℝ) :
    bandCut (w • h) = bandCut h ∧ wrongCut (w • h) = wrongCut h := by
  simp only [bandCut, wrongCut, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_neg,
    mul_div_mul_left _ _ hw.ne', and_self]

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {δ : ℝ} {s : S}
  {O : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}

/-- The form at the end of the routes, read in the charts. -/
theorem exists_chartReading_cornerEnd
    (hO : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target)
    (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (H : Set (ℝ × ℝ × ℝ)) (C : ℝ) :
    ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r, ∀ h ∈ windowHeights C w, h ∈ H →
      ∀ u : Fin (q + 1) → CornerCoordinates k, chartReading s s (cornerEnd Φ) (v, h) u =
        chartReading s s Φ (v, cornerHeights h) fun i =>
          ((u i).1, fderiv ℝ cornerHeights h (u i).2) :=
  ⟨1, one_pos, fun v hv _ w hw h hh _ u => chartReading_pullback_heights (hO hv)
    ((contDiffAt_cornerHeights (by rw [hh.2.2]; exact hw.1)).differentiableAt (by simp)) Φ u⟩

variable {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- A stage keeping a height above the width is small of exponent one. -/
theorem isDiagonalSmall_stageIntegral (hΦ : IsClosedOffCorner δ Φ) (hδ : 0 < δ)
    (hO : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target)
    (hst : IsDiagonalStable O sideHeights (chartReading s s Φ)) {H : Set (ℝ × ℝ × ℝ)}
    {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ∀ t, ContDiffAt ℝ ∞ f (h, t))
    (hhom : ∀ w : ℝ, 0 < w → ∀ h t, f (w • h, t) = w • f (h, t))
    (hwd : ∀ h t, (f (h, t)).2.2 = h.2.2)
    (hmem : ∀ h ∈ heightDomain δ, ∀ t, f (h, t) ∈ heightDomain δ)
    (hH : ∀ h ∈ H, 0 < h.2.2 → ∀ t, f (h, t) ∈ sideHeights) :
    IsDiagonalSmall O H 1 (chartReading s s (stageIntegral Φ f)) := by
  refine hst.isDiagonalVerticalSmall.stage hf (fun w hw h _ t => hhom w hw h t) hwd
    (fun h hh hw t _ => hH h hh hw t) fun C => ?_
  obtain ⟨r, hr, -, hD⟩ := exists_windowHeights_subset_heightDomain hδ C
  refine ⟨r, hr, fun v hv _ w hw h hh hhH u => ?_⟩
  have hw0 : 0 < h.2.2 := by rw [hh.2.2]; exact hw.1
  refine chartReading_stageIntegral (hO hv) hΦ.1 ?_
    (fun t => ⟨hmem h (hD w hw hh) t, Or.inr (hH h hhH hw0 t)⟩) u
  filter_upwards [(isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds
    (show 0 < h.2.2 from hw0)] with y hy
  exact hf y hy

/-- **The routes are small** where they avoid the corner. -/
theorem isDiagonalSmall_routes (hΦ : IsClosedOffCorner δ Φ) (hδ : 0 < δ)
    (hO : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target)
    (hst : IsDiagonalStable O sideHeights (chartReading s s Φ)) :
    IsDiagonalSmall O {h | h.2.2 < |h.1|} 1 (chartReading s s (routeSecondFirst Φ)) ∧
      IsDiagonalSmall O {h | h.2.2 < |h.2.1|} 1 (chartReading s s (routeFirstSecond Φ)) := by
  constructor
  · rw [routeSecondFirst, chartReading_add]
    refine (isDiagonalSmall_stageIntegral hΦ hδ hO hst (fun h hh => contDiffAt_moveSecond hh)
      (fun w hw h t => (stage_smul hw h t).2.1) (fun h t => rfl)
      (fun h hh => moveSecond_mem hh) fun h hh _ t => Or.inl hh).add ?_
    exact isDiagonalSmall_stageIntegral hΦ hδ hO hst
      (fun h hh t => (contDiffAt_moveFirst (h := setSecond h) hh t).comp (h, t)
        (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (setSecond x.1, x.2))
        (((contDiffAt_setSecond hh).comp (h, t) contDiffAt_fst).prodMk contDiffAt_snd))
      (fun w hw h t => by
        rw [(stage_smul hw h t).2.2.2]
        exact (stage_smul hw (setSecond h) t).1) (fun h t => rfl)
      (fun h hh => moveFirst_mem (setSecond_mem hh))
      fun h _ hw t => Or.inr (width_lt_abs_pushed hw).2
  · rw [routeFirstSecond, chartReading_add]
    refine (isDiagonalSmall_stageIntegral hΦ hδ hO hst (fun h hh => contDiffAt_moveFirst hh)
      (fun w hw h t => (stage_smul hw h t).1) (fun h t => rfl)
      (fun h hh => moveFirst_mem hh) fun h hh _ t => Or.inr hh).add ?_
    exact isDiagonalSmall_stageIntegral hΦ hδ hO hst
      (fun h hh t => (contDiffAt_moveSecond (h := setFirst h) hh t).comp (h, t)
        (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (setFirst x.1, x.2))
        (((contDiffAt_setFirst hh).comp (h, t) contDiffAt_fst).prodMk contDiffAt_snd))
      (fun w hw h t => by
        rw [(stage_smul hw h t).2.2.1]
        exact (stage_smul hw (setFirst h) t).2.1) (fun h t => rfl)
      (fun h hh => moveSecond_mem (setFirst_mem hh))
      fun h _ hw t => Or.inl (width_lt_abs_pushed hw).1

/-- **The loop is small at the diagonal.** -/
theorem isDiagonalSmall_loopIntegral (hΦ : IsClosedOffCorner δ Φ) (hδ : 0 < δ)
    (hO : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target)
    (hst : IsDiagonalStable O sideHeights (chartReading s s Φ)) :
    IsDiagonalSmall O wrongHeights 1 (chartReading s s (loopIntegral Φ)) := by
  obtain ⟨h₁, h₂⟩ := isDiagonalSmall_routes hΦ hδ hO hst
  rw [loopIntegral, chartReading_sub]
  refine (h₁.mono Subset.rfl fun h hh => ?_).sub (h₂.mono Subset.rfl fun h hh => ?_)
  · show h.2.2 < |h.1|
    linarith [hh.1, le_abs_self h.1, abs_nonneg h.1]
  · show h.2.2 < |h.2.1|
    linarith [hh.2, neg_le_abs h.2.1, abs_nonneg h.2.1]

/-- **The joined integrals are small.** -/
theorem isDiagonalSmall_bandPrimitive (hΦ : IsClosedOffCorner δ Φ) (hδ : 0 < δ)
    (hO : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target)
    (hst : IsDiagonalStable O sideHeights (chartReading s s Φ))
    {J : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ}
    (hJ : IsDiagonalSmall O wrongHeights 1 (chartReading s s J)) :
    IsDiagonalSmall O {h | 6 * h.2.2 < |h.1| ∨ 6 * h.2.2 < |h.2.1|} 1
      (chartReading s s (bandPrimitive Φ J)) := fun C ε hε => by
  obtain ⟨h₁, h₂⟩ := isDiagonalSmall_routes hΦ hδ hO hst
  obtain ⟨r₁, hr₁, hb₁⟩ := h₁ C ε hε
  obtain ⟨r₂, hr₂, hb₂⟩ := h₂ C ε hε
  obtain ⟨r₃, hr₃, hb₃⟩ :=
    ((h₁.mono (H' := wrongHeights) Subset.rfl fun h hh => show h.2.2 < |h.1| by
      linarith [hh.1, le_abs_self h.1, abs_nonneg h.1]).sub hJ) C ε hε
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃),
    fun v hv hd w hw h hh hH u hu => ?_⟩
  obtain ⟨hw0, hwr⟩ := hw
  simp only [le_min_iff] at hd hwr
  have hh0 : 0 < h.2.2 := by rw [hh.2.2]; exact hw0
  set z : (S × S) × (ℝ × ℝ × ℝ) :=
    (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s).symm v.2), h)
  by_cases c₁ : |h.1| ≤ 5 * h.2.2
  · have he : bandPrimitive Φ J z = routeFirstSecond Φ z := if_pos c₁
    rw [chartReading_congr_at (D' := routeFirstSecond Φ) he]
    refine hb₂ v hv hd.2.1 w ⟨hw0, hwr.2.1⟩ h hh ?_ u hu
    show h.2.2 < |h.2.1|
    rcases hH with hH | hH <;> linarith
  by_cases c₂ : 5 * h.2.2 < h.1 ∧ h.2.1 < -(4 * h.2.2)
  · have he : bandPrimitive Φ J z = (routeSecondFirst Φ - J) z := (if_neg c₁).trans (if_pos c₂)
    rw [chartReading_congr_at (D' := routeSecondFirst Φ - J) he,
      chartReading_sub]
    exact hb₃ v hv hd.2.2 w ⟨hw0, hwr.2.2⟩ h hh ⟨by linarith [c₂.1], c₂.2⟩ u hu
  · have he : bandPrimitive Φ J z = routeSecondFirst Φ z := (if_neg c₁).trans (if_neg c₂)
    rw [chartReading_congr_at (D' := routeSecondFirst Φ) he]
    exact hb₁ v hv hd.1 w ⟨hw0, hwr.1⟩ h hh (show h.2.2 < |h.1| by linarith [not_le.1 c₁]) u hu

/-- **A primitive small of exponent two gives a joining form small of exponent one.** -/
theorem isDiagonalSmall_loopCorrection (hδ : 0 < δ)
    (hO : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target)
    {K : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ}
    {L : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hK : IsSmoothFormOn (cornerModel k) (wrongQuadrant S δ) K)
    (hdK : ∀ z ∈ wrongQuadrant S δ, Manifold.extDeriv (cornerModel k) K z = L z)
    (hKs : IsDiagonalSmall O wrongHeights 2 (chartReading s s K))
    (hLs : IsDiagonalSmall O wrongHeights 1 (chartReading s s L)) :
    IsDiagonalSmall O wrongHeights 1 (chartReading s s (loopCorrection K)) := by
  refine hKs.cutOff hLs (fun h hh => contDiffAt_wrongCut hh)
    (fun w hw h _ => (cut_smul hw h).2) fun C => ?_
  obtain ⟨r, hr, -, hD⟩ := exists_windowHeights_subset_heightDomain hδ C
  refine ⟨r, hr, fun v hv _ w hw h hh hH u => ?_⟩
  have hz : (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s).symm v.2), h) ∈
      wrongQuadrant S δ := ⟨hD w hw hh, hH.1, hH.2⟩
  rw [loopCorrection, chartReading_extDeriv_smul (hO hv) hK hz
    ((contDiffAt_wrongCut (by rw [hh.2.2]; exact hw.1)).differentiableAt (by simp)),
    chartReading_congr_at (D := Manifold.extDeriv (cornerModel k) K) (hdK _ hz)]

variable [T2Space S]

/-- **The band changes a stable form by a small one.** -/
theorem isDiagonalSmall_bandChange (hΦ : IsClosedOffCorner δ Φ) (hδ : 0 < δ)
    (hO : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target)
    (hst : IsDiagonalStable O sideHeights (chartReading s s Φ))
    {J : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ}
    (hJ : IsLoopCorrection δ Φ J)
    (hJs : IsDiagonalSmall O wrongHeights 1 (chartReading s s J)) :
    IsDiagonalSmall O {h | 6 * h.2.2 < |h.1| ∨ 6 * h.2.2 < |h.2.1|} 0
      (chartReading s s (Manifold.extDeriv (cornerModel k)
        fun y => bandCut y.2 • bandPrimitive Φ J y)) := by
  obtain ⟨hs, hd⟩ := bandPrimitive_properties hΦ hJ
  have hLs : IsDiagonalSmall O {h | 6 * h.2.2 < |h.1| ∨ 6 * h.2.2 < |h.2.1|} 0
      (chartReading s s (cornerEnd Φ) - chartReading s s Φ) :=
    hst.pullback_sub (fun h hh => contDiffAt_cornerHeights hh)
      (fun c hc h _ => cornerHeights_smul hc h) (fun h => rfl)
      (fun h hh hw => ⟨Or.imp (fun e => by linarith) (fun e => by linarith) hh,
        Or.inl (width_lt_abs_pushed hw).1⟩)
      (exists_chartReading_cornerEnd hO Φ _)
  rw [← chartReading_sub] at hLs
  refine (isDiagonalSmall_bandPrimitive hΦ hδ hO hst hJs).cutOff hLs
    (fun h hh => contDiffAt_bandCut hh) (fun w hw h _ => (cut_smul hw h).1) fun C => ?_
  obtain ⟨r, hr, -, hD⟩ := exists_windowHeights_subset_heightDomain hδ C
  refine ⟨r, hr, fun v hv _ w hw h hh hH u => ?_⟩
  have hz : (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s).symm v.2), h) ∈
      bandDomain S δ := ⟨hD w hw hh, hH⟩
  rw [chartReading_extDeriv_smul (hO hv) hs hz
    ((contDiffAt_bandCut (by rw [hh.2.2]; exact hw.1)).differentiableAt (by simp)),
    chartReading_congr_at (D := Manifold.extDeriv (cornerModel k) (bandPrimitive Φ J))
      (D' := cornerEnd Φ - Φ) (hd _ hz)]

variable {δ' : ℝ}
  {Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {Θ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (cornerModel k) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}

/-- **The base form has the trace of the form** if the joining form is small of exponent one. -/
theorem hasDiagonalTrace_cornerExtension
    (hc : IsClosedOffCorner δ (Ψ - referencePrimitive δ Ψ Θ)) (hδ' : δ' ∈ Ioc 0 δ)
    {J : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ}
    (hJ : IsLoopCorrection δ' (Ψ - referencePrimitive δ Ψ Θ) J)
    (hO : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target)
    {τ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hΨ : HasDiagonalTrace O sideHeights τ (chartReading s s Ψ))
    (hYst : IsDiagonalStable O univ (chartReading s s (referencePrimitive δ Ψ Θ)))
    (hJs : IsDiagonalSmall O wrongHeights 1 (chartReading s s J)) :
    HasDiagonalTrace O univ τ (chartReading s s (cornerExtension δ Ψ Θ J)) := by
  set Y := referencePrimitive δ Ψ Θ with hYdef
  set B : Set (ℝ × ℝ × ℝ) := {h | 6 * h.2.2 < |h.1| ∨ 6 * h.2.2 < |h.2.1|}
  have hst : IsDiagonalStable O sideHeights (chartReading s s (Ψ - Y)) := by
    rw [chartReading_sub]
    exact hΨ.isDiagonalStable.sub (hYst.mono Subset.rfl (subset_univ _))
  have hoff : offCorner S δ' ⊆ offCorner S δ := fun z hz =>
    ⟨⟨hz.1.1.trans_le hδ'.2, hz.1.2.1.trans_le hδ'.2, hz.1.2.2.1,
      hz.1.2.2.2.trans_le (by linarith [hδ'.2])⟩, hz.2⟩
  have hc' : IsClosedOffCorner δ' (Ψ - Y) := ⟨hc.1.mono hoff, fun z hz => hc.2 z (hoff hz)⟩
  have hband := isDiagonalSmall_bandChange hc' hδ'.1 hO hst hJ hJs
  have hfar := (hΨ.mono (H' := B) Subset.rfl fun h hh => by
    rcases hh with hh | hh
    · exact Or.inl (by linarith [abs_nonneg h.1])
    · exact Or.inr (by linarith [abs_nonneg h.2.1])).add_small hband
  have hchange : IsDiagonalSmall O univ 0
      (chartReading s s (cornerEnd Y) - chartReading s s Y) :=
    hYst.pullback_sub (fun h hh => contDiffAt_cornerHeights hh)
      (fun c hc h _ => cornerHeights_smul hc h) (fun h => rfl) (fun h _ _ => ⟨trivial, trivial⟩)
      (exists_chartReading_cornerEnd hO Y _)
  have hnear := (hΨ.pullback (H := univ) (fun h hh => contDiffAt_cornerHeights hh)
    (fun c hc h _ => cornerHeights_smul hc h) (fun h => rfl)
    (fun h _ hw => Or.inl (width_lt_abs_pushed hw).1)
    (exists_chartReading_cornerEnd hO Ψ _)).add_small hchange.neg
  intro C ε hε
  obtain ⟨r₁, hr₁, hb₁⟩ := hnear C ε hε
  obtain ⟨r₂, hr₂, hb₂⟩ := hfar C ε hε
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun v hv hd w hw h hh _ u hu => ?_⟩
  have hw0 : 0 < h.2.2 := by rw [hh.2.2]; exact hw.1
  set z : (S × S) × (ℝ × ℝ × ℝ) :=
    (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s).symm v.2), h)
  by_cases hn : |h.1| ≤ 8 * h.2.2 ∧ |h.2.1| ≤ 8 * h.2.2
  · have he : cornerExtension δ Ψ Θ J z =
        (cornerEnd Ψ + (Y - cornerEnd Y)) z := cornerExtension_of_near hn.1 hn.2
    rw [chartReading_congr_at (D' := cornerEnd Ψ + (Y - cornerEnd Y)) he, chartReading_add,
      chartReading_sub, ← neg_sub (chartReading s s (cornerEnd Y))]
    exact hb₁ v hv (hd.trans (min_le_left _ _)) w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩ h hh
      trivial u hu
  · have hB : h ∈ B := by
      rcases not_and_or.1 hn with hn | hn
      · exact Or.inl (by linarith [not_le.1 hn])
      · exact Or.inr (by linarith [not_le.1 hn])
    have he : cornerExtension δ Ψ Θ J z =
        (Ψ + Manifold.extDeriv (cornerModel k) fun y =>
          bandCut y.2 • bandPrimitive (Ψ - Y) J y) z := by
      show Y z + regularisedCorner (Ψ - Y) J z = _
      rw [regularisedCorner, if_neg hn]
      show Y z + (Ψ z - Y z + _) = Ψ z + _
      abel
    rw [chartReading_congr_at (D' := Ψ + Manifold.extDeriv (cornerModel k) fun y =>
        bandCut y.2 • bandPrimitive (Ψ - Y) J y) he, chartReading_add]
    exact hb₂ v hv (hd.trans (min_le_right _ _)) w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩ h hh
      hB u hu

end QuantisationTheory.BVBFV.SeamRegularisation

end
