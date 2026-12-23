/-
The change around the corner in windows at distinct feet.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandLoop

/-!
# The change around the corner is small

Over feet which stay distinct a form stable in windows differs from the form changed around the
corner by a form which tends to zero with the width on velocities tame in the width, if the
joining form is small like the square root of the width: near the corner by the pull-back to the
pushed heights, in the band by the differential of the cut-off route integrals.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isTameSmall_bandPrimitive`
* `QuantisationTheory.BVBFV.SeamRegularisation.isTameSmall_regularisedCorner_sub`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {s s' : S} {δ : ℝ}
  {O : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
  {G : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {J : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ}

omit [IsManifold (𝓡 k) ∞ S] in
/-- Forms equal at a point have equal readings there. -/
theorem chartReading_congr_at {p : ℕ}
    {D D' : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin p]→L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)} {h : ℝ × ℝ × ℝ}
    (e : D (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s').symm v.2), h) =
      D' (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s').symm v.2), h)) :
    chartReading s s' D (v, h) = chartReading s s' D' (v, h) :=
  Manifold.pullback_apply_congr (I := 𝓘(ℝ, CornerCoordinates k)) e

/-- **The joined route integrals are small like the square root of the width.** -/
theorem isTameSmall_bandPrimitive (hδ : 0 < δ) (hG : IsClosedOffCorner δ G)
    (hOt : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target)
    (hne : ∀ v ∈ O, (extChartAt (𝓡 k) s).symm v.1 ≠ (extChartAt (𝓡 k) s').symm v.2)
    (hst : IsTameStable O (chartReading s s' G))
    (hJs : IsTameSmall O wrongHeights Real.sqrt (chartReading s s' J)) :
    IsTameSmall O univ Real.sqrt (chartReading s s' (bandPrimitive G J)) := by
  obtain ⟨h₁, h₂, -⟩ := isTameSmall_routes hδ hG hOt hne hst
  intro C ε hε
  obtain ⟨r₁, hr₁, hb₁⟩ := h₁ C (ε / 2) (half_pos hε)
  obtain ⟨r₂, hr₂, hb₂⟩ := h₂ C (ε / 2) (half_pos hε)
  obtain ⟨r₃, hr₃, hb₃⟩ := hJs C (ε / 2) (half_pos hε)
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun v hv w hw h hh _ u hu => ?_⟩
  obtain ⟨hw0, hwr⟩ := hw
  simp only [le_min_iff] at hwr
  have hm : (ε / 2) * √w ≤ ε * √w :=
    mul_le_mul_of_nonneg_right (half_le_self hε.le) (Real.sqrt_nonneg w)
  by_cases c1 : |h.1| ≤ 5 * h.2.2
  · rw [chartReading_congr_at (D' := routeFirstSecond G) (if_pos c1)]
    exact (hb₂ v hv w ⟨hw0, hwr.2.1⟩ h hh trivial u hu).trans hm
  by_cases c2 : 5 * h.2.2 < h.1 ∧ h.2.1 < -(4 * h.2.2)
  · rw [chartReading_congr_at (D' := routeSecondFirst G - J) ((if_neg c1).trans (if_pos c2)),
      chartReading_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
    have hH : h ∈ wrongHeights := ⟨by linarith [c2.1, show (0 : ℝ) < h.2.2 by rw [hh.2.2]; exact
        hw0],
      c2.2⟩
    refine (abs_sub _ _).trans ?_
    linarith [hb₁ v hv w ⟨hw0, hwr.1⟩ h hh trivial u hu, hb₃ v hv w ⟨hw0, hwr.2.2⟩ h hh hH u hu]
  · rw [chartReading_congr_at (D' := routeSecondFirst G) ((if_neg c1).trans (if_neg c2))]
    exact (hb₁ v hv w ⟨hw0, hwr.1⟩ h hh trivial u hu).trans hm

variable [T2Space S]

/-- **The change around the corner tends to zero in windows** at distinct feet. -/
theorem isTameSmall_regularisedCorner_sub (hδ : 0 < δ) (hG : IsClosedOffCorner δ G)
    (hJ : IsLoopCorrection δ G J)
    (hOt : O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target)
    (hne : ∀ v ∈ O, (extChartAt (𝓡 k) s).symm v.1 ≠ (extChartAt (𝓡 k) s').symm v.2)
    (hst : IsTameStable O (chartReading s s' G))
    (hJs : IsTameSmall O wrongHeights Real.sqrt (chartReading s s' J)) :
    IsTameSmall O univ (fun _ => 1) (chartReading s s' (regularisedCorner G J - G)) := by
  have hend : IsTameSmall O univ (fun _ => 1) (chartReading s s' (cornerEnd G - G)) := by
    rw [chartReading_sub]
    refine hst.pullback_sub (g := cornerHeights) (isStageBounded_of_homogeneous
      (fun h hh τ => (contDiffAt_cornerHeights hh).comp (h, τ) contDiffAt_fst)
      (fun w hw h _ τ => cornerHeights_smul hw h) fun h τ => rfl)
      (fun C => ⟨1, one_pos, fun v hv w hw h hh u => ?_⟩)
      fun h hh => (contDiffAt_cornerHeights hh).differentiableAt (by simp)
    exact chartReading_pullback_heights (hOt hv) ((contDiffAt_cornerHeights
      (by rw [hh.2.2]; exact hw.1)).differentiableAt (by simp)) G u
  obtain ⟨hP, hdP⟩ := bandPrimitive_properties hG hJ
  set H : Set (ℝ × ℝ × ℝ) := {h | 6 * h.2.2 < |h.1| ∨ 6 * h.2.2 < |h.2.1|}
  have hcut : IsCutBounded bandCut :=
    isCutBounded_of_homogeneous (fun h hh => contDiffAt_bandCut hh) fun w hw h _ => by
      simp only [bandCut, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [mul_div_mul_left _ _ hw.ne', mul_div_mul_left _ _ hw.ne']
  have hfar : IsTameSmall O H (fun _ => 1) (chartReading s s'
      (Manifold.extDeriv (cornerModel k) fun y => bandCut y.2 • bandPrimitive G J y)) := by
    refine (((isTameSmall_bandPrimitive hδ hG hOt hne hst hJs).mono subset_rfl
      (subset_univ H)).congr_rate fun w _ => (mul_one _).symm).cutOff
      (hend.mono subset_rfl (subset_univ H)) hcut (fun w _ => zero_le_one) fun C => ?_
    obtain ⟨r, hr, -, hsub⟩ := exists_windowHeights_subset_heightDomain hδ C
    refine ⟨r, hr, fun v hv w hw h hh hH u => ?_⟩
    have hmem : (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s').symm v.2), h) ∈
        bandDomain S δ := ⟨hsub w hw hh, hH⟩
    rw [chartReading_extDeriv_smul (hOt hv) hP hmem
      ((contDiffAt_bandCut (by rw [hh.2.2]; exact hw.1)).differentiableAt (by simp)) u,
      chartReading_congr_at (D := Manifold.extDeriv (cornerModel k) (bandPrimitive G J))
        (D' := cornerEnd G - G) (hdP _ hmem)]
  intro C ε hε
  obtain ⟨r₁, hr₁, hb₁⟩ := hend C ε hε
  obtain ⟨r₂, hr₂, hb₂⟩ := hfar C ε hε
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun v hv w hw h hh _ u hu => ?_⟩
  have hw₁ : w ∈ Ioc 0 r₁ := ⟨hw.1, hw.2.trans (min_le_left _ _)⟩
  have hw₂ : w ∈ Ioc 0 r₂ := ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
  set z : (S × S) × (ℝ × ℝ × ℝ) :=
    (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s').symm v.2), h)
  by_cases c : |h.1| ≤ 8 * h.2.2 ∧ |h.2.1| ≤ 8 * h.2.2
  · have e : (regularisedCorner G J - G) z = (cornerEnd G - G) z := by
      rw [Pi.sub_apply, Pi.sub_apply, regularisedCorner_of_near c.1 c.2]
    rw [chartReading_congr_at (D' := cornerEnd G - G) e]
    exact hb₁ v hv w hw₁ h hh trivial u hu
  · have e : (regularisedCorner G J - G) z =
        Manifold.extDeriv (cornerModel k) (fun y => bandCut y.2 • bandPrimitive G J y) z := by
      rw [Pi.sub_apply, regularisedCorner, if_neg c, add_sub_cancel_left]
    rw [chartReading_congr_at
      (D' := Manifold.extDeriv (cornerModel k) fun y => bandCut y.2 • bandPrimitive G J y) e]
    refine hb₂ v hv w hw₂ h hh ?_ u hu
    rw [not_and_or, not_le, not_le] at c
    have h0 : 0 < h.2.2 := by rw [hh.2.2]; exact hw.1
    exact c.imp (fun c => by linarith) fun c => by linarith

end QuantisationTheory.BVBFV.SeamRegularisation

end
