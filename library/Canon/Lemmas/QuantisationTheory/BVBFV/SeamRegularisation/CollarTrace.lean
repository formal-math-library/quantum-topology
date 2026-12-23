/-
The trace of a form at the seam diagonal, read through the collar.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.AxisReadings

/-!
# The trace in collar charts

Near a pair on the diagonal of the seam let a form with half readings be smooth forms where the
heights have equal signs, zero where the first is positive and the second negative, and continuous
up to a small remainder where the first is negative and the second positive.  Pulled back by the
squashed pairs of the collar it has the trace zero at every point of the chart.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_hasPairTrace_chartReading`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ : ℝ}
  (hC : IsSeamCollar (k := k) seam V B p t δ)
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

include hC in
/-- **The trace of the squashed reading is zero** at every point of the chart. -/
theorem IsSeamCollar.exists_hasPairTrace_chartReading (hR : HasHalfReadings seam p t R R')
    {O : Set (M × M)} (hO : IsOpen O) {D₁ D₂ : (x : M × M) →
      TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
    (hD₁ : Manifold.IsSmoothFormOn ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) O D₁)
    (hD₂ : Manifold.IsSmoothFormOn ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) O D₂)
    (hpp : ∀ y ∈ O, 0 < t y.1 → 0 < t y.2 → R y = D₁ y)
    (hmm : ∀ y ∈ O, t y.1 < 0 → t y.2 < 0 → R y = D₂ y)
    (hpm : ∀ y ∈ O, 0 < t y.1 → t y.2 < 0 → R y = 0) (s : S)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ (extChartAt (𝓡 k) s).target)
    (hs : (seam ((extChartAt (𝓡 k) s).symm x), seam ((extChartAt (𝓡 k) s).symm x)) ∈ O)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g₃ : SquashedCoordinates k → (SquashedCoordinates k) [⋀^Fin q]→L[ℝ] ℝ}
    (hg₃ : ContinuousOn g₃ (closedBall ((x, x), 0) r₀ ∩ {z | z.2.1 ≤ 0 ∧ 0 ≤ z.2.2}))
    (hcross : IsCrossSmallRemainder (closedBall ((x, x), 0) r₀) (collarReading B s s R) g₃) :
    ∃ O' ∈ 𝓝 (x, x), HasPairTrace O' sideHeights (fun _ => 0)
      (chartReading s s (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R)) := by
  -- a ball in the charts and in `O`
  set Dn : Set (SquashedCoordinates k) := collarChartDomain s s δ ∩ collarChart B s s ⁻¹' O
  have hDn : IsOpen Dn := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hC.contMDiffAt_collarChart hz).continuousAt.continuousWithinAt)
    (isOpen_collarChartDomain s s δ) hO
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hC.pos, hC.pos⟩
  have hcentre : (((x, x), 0) : SquashedCoordinates k) ∈ Dn :=
    ⟨⟨⟨hx, hx⟩, hδ0, hδ0⟩, by simpa [collarChart, hC.param_zero] using hs⟩
  obtain ⟨r₁, hr₁, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hDn.mem_nhds hcentre)
  set r := min r₀ r₁
  set W := closedBall (((x, x), 0) : SquashedCoordinates k) r
  have hW₀ : W ⊆ closedBall ((x, x), 0) r₀ := closedBall_subset_closedBall (min_le_left _ _)
  have hWD : W ⊆ Dn := (closedBall_subset_closedBall (min_le_right _ _)).trans hsub
  have hsm : ∀ {D : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x
      [⋀^Fin q]→L[ℝ] ℝ}, Manifold.IsSmoothFormOn ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) O D →
      ContinuousOn (collarReading B s s D) W := fun {D} hD z hz =>
    (isSmoothFormOn_self_iff.1 (hD.pullback hDn (fun z hz => hC.contMDiffAt_collarChart hz.1)
      fun z hz => hz.2) z (hWD hz)).continuousAt.continuousWithinAt
  have hheight : ∀ {y : S} {a : ℝ}, a ∈ Ioo (-δ) δ → t (B (y, a)) = a := fun {y a} ha =>
    (hC.param_mem (y, a) ⟨trivial, ha⟩).2.2
  have hread : ∀ {D : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x
      [⋀^Fin q]→L[ℝ] ℝ} {z : SquashedCoordinates k},
      R (collarChart B s s z) = D (collarChart B s s z) →
        collarReading B s s R z = collarReading B s s D z := fun {D z} he => by
    simp only [collarReading, Manifold.pullback, he]
    rfl
  -- the squashed heights in the charts
  obtain ⟨O₁, hO₁, htr⟩ := exists_hasPairTrace_of_quadrants (c := x) (lt_min hr₀ hr₁) (hsm hD₁)
    (hsm hD₂) (hg₃.mono (inter_subset_inter_left _ hW₀))
    (fun z hz h₁ h₂ => hread (hpp _ (hWD hz).2 (h₁.trans_eq (hheight (hWD hz).1.2.1).symm)
      (h₂.trans_eq (hheight (hWD hz).1.2.2).symm)))
    (fun z hz h₁ h₂ => hread (hmm _ (hWD hz).2 ((hheight (hWD hz).1.2.1).trans_lt h₁)
      ((hheight (hWD hz).1.2.2).trans_lt h₂)))
    (fun z hz h₁ h₂ => (hread (D := 0) (hpm _ (hWD hz).2
      (h₁.trans_eq (hheight (hWD hz).1.2.1).symm)
        ((hheight (hWD hz).1.2.2).trans_lt h₂))).trans (congrFun (Manifold.pullback_zero _) z))
    (fun C ε hε => by
      obtain ⟨ρ, hρ, hb⟩ := hcross C ε hε
      exact ⟨ρ, hρ, fun v a b hv => hb v a b (hW₀ hv)⟩)
    (hC.isAxisContinuous_collarReading hR s (hWD.trans inter_subset_left))
    (D := fun z => (collarReading B s s R (squashHeights z)).compContinuousLinearMap
      (fderiv ℝ squashHeights z)) fun v h _ _ u => rfl
  -- the chart reading agrees with this at small sizes
  obtain ⟨K, -, hK⟩ := exists_norm_fderiv_squashHeights_le
  refine ⟨O₁ ∩ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target,
    inter_mem hO₁ (((isOpen_extChartAt_target s).prod (isOpen_extChartAt_target s)).mem_nhds
      ⟨hx, hx⟩), fun C ε hε => ?_⟩
  obtain ⟨ρ, hρ, hb⟩ := htr C ε hε
  refine ⟨min ρ (δ / 16), lt_min hρ (by linarith [hC.pos]), fun v hv h hh hw hsize u hu => ?_⟩
  have hhd : h ∈ heightDomain δ := by
    have h₀ : ‖h‖ ≤ δ / 16 := by linarith [norm_nonneg (v.1 - v.2), min_le_right ρ (δ / 16)]
    have hlt : δ / 16 < δ / 8 := by linarith [hC.pos]
    refine ⟨((norm_fst_le h).trans h₀).trans_lt (by linarith [hC.pos]),
      (((norm_fst_le h.2).trans (norm_snd_le h)).trans h₀).trans_lt (by linarith [hC.pos]),
      hw, lt_of_le_of_lt ((le_abs_self h.2.2).trans
        (((norm_snd_le h.2).trans (norm_snd_le h)).trans h₀)) hlt⟩
  rw [hC.chartReading_eq_pullback (s := s) (s' := s) R hv.2.1 hv.2.2 hhd (hK (v, h) hw).1]
  exact hb v hv.1 h hh hw (hsize.trans (min_le_left _ _)) u hu

end QuantisationTheory.BVBFV.SeamRegularisation

end
