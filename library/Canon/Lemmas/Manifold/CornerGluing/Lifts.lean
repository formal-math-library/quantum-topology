/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.CornerGluing

/-!
# Lifts to glued manifolds

Let `Q` be a map to the common set of the pieces of a glued manifold, defined on a subset of a
normed space.  Smooth coordinates in one piece of the points `Q b` give, near each point, smooth
coordinates in a chart of the glued manifold.

## Main results

* `Manifold.GluingPieces.exists_extChartAt_lift`: the passage from pieces to charts.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.GluingPieces

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  [T2Space H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {P : GluingPieces.{u} H Y} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coordinates in a piece give coordinates in a chart. -/
theorem exists_extChartAt_lift (hP : ∀ i, ContinuousOn (P.param i) (P.dom i)) {D O : Set V}
    {Q : V → Y} {a : V} (ha : a ∈ D) (hO : IsOpen O) (haO : a ∈ O) {i : P.Index} {ν : V → E}
    (hν : ContDiffOn ℝ ∞ ν (O ∩ D))
    (h : ∀ b ∈ O ∩ D, ∃ x ∈ P.dom i, I x = ν b ∧ P.param i x = Q b) :
    ∃ (c : P.Space I) (U : Set V) (ν' : V → E), IsOpen U ∧ a ∈ U ∧ ContDiffOn ℝ ∞ ν' (U ∩ D) ∧
      ∀ b ∈ U ∩ D, ν' b ∈ (extChartAt I c).target ∧
        P.desc I hP ((extChartAt I c).symm (ν' b)) = Q b := by
  obtain ⟨z, hz, hza, -⟩ := h a ⟨haO, ha⟩
  set c : P.Space I := P.incl I i ⟨z, hz⟩ with hc
  have : Nonempty (P.dom i) := ⟨⟨z, hz⟩⟩
  -- the change from the piece to the chart
  set χ : OpenPartialHomeomorph H H := (P.chart I i).symm.trans (chartAt H c) with hχ
  have hχs : ContDiffOn ℝ ∞ (I ∘ χ ∘ I.symm) (I.symm ⁻¹' χ.source ∩ range I) :=
    (mem_groupoid_of_pregroupoid.1 (IsManifold.compatible_of_mem_maximalAtlas
      (chart_mem_maximalAtlas i) (IsManifold.chart_mem_maximalAtlas c))).1
  have hsrc : ∀ x (hx : x ∈ P.dom i), x ∈ χ.source ↔ P.incl I i ⟨x, hx⟩ ∈ (chartAt H c).source := by
    intro x hx
    rw [hχ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, chart_target,
      mem_inter_iff, mem_preimage, ← chart_symm i ⟨x, hx⟩]
    exact and_iff_right hx
  obtain ⟨W, hW, hWe⟩ := continuousOn_iff'.1 (I.continuous_symm.comp_continuousOn hν.continuousOn)
    χ.source χ.open_source
  have hmem : ∀ b ∈ O ∩ W ∩ D, ∃ x, ∃ hx : x ∈ P.dom i, I x = ν b ∧ P.param i x = Q b ∧
      P.incl I i ⟨x, hx⟩ ∈ (chartAt H c).source := by
    rintro b ⟨⟨hbO, hbW⟩, hbD⟩
    obtain ⟨x, hx, hxb, hxQ⟩ := h b ⟨hbO, hbD⟩
    have h1 : I.symm (ν b) ∈ χ.source := (hWe.symm.subset ⟨hbW, hbO, hbD⟩).1
    rw [← hxb, I.left_inv] at h1
    exact ⟨x, hx, hxb, hxQ, (hsrc x hx).1 h1⟩
  refine ⟨c, O ∩ W, fun b => I (χ (I.symm (ν b))), hO.inter hW, ⟨haO, ?_⟩, ?_, fun b hb => ?_⟩
  · refine (hWe.subset ⟨?_, haO, ha⟩).1
    show I.symm (ν a) ∈ χ.source
    rw [← hza, I.left_inv]
    exact (hsrc z hz).2 (mem_chart_source H c)
  · refine hχs.comp (hν.mono fun b hb => ⟨hb.1.1, hb.2⟩) fun b hb => ?_
    obtain ⟨x, hx, hxb, -, hxc⟩ := hmem b hb
    rw [← hxb]
    exact ⟨by rw [mem_preimage, I.left_inv]; exact (hsrc x hx).2 hxc, mem_range_self x⟩
  · obtain ⟨x, hx, hxb, hxQ, hxc⟩ := hmem b hb
    have h1 : I (χ (I.symm (ν b))) = extChartAt I c (P.incl I i ⟨x, hx⟩) := by
      rw [← hxb, I.left_inv, ← chart_symm i ⟨x, hx⟩]
      rfl
    rw [← extChartAt_source I] at hxc
    show I (χ (I.symm (ν b))) ∈ _ ∧ P.desc I hP ((extChartAt I c).symm (I (χ (I.symm (ν b))))) = _
    rw [h1, (extChartAt I c).left_inv hxc]
    exact ⟨(extChartAt I c).map_source hxc, hxQ⟩

end Manifold.GluingPieces
