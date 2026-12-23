/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallArcChart

/-!
# Finitely many points of one component of a wall curve lie in one wall chart

A wall chart that contains some points of a component of a wall curve is stretched along the wall
until it contains one more: the points of the wall which share a wall chart with the given ones are
open and closed.

## Main statements

* `Skein.IsWallCurve.exists_isWallChart_of_finite`: one wall chart for finitely many points.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

open KRel in
/-- **Finitely many points of one component of the wall in one wall chart.** -/
theorem IsWallCurve.exists_isWallChart_of_finite [T2Space S] {W : Set S} (hW : IsWallCurve I W)
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {x : S} (hx : x ∈ W) {P : Set S}
    (hP : P.Finite) (hPx : P ⊆ connectedComponentIn W x) :
    ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source ∧ P ⊆ e.source := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    obtain ⟨e, ψ, hψ, hxe⟩ := hW.exists_isWallChart hE o x hx
    exact ⟨e, ψ, hψ, hxe, empty_subset _⟩
  | @insert y P _ hPf ih =>
    obtain ⟨hy, hPx⟩ := insert_subset_iff.1 hPx
    -- the points of the wall which share a wall chart with the given ones
    set A : Set W := {w | ∃ e ψ, IsWallChart o W e ψ ∧ insert x P ⊆ e.source ∧
      (w : S) ∈ e.source} with hA
    obtain ⟨e₀, ψ₀, hψ₀, hxe₀, hPe₀⟩ := ih hPx
    have h₀ : insert x P ⊆ e₀.source := insert_subset hxe₀ hPe₀
    have hopen : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨e, ψ, hψ, hPe, hwe⟩
      exact Filter.mem_of_superset ((e.open_source.preimage continuous_subtype_val).mem_nhds hwe)
        fun w' hw' => ⟨e, ψ, hψ, hPe, hw'⟩
    have hclosed : IsClosed A := by
      refine isClosed_of_closure_subset fun w hw => ?_
      by_cases hwP : (w : S) ∈ insert x P
      · exact ⟨e₀, ψ₀, hψ₀, h₀, h₀ hwP⟩
      -- a wall chart at `w` whose domain contains none of the given points
      obtain ⟨e₁, ψ₁, hψ₁, hwe₁, he₁w, he₁U⟩ := KRel.exists_isWallChart hE o hW w.2
        ((hPf.insert x).isClosed.isOpen_compl.mem_nhds hwP)
      obtain ⟨ε, hε, hslide⟩ := hψ₁.exists_diffeomorph_slide
      -- a point of the wall near `w` which shares a wall chart with them
      have hopen₁ : IsOpen (e₁.symm '' Metric.ball 0 ε) :=
        e₁.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by
          rw [OpenPartialHomeomorph.symm_source, hψ₁.isFibreChart.target_eq]
          exact subset_univ _)
      have hw₁ : (w : S) ∈ e₁.symm '' Metric.ball 0 ε :=
        ⟨0, Metric.mem_ball_self hε, by rw [← he₁w, e₁.left_inv hwe₁]⟩
      obtain ⟨w', ⟨q, hq, hqw'⟩, e₂, ψ₂, hψ₂, hPe₂, hw'e₂⟩ := mem_closure_iff_nhds.1 hw _
        ((hopen₁.preimage continuous_subtype_val).mem_nhds hw₁)
      have hw'e₁ : (w' : S) ∈ e₁.source := hqw' ▸ hψ₁.symm_mem_source q
      have hnorm : ‖e₁ (w' : S)‖ < ε := by
        rw [← hqw', hψ₁.apply_symm]
        exact mem_ball_zero_iff.1 hq
      -- the slide of this point to `w`
      obtain ⟨Φ, hΦw, hΦid, hΦsrc, hΦW⟩ := hslide (w' : S) hw'e₁ w'.2 hnorm
      obtain ⟨e, ψ, hψ, hsrc⟩ := hψ₂.exists_isWallChart_image hE Φ hΦW fun z hz => by
        by_cases hz₁ : z ∈ e₁.source
        · exact hψ₁.isInteriorPoint (hΦsrc z hz₁)
        · rw [hΦid z hz₁]
          exact hψ₂.isInteriorPoint hz
      refine ⟨e, ψ, hψ, fun z hz => ?_, ?_⟩ <;> rw [hsrc]
      · exact ⟨z, hPe₂ hz, hΦid z fun h => he₁U h hz⟩
      · exact ⟨w', hw'e₂, by rw [hΦw, ← he₁w, e₁.left_inv hwe₁]⟩
    have hsub : connectedComponent (⟨x, hx⟩ : W) ⊆ A :=
      IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ ⟨e₀, ψ₀, hψ₀, h₀, hxe₀⟩
    rw [connectedComponentIn_eq_image hx] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨e, ψ, hψ, hPe, hwe⟩ := hsub hw
    exact ⟨e, ψ, hψ, hPe (mem_insert x P),
      insert_subset hwe fun z hz => hPe (mem_insert_of_mem x hz)⟩

end Skein
