/-
A finite subset of a Hausdorff manifold modelled on a normed space lies in one chart.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# A finite set of points of a manifold lies in one chart

Let `M` be a Hausdorff manifold of class `C^n` modelled on a nontrivial normed space `E`, with
the model with corners `𝓘(𝕜, E)`.  Every finite subset of `M` is contained in the source of one
chart of the maximal atlas (`IsManifold.exists_mem_maximalAtlas_subset_source`).

The chart is built one point at a time.  Given a chart `φ` around the points found so far and a
new point `x` outside its source, restrict `φ` to a neighbourhood of the old points with bounded
image, restrict a chart at `x` to a small neighbourhood of `x` disjoint from the first one, and
move its image far away by a translation of `E`.  The two restricted charts have disjoint
sources and disjoint targets, and their disjoint union is a chart of the maximal atlas: membership
in the maximal atlas is a local property (`StructureGroupoid.mem_maximalAtlas_of_forall_restr`).

## Main results

* `StructureGroupoid.mem_maximalAtlas_of_forall_restr`: an open partial homeomorphism whose
  restrictions to neighbourhoods of the points of its source are in the maximal atlas is in the
  maximal atlas.
* `StructureGroupoid.disjointUnion_mem_maximalAtlas`: the disjoint union of two charts of the
  maximal atlas is in the maximal atlas.
* `StructureGroupoid.trans_mem_maximalAtlas`: a chart of the maximal atlas followed by an element
  of the groupoid is in the maximal atlas.
* `addRight_mem_contDiffGroupoid`: translations of a normed space are in the groupoid of `C^n`
  transformations.
* `IsManifold.exists_mem_maximalAtlas_subset_source`: a finite set lies in one chart.
-/

open Set OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

namespace StructureGroupoid

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : StructureGroupoid H}

/-- **Membership in the maximal atlas is local.**  An open partial homeomorphism `χ` from a
charted space to its model is in the maximal atlas of a structure groupoid as soon as every
point of its source has an open neighbourhood `s` such that the restriction of `χ` to `s` is in
the maximal atlas. -/
theorem mem_maximalAtlas_of_forall_restr {χ : OpenPartialHomeomorph M H}
    (h : ∀ x ∈ χ.source, ∃ s, IsOpen s ∧ x ∈ s ∧ χ.restr s ∈ G.maximalAtlas M) :
    χ ∈ G.maximalAtlas M := by
  intro e' he'
  constructor
  · refine G.locality fun y hy => ?_
    have hy1 : y ∈ χ.target := hy.1
    obtain ⟨s, hs, hxs, hmem⟩ := h (χ.symm y) (χ.map_target hy1)
    have hs' : IsOpen (χ.source ∩ s) := χ.open_source.inter hs
    have himg : IsOpen (χ '' (χ.source ∩ s)) := χ.isOpen_image_source_inter hs
    refine ⟨χ '' (χ.source ∩ s), himg, ⟨χ.symm y, ⟨χ.map_target hy1, hxs⟩, χ.right_inv hy1⟩, ?_⟩
    have h1 : χ.restr (χ.source ∩ s) ∈ G.maximalAtlas M :=
      mem_maximalAtlas_of_eqOnSource χ.restr_inter_source hmem
    exact G.mem_of_eqOnSource (h1 e' he').1
      (Setoid.symm (χ.restr_symm_trans hs' himg inter_subset_left))
  · refine G.locality fun y hy => ?_
    have hy1 : y ∈ e'.target := hy.1
    have hy2 : e'.symm y ∈ χ.source := hy.2
    obtain ⟨s, hs, hxs, hmem⟩ := h (e'.symm y) hy2
    have ht : IsOpen (e'.target ∩ e'.symm ⁻¹' s) := by
      rw [← e'.image_source_inter_eq']
      exact e'.isOpen_image_source_inter hs
    exact ⟨e'.target ∩ e'.symm ⁻¹' s, ht, ⟨hy1, hxs⟩,
      G.mem_of_eqOnSource (hmem e' he').2 (Setoid.symm (χ.symm_trans_restr e' hs))⟩

/-- The disjoint union of two charts of the maximal atlas of a structure groupoid, with disjoint
sources and disjoint targets, is a chart of the maximal atlas. -/
theorem disjointUnion_mem_maximalAtlas {e e' : OpenPartialHomeomorph M H}
    [∀ x, Decidable (x ∈ e.source)] [∀ y, Decidable (y ∈ e.target)]
    (he : e ∈ G.maximalAtlas M) (he' : e' ∈ G.maximalAtlas M)
    (hs : Disjoint e.source e'.source) (ht : Disjoint e.target e'.target) :
    e.disjointUnion e' hs ht ∈ G.maximalAtlas M := by
  refine mem_maximalAtlas_of_forall_restr fun x hx => ?_
  have hsrc : (e.disjointUnion e' hs ht).source = e.source ∪ e'.source := rfl
  have hfun : ∀ y, e.disjointUnion e' hs ht y = e.source.piecewise e e' y := fun y => rfl
  rw [hsrc] at hx
  rcases hx with hx | hx
  · refine ⟨e.source, e.open_source, hx, mem_maximalAtlas_of_eqOnSource ⟨?_, ?_⟩ he⟩
    · rw [restr_source' _ _ e.open_source, hsrc, union_inter_cancel_left]
    · intro y hy
      rw [restr_source' _ _ e.open_source] at hy
      change e.disjointUnion e' hs ht y = e y
      rw [hfun, piecewise_eq_of_mem _ _ _ hy.2]
  · refine ⟨e'.source, e'.open_source, hx, mem_maximalAtlas_of_eqOnSource ⟨?_, ?_⟩ he'⟩
    · rw [restr_source' _ _ e'.open_source, hsrc, union_inter_cancel_right]
    · intro y hy
      rw [restr_source' _ _ e'.open_source] at hy
      change e.disjointUnion e' hs ht y = e' y
      rw [hfun, piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hs hy.2)]

/-- A chart of the maximal atlas of a structure groupoid followed by an element of the groupoid
is a chart of the maximal atlas. -/
theorem trans_mem_maximalAtlas {e : OpenPartialHomeomorph M H} {f : OpenPartialHomeomorph H H}
    (he : e ∈ G.maximalAtlas M) (hf : f ∈ G) : e ≫ₕ f ∈ G.maximalAtlas M := by
  intro e' he'
  constructor
  · rw [trans_symm_eq_symm_trans_symm, trans_assoc]
    exact G.trans (G.symm hf) (he e' he').1
  · rw [← trans_assoc]
    exact G.trans (he e' he').2 hf

end StructureGroupoid

section Translation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The translations of a normed space are in the groupoid of `C^n` transformations of the
space, for the model with corners `𝓘(𝕜, E)`. -/
theorem addRight_mem_contDiffGroupoid (n : WithTop ℕ∞) (v : E) :
    (Homeomorph.addRight v).toOpenPartialHomeomorph ∈ contDiffGroupoid n 𝓘(𝕜, E) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · exact (contDiff_id.add contDiff_const).contDiffOn
  · exact (contDiff_id.add contDiff_const).contDiffOn

end Translation

namespace IsManifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Nontrivial E] {n : WithTop ℕ∞} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) n M] [Nonempty M]

/-- **A finite set lies in one chart.**  In a nonempty Hausdorff manifold of class `C^n`
modelled on a nontrivial normed space, every finite set of points is contained in the source of
one chart of the maximal atlas. -/
theorem exists_mem_maximalAtlas_subset_source {F : Set M} (hF : F.Finite) :
    ∃ φ ∈ maximalAtlas 𝓘(𝕜, E) n M, F ⊆ φ.source := by
  classical
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty M›
    exact ⟨chartAt E x, chart_mem_maximalAtlas x, empty_subset _⟩
  | @insert x F hx hF ih =>
    obtain ⟨φ, hφ, hFφ⟩ := ih
    by_cases hxφ : x ∈ φ.source
    · exact ⟨φ, hφ, insert_subset hxφ hFφ⟩
    -- separate the old points from the new one
    obtain ⟨U, U', hU, hU', hFU, hxU', hdisj⟩ := SeparatedNhds.of_isCompact_isCompact
      hF.isCompact isCompact_singleton (disjoint_singleton_right.2 hx)
    have hxU' : x ∈ U' := hxU' rfl
    -- a bound for the images of the old points
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ F, ‖φ y‖ < R := by
      obtain ⟨R, hR⟩ := (hF.image fun y => ‖φ y‖).bddAbove
      exact ⟨R + 1, fun y hy => lt_of_le_of_lt (hR (mem_image_of_mem _ hy)) (lt_add_one R)⟩
    obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm 𝕜 E (R + 1 + ‖chartAt E x x‖)
    -- the two restricted charts
    have hs₁ : IsOpen (U ∩ (φ.source ∩ φ ⁻¹' Metric.ball 0 R)) :=
      hU.inter (φ.isOpen_inter_preimage Metric.isOpen_ball)
    have hs₂ : IsOpen (U' ∩ ((chartAt E x).source ∩
        chartAt E x ⁻¹' Metric.ball (chartAt E x x) 1)) :=
      hU'.inter ((chartAt E x).isOpen_inter_preimage Metric.isOpen_ball)
    set φ₁ := φ.restr (U ∩ (φ.source ∩ φ ⁻¹' Metric.ball 0 R)) with hφ₁
    set ψ₁ := (chartAt E x).restr (U' ∩ ((chartAt E x).source ∩
      chartAt E x ⁻¹' Metric.ball (chartAt E x x) 1)) with hψ₁
    set ψ' := ψ₁ ≫ₕ (Homeomorph.addRight v).toOpenPartialHomeomorph with hψ'
    have hφ₁mem : φ₁ ∈ maximalAtlas 𝓘(𝕜, E) n M :=
      restr_mem_maximalAtlas (contDiffGroupoid n 𝓘(𝕜, E)) hφ hs₁
    have hψ'mem : ψ' ∈ maximalAtlas 𝓘(𝕜, E) n M :=
      StructureGroupoid.trans_mem_maximalAtlas
        (restr_mem_maximalAtlas (contDiffGroupoid n 𝓘(𝕜, E)) (chart_mem_maximalAtlas x) hs₂)
        (addRight_mem_contDiffGroupoid n v)
    have hφ₁src : φ₁.source = φ.source ∩ (U ∩ (φ.source ∩ φ ⁻¹' Metric.ball 0 R)) :=
      restr_source' _ _ hs₁
    have hψ'src : ψ'.source = (chartAt E x).source ∩ (U' ∩ ((chartAt E x).source ∩
        chartAt E x ⁻¹' Metric.ball (chartAt E x x) 1)) := by
      have h1 : ψ'.source = ψ₁.source := by
        rw [hψ', trans_source]
        simp
      rw [h1, hψ₁, restr_source' _ _ hs₂]
    have hφ₁tgt : φ₁.target ⊆ Metric.ball 0 R := by
      intro z hz
      rw [← φ₁.image_source_eq_target] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [hφ₁src] at hw
      exact hw.2.2.2
    have hψ'tgt : ψ'.target ⊆ Metric.ball (chartAt E x x + v) 1 := by
      intro z hz
      rw [← ψ'.image_source_eq_target] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [hψ'src] at hw
      have h1 : chartAt E x w ∈ Metric.ball (chartAt E x x) 1 := hw.2.2.2
      change chartAt E x w + v ∈ Metric.ball (chartAt E x x + v) 1
      rw [Metric.mem_ball, dist_add_right]
      exact h1
    have hsd : Disjoint φ₁.source ψ'.source := by
      rw [hφ₁src, hψ'src]
      exact hdisj.mono (fun y hy => hy.2.1) fun y hy => hy.2.1
    have htd : Disjoint φ₁.target ψ'.target := by
      refine (disjoint_left.2 fun z hz hz' => ?_).mono hφ₁tgt hψ'tgt
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_eq_norm] at hz'
      have h1 : ‖v‖ ≤ ‖z‖ + ‖z - (chartAt E x x + v)‖ + ‖chartAt E x x‖ := by
        have h2 : v = z - (z - (chartAt E x x + v)) - chartAt E x x := by abel
        calc ‖v‖ = ‖z - (z - (chartAt E x x + v)) - chartAt E x x‖ := by rw [← h2]
          _ ≤ ‖z - (z - (chartAt E x x + v))‖ + ‖chartAt E x x‖ := norm_sub_le _ _
          _ ≤ ‖z‖ + ‖z - (chartAt E x x + v)‖ + ‖chartAt E x x‖ := by
            gcongr
            exact norm_sub_le _ _
      linarith
    refine ⟨φ₁.disjointUnion ψ' hsd htd,
      StructureGroupoid.disjointUnion_mem_maximalAtlas hφ₁mem hψ'mem hsd htd, ?_⟩
    change insert x F ⊆ φ₁.source ∪ ψ'.source
    rw [insert_subset_iff]
    refine ⟨Or.inr ?_, fun y hy => Or.inl ?_⟩
    · rw [hψ'src]
      exact ⟨mem_chart_source E x, hxU', mem_chart_source E x, Metric.mem_ball_self one_pos⟩
    · rw [hφ₁src]
      refine ⟨hFφ hy, hFU hy, hFφ hy, ?_⟩
      rw [mem_preimage, Metric.mem_ball, dist_zero_right]
      exact hR y hy

end IsManifold
