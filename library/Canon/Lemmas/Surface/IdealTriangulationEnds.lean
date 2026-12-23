/-
The boundary edges of an ideal triangulation are not compact; in a compact surface, every
component of the boundary meets the complement of an open part with an ideal triangulation.
-/
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# The ends of the boundary edges of an ideal triangulation

A boundary edge of an ideal triangulation is a closed subset of the triangulated surface that
is not compact: it is a copy of an open interval, whose two ends run to ideal vertices.  So if an
open part `U` of a compact surface `S` has an ideal triangulation, the closure in `S` of each
boundary edge leaves `U`, and every component of the boundary of `S` contains a point of the
complement of `U`: there is a marked point on each boundary component.

* `Surface.IdealTriangulation.eq_of_faceMap_eq_of_isBoundaryEdge`: the characteristic map of a
  face is injective on a side that is a boundary edge.
* `Surface.IdealTriangulation.not_isCompact_edgeSet_of_isBoundaryEdge`: a boundary edge is not
  compact.
* `Surface.IdealTriangulation.connectedComponentIn_boundary_inter_compl_nonempty`: in a compact
  surface, every component of the boundary meets the complement of a triangulated open part.
-/

open scoped Manifold ContDiff
open Set

namespace Surface.IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S]

/-- A point of a side that is a boundary edge is the image of no other point of its face. -/
theorem eq_of_faceMap_eq_of_isBoundaryEdge (T : IdealTriangulation S F E) {f : F} {k : Fin 3}
    (hb : T.IsBoundaryEdge (T.side f k)) {x y : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (h : T.faceMap f x = T.faceMap f y) : x = y := by
  rcases T.faceMap_eq_faceMap_iff.1 h with ⟨-, h⟩ | ⟨l, l', hne, hside, hl, -, -, -⟩
  · exact h
  · exfalso
    obtain ⟨p₀, -, huniq⟩ := hb
    obtain rfl := side_unique x.2 hl hx
    exact hne ((huniq (f, l) rfl).trans (huniq (f, l') hside.symm).symm)

/-- A boundary edge of an ideal triangulation is not compact: along the side of its face, it
runs to an ideal vertex. -/
theorem not_isCompact_edgeSet_of_isBoundaryEdge (T : IdealTriangulation S F E) {e : E}
    (hb : T.IsBoundaryEdge e) : ¬ IsCompact (T.edgeSet e) := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  intro hc
  let C : ℕ → Set S := fun n =>
    {s | ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 ∧
      (x : Fin 3 → ℝ) (k + 1) ≤ 1 / ((n : ℝ) + 2) ∧ T.faceMap f x = s}
  have hpre : ∀ n g, {x : idealTriangle | T.faceMap g x ∈ C n} =
      {x : idealTriangle | g = f ∧ (x : Fin 3 → ℝ) (k + 2) = 0 ∧
        (x : Fin 3 → ℝ) (k + 1) ≤ 1 / ((n : ℝ) + 2)} := by
    intro n g
    ext x
    constructor
    · rintro ⟨y, hy, hyn, hs⟩
      have hmem : T.faceMap g x ∈ T.edgeSet (T.side f k) := hs ▸ T.faceMap_mem_edgeSet hy
      obtain ⟨rfl, hx⟩ := (faceMap_mem_edgeSet_iff_of_isBoundaryEdge hb).1 hmem
      obtain rfl := T.eq_of_faceMap_eq_of_isBoundaryEdge hb hy hs
      exact ⟨rfl, hy, hyn⟩
    · rintro ⟨rfl, hx, hxn⟩
      exact ⟨x, hx, hxn, rfl⟩
  have hclosed : ∀ n, IsClosed (C n) := by
    intro n
    rw [T.isClosed_iff]
    intro g
    rw [hpre]
    by_cases hg : g = f
    · simp only [hg, true_and]
      exact (isClosed_eq ((continuous_apply (k + 2)).comp continuous_subtype_val)
        continuous_const).inter (isClosed_le ((continuous_apply (k + 1)).comp
          continuous_subtype_val) continuous_const)
    · simp [hg]
  have hfin : ∀ u : Finset ℕ, (T.edgeSet (T.side f k) ∩ ⋂ i ∈ u, C i).Nonempty := by
    intro u
    have h0 : (0 : ℝ) < 1 / ((u.sup id : ℕ) + 2) := by positivity
    have h1 : (1 : ℝ) / ((u.sup id : ℕ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ (u.sup id : ℕ) := Nat.cast_nonneg _
      linarith
    refine ⟨T.faceMap f ⟨sideAt k (1 / ((u.sup id : ℕ) + 2)), sideAt_mem k h0 h1⟩,
      T.faceMap_mem_edgeSet (sideAt_add_two k _), mem_iInter₂.2 fun i hi => ?_⟩
    refine ⟨_, sideAt_add_two k _, ?_, rfl⟩
    change sideAt k (1 / ((u.sup id : ℕ) + 2)) (k + 1) ≤ 1 / ((i : ℝ) + 2)
    rw [sideAt_add_one]
    have hle : (i : ℝ) ≤ (u.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hi
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨s, -, hs⟩ := hc.inter_iInter_nonempty C hclosed hfin
  obtain ⟨x, hx, -, hxs⟩ := mem_iInter.1 hs 0
  have hle : ∀ n : ℕ, (x : Fin 3 → ℝ) (k + 1) ≤ 1 / ((n : ℝ) + 2) := by
    intro n
    obtain ⟨y, hy, hyn, hys⟩ := mem_iInter.1 hs n
    obtain rfl := T.eq_of_faceMap_eq_of_isBoundaryEdge hb hy (hys.trans hxs.symm)
    exact hyn
  have hzero : (x : Fin 3 → ℝ) (k + 1) = 0 := by
    refine le_antisymm ?_ (x.2.1.1 (k + 1))
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have h2 := hle n
    have h3 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hk : k + 2 = k := by
    refine side_unique x.2 ?_ hx
    have : k + 2 + 2 = k + 1 := by
      fin_cases k <;> rfl
    rw [this, hzero]
  fin_cases k <;> simp at hk

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- In a compact surface, every component of the boundary meets the complement of an open part
that has an ideal triangulation: the closure of a boundary edge of the triangulation, which is
not compact, leaves the open part.  When the complement is a set of marked points, every
component of the boundary of a triangulated compact marked surface carries a marked point. -/
theorem connectedComponentIn_boundary_inter_compl_nonempty [CompactSpace S]
    [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S} (T : IdealTriangulation U F E)
    {x : S} (hx : x ∈ (𝓡∂ 2).boundary S) :
    (connectedComponentIn ((𝓡∂ 2).boundary S) x ∩ (U : Set S)ᶜ).Nonempty := by
  by_cases hxU : x ∈ U
  · obtain ⟨e, he, hxe⟩ := (T.coe_mem_boundary_iff ⟨x, hxU⟩).1 hx
    have hbd : IsClosed ((𝓡∂ 2).boundary S) :=
      (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
    have hsub : Subtype.val '' T.edgeSet e ⊆ (𝓡∂ 2).boundary S := by
      rintro _ ⟨y, hy, rfl⟩
      exact (T.coe_mem_boundary_iff y).2 ⟨e, he, hy⟩
    have hK : closure (Subtype.val '' T.edgeSet e) ⊆
        connectedComponentIn ((𝓡∂ 2).boundary S) x :=
      (((isPreconnected_edgeSet_of_isBoundaryEdge he).image _
        continuous_subtype_val.continuousOn).closure).subset_connectedComponentIn
        (subset_closure ⟨⟨x, hxU⟩, hxe, rfl⟩) (closure_minimal hsub hbd)
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hKU : closure (Subtype.val '' T.edgeSet e) ⊆ (U : Set S) := by
      intro y hy
      by_contra hyU
      exact (hempty ▸ (⟨hK hy, hyU⟩ : y ∈ _ ∩ (U : Set S)ᶜ) : y ∈ (∅ : Set S))
    have heq : Subtype.val '' T.edgeSet e = closure (Subtype.val '' T.edgeSet e) := by
      refine Subset.antisymm subset_closure fun y hy => ?_
      have h1 : (⟨y, hKU hy⟩ : U) ∈ closure (T.edgeSet e) := by
        rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
        exact hy
      rw [(isClosed_edgeSet_of_isBoundaryEdge he).closure_eq] at h1
      exact ⟨_, h1, rfl⟩
    have hcomp : IsCompact (Subtype.val '' T.edgeSet e) := by
      rw [heq]
      exact isClosed_closure.isCompact
    exact T.not_isCompact_edgeSet_of_isBoundaryEdge he
      (Topology.IsEmbedding.subtypeVal.isCompact_iff.2 hcomp)
  · exact ⟨x, mem_connectedComponentIn hx, hxU⟩

end Surface.IdealTriangulation
