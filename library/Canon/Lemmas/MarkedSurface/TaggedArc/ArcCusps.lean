/-
The pair of cusps of an arc in the universal cover of a triangulated marked surface.
-/
import Canon.Lemmas.FareySet.ArcOrbit
import Canon.Lemmas.FareySet.LiftedArc
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.MarkedSurface.ArcCurve.EdgeClosure
import Canon.Lemmas.MarkedSurface.ArcCurve.NoPolygon
import Canon.MarkedSurface.TaggedArc.Arc

/-!
# The cusps of the arcs of a marked surface

Let an ideal triangulation on a Farey set live in the universal cover `p : E → S \ M` of a
surface with marked points. A simple curve between marked points lifts to curves of `E` that run
from cusp to cusp, and their pairs of cusps form one orbit of the deck group. Isotopies fixing
the marked points keep the orbit, disjoint curves give pairs that do not cross, and the closure
of an interior edge of any triangulation on this Farey set is an arc with the pair of that edge.

## Main definitions and results

* `MarkedSurface.HasCuspPair p cusp X s`: a lift of the curve `X` joins the cusps of `s`.
* `MarkedSurface.exists_hasCuspPair`, `HasCuspPair.exists_smul_eq`, `HasCuspPair.pairCompatible`.
* `MarkedSurface.isSimpleArcCurve_closure_edgeSet`, `hasCuspPair_closure_edgeSet`: closed interior
  edges.
-/

open Filter Topology Set
open scoped Manifold unitInterval

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}

/-- A lift of the curve `X`, parametrised as a simple path between marked points off the marked
points and the boundary in between, runs from one cusp of the pair `s` to the other. -/
def HasCuspPair (p : E → {x : S // x ∉ (↑M : Set S)}) (cusp : C → Filter E) (X : Set S)
    (s : Sym2 C) : Prop :=
  ∃ γ : I → S, Continuous γ ∧ range γ = X ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
    (∀ x y, γ x = γ y → x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) ∧
    (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S) ∧
    ∃ u a b, FareySet.IsLiftedArc p cusp γ u a b ∧ s(a, b) = s

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A path which is simple up to its ends is injective inside. -/
theorem eq_of_apply_toUnitInterval_eq {γ : I → S}
    (h : ∀ x y, γ x = γ y → x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) (s t : Ioo (0 : ℝ) 1)
    (e : γ (FareySet.toUnitInterval s) = γ (FareySet.toUnitInterval t)) : s = t := by
  rcases h _ _ e with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Subtype.ext (congrArg Subtype.val h :)
  · exact absurd h (FareySet.toUnitInterval_ne_zero s)
  · exact absurd h (FareySet.toUnitInterval_ne_one s)

variable [T2Space S] [CompactSpace S]
variable (T : FareySet.IdealTriangulation G p cusp ι)

include T

omit [CompactSpace S] in
/-- Every curve that represents an arc has a pair of cusps. -/
theorem exists_hasCuspPair {X : Set S} (hX : IsSimpleArcCurve (𝓡∂ 2) M X) :
    ∃ s, HasCuspPair p cusp X s := by
  obtain ⟨⟨γ, hγ, hr, h0, h1, hinj, hint⟩, -⟩ := hX
  let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨e, he⟩ := T.isQuotientCoveringMap.surjective ⟨γ (FareySet.toUnitInterval t₀),
    (hint _ (FareySet.toUnitInterval_ne_zero t₀) (FareySet.toUnitInterval_ne_one t₀)).1⟩
  obtain ⟨u, a, b, -, hu⟩ := T.exists_isLiftedArc hγ h0 h1 (fun t n0 n1 => (hint t n0 n1).1) t₀ e
    (congrArg Subtype.val he)
  exact ⟨s(a, b), γ, hγ, hr, h0, h1, hinj, hint, u, a, b, hu, rfl⟩

omit [T2Space S] [CompactSpace S] in
/-- A translate of a pair of cusps of a curve is a pair of cusps of it. -/
theorem HasCuspPair.map {X : Set S} {s : Sym2 C} (h : HasCuspPair p cusp X s) (g : G) :
    HasCuspPair p cusp X (Sym2.map (fun c => g • c) s) := by
  obtain ⟨γ, hγ, hr, h0, h1, hinj, hint, u, a, b, hu, rfl⟩ := h
  exact ⟨γ, hγ, hr, h0, h1, hinj, hint, _, _, _, T.isLiftedArc_smul hu g, rfl⟩

/-- The pairs of cusps of one curve are translates of each other. -/
theorem HasCuspPair.exists_smul_eq {X : Set S} {s t : Sym2 C} (h : HasCuspPair p cusp X s)
    (h' : HasCuspPair p cusp X t) : ∃ g : G, Sym2.map (fun c => g • c) s = t := by
  obtain ⟨γ, hγ, hr, h0, h1, hinj, -, u, a, b, hu, rfl⟩ := h
  obtain ⟨γ', hγ', hr', h0', h1', hinj', -, u', a', b', hu', rfl⟩ := h'
  exact T.exists_smul_eq_of_range_eq M.finite_toSet hγ hγ' h0 h1 h0' h1'
    (eq_of_apply_toUnitInterval_eq hinj) (eq_of_apply_toUnitInterval_eq hinj')
    (hr.trans hr'.symm) hu hu'

/-- An isotopy fixing the marked points keeps the pairs of cusps. -/
theorem HasCuspPair.of_ambientIsotopic [LocallyConnectedSpace S] {X Y : Set S} {s : Sym2 C}
    (hY : IsSimpleArcCurve (𝓡∂ 2) M Y) (h : HasCuspPair p cusp X s)
    (hXY : AmbientIsotopic (↑M) X Y) : HasCuspPair p cusp Y s := by
  obtain ⟨γ, hγ, hr, h0, h1, hinj, -, u, a, b, hu, rfl⟩ := h
  obtain ⟨f, hf, hf0, hfix, hfXY⟩ := hXY
  obtain ⟨u', hu'⟩ := T.exists_isLiftedArc_isotopy M.finite_toSet f hf hf0 hfix hu 1
  obtain ⟨t, γ', hγ', hr', h0', h1', hinj', hint', v, a', b', hv, rfl⟩ := exists_hasCuspPair T hY
  obtain ⟨g, hg⟩ := T.exists_smul_eq_of_range_eq M.finite_toSet hγ'
    ((f 1).continuous.comp hγ) h0' h1'
    (by simpa [hfix 1 _ h0] using h0) (by simpa [hfix 1 _ h1] using h1)
    (eq_of_apply_toUnitInterval_eq hinj')
    (fun x y e => eq_of_apply_toUnitInterval_eq hinj x y ((f 1).injective e))
    (by rw [hr', range_comp, hr, hfXY]) hv hu'
  exact ⟨γ', hγ', hr', h0', h1', hinj', hint', _, _, _, T.isLiftedArc_smul hv g, hg⟩

omit [T2Space S] [CompactSpace S] in
/-- The pair of cusps of a simple curve crosses none of its translates, and curves which meet
only in marked points have pairs that cross no translate of each other. -/
theorem HasCuspPair.pairCompatible {X Y : Set S} {s t : Sym2 C} (h : HasCuspPair p cusp X s)
    (h' : HasCuspPair p cusp Y t) (hXY : X = Y ∧ s = t ∨ X ∩ Y ⊆ ↑M) :
    FareySet.PairCompatible G s t := by
  intro g
  rcases hXY with ⟨rfl, rfl⟩ | hXY
  · obtain ⟨γ, -, -, -, -, hinj, -, u, a, b, hu, rfl⟩ := h
    exact T.not_crosses_smul_of_injective hu (eq_of_apply_toUnitInterval_eq hinj) g
  · obtain ⟨γ, -, hr, -, -, -, hint, u, a, b, hu, rfl⟩ := h
    obtain ⟨γ', -, hr', -, -, -, -, u', a', b', hu', rfl⟩ := h'
    refine T.not_crosses_smul_of_disjoint hu hu' (fun x y e => ?_) g
    refine (hint _ (FareySet.toUnitInterval_ne_zero x) (FareySet.toUnitInterval_ne_one x)).1
      (hXY ⟨hr ▸ mem_range_self _, ?_⟩)
    rw [e, ← hr']
    exact mem_range_self _

omit [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] [CompactSpace S] in
/-- An inner edge of a triangulation on the Farey set is not a boundary edge of the triangulation
of the surface under it, and conversely. -/
theorem isBoundaryEdge_iff_not_isInnerEdge {n : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G T.label T₀.side π) (i : ι) :
    T₀.IsBoundaryEdge i ↔ ¬ T.IsInnerEdge i := by
  rw [FareySet.IdealTriangulation.LiesOver.isInnerEdge_iff
    ⟨π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff⟩, not_not]
  rfl

/-- The closure of an inner edge is a simple curve with the pair of cusps of the edge. -/
theorem hasCuspPair_closure_edgeSet {n : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G T.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp T.label T₀ π) {i : ι} (hi : T.IsInnerEdge i) {s : Sym2 C}
    (hs : T.label s = some i) :
    HasCuspPair p cusp (closure (Subtype.val '' T₀.edgeSet i)) s := by
  obtain ⟨f, k, rfl⟩ := T₀.side_surjective i
  obtain ⟨v, x, y, hc, hvx⟩ := hπ.surj (f, k)
  obtain ⟨γ, hγ, hr, h0, h1, hinj, hγu⟩ := T₀.exists_path_closure_edgeArc M.finite_toSet f k
  have hb : ¬ T₀.IsBoundaryEdge (T₀.side f k) := by
    rw [isBoundaryEdge_iff_not_isInnerEdge T hπ, not_not]
    exact hi
  have hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S := by
    intro t n0 n1
    rw [hγu t n0 n1]
    exact ⟨(FareySet.edgeArc T₀ f k _).2, T₀.notMem_boundary_of_mem_edgeSet M.finite_toSet hb
      (FareySet.range_edgeArc T₀ f k ▸ mem_range_self _)⟩
  obtain ⟨L, hLc, hLp, hL0, hL1⟩ := T.exists_lift_edgeArc hL hc
  rw [hvx] at hLp
  have hu : FareySet.IsLiftedArc p cusp γ L v x :=
    ⟨hLc, fun t => by
      rw [hLp, hγu _ (FareySet.toUnitInterval_ne_zero t) (FareySet.toUnitInterval_ne_one t)]
      rfl, hL0, hL1⟩
  have hpair : HasCuspPair p cusp (closure (Subtype.val '' T₀.edgeSet (T₀.side f k))) s(v, x) :=
    ⟨γ, hγ, hr, h0, h1, hinj, hint, L, v, x, hu, rfl⟩
  obtain ⟨g, rfl⟩ := T.exists_smul_eq _ s _ (by rw [hπ.label_eq v x y hc, hvx]) hs
  exact hpair.map T g

/-- **The closure of an inner edge represents an arc.** -/
theorem isSimpleArcCurve_closure_edgeSet {n : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G T.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp T.label T₀ π) {i : ι} (hi : T.IsInnerEdge i) :
    IsSimpleArcCurve (𝓡∂ 2) M (closure (Subtype.val '' T₀.edgeSet i)) := by
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  obtain ⟨γ, hγ, hr, h0, h1, hinj, hint, -⟩ := hasCuspPair_closure_edgeSet T hπ hL hi hs
  refine ⟨⟨γ, hγ, hr, h0, h1, hinj, hint⟩, ?_⟩
  rintro ⟨φ, hφ, hφinj, hsub, hcirc, hvert⟩
  exact not_exists_disc_bounded_by_edge T hπ hL M.finite_toSet
    (by rw [isBoundaryEdge_iff_not_isInnerEdge T hπ, not_not]; exact hi)
    φ hφ hφinj (fun z hz => (hvert z hz).1) hsub hcirc

end MarkedSurface
