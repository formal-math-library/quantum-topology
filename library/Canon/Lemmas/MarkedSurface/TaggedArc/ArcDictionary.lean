/-
Arcs of a marked surface are the orbits of simple inner pairs of cusps.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcCusps
import Canon.Lemmas.MarkedSurface.TaggedArc.Straighten

/-!
# Arcs as orbits of pairs of cusps

For a surface with marked points whose complement has a triangulation in a universal cover with
its Farey set, the arcs are the orbits of simple pairs of cusps with cusps on both sides: the
pairs of cusps of a representative give the orbit, straightening gives injectivity and every
such pair is an edge of a triangulation reached by flips, whose closed edge is an arc. Arcs are
compatible exactly when their orbits are, so that the ideal triangulations by arcs are exactly
the edge sets of the triangulations on the Farey set.

## Main definitions and results

* `MarkedSurface.arcOrbit`: the orbit of an arc; `arcOrbit_bijective`, `compatible_arcOrbit_iff`.
* `MarkedSurface.isIdealTriangulation_iff_image_arcOrbit`,
  `MarkedSurface.exists_arcs_eq_image_arcOrbit`: ideal triangulations.
-/

open Filter Topology Set
open scoped Manifold unitInterval

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  (T : FareySet.IdealTriangulation G p cusp ι)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] [CompactSpace S] in
/-- The triangulation of the surface under a triangulation on the Farey set, with its lifts. -/
theorem exists_surface_hasFaceLifts : ∃ (n : ℕ)
    (T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3), FareySet.IdealTriangulation.IsCornerMap G T.label T₀.side π ∧
      FareySet.HasFaceLifts p cusp T.label T₀ π := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  exact ⟨n, T₀, π, ⟨h1, h2, h3, h4⟩, h5⟩

include T in
/-- The pair of cusps of an arc curve is a simple pair with cusps on both sides. -/
theorem HasCuspPair.isInnerPair_and_isSimplePair {X : Set S} (hX : IsSimpleArcCurve (𝓡∂ 2) M X)
    {s : Sym2 C} (h : HasCuspPair p cusp X s) :
    FareySet.IsInnerPair s ∧ FareySet.IsSimplePair G s := by
  have := T.isFareyAction
  obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts T
  have hdiag : ¬ s.IsDiag := fun hd =>
    hX.2 (cutsOutUnpuncturedPolygon_of_hasCuspPair T hπ hL h (Or.inl hd))
  refine ⟨?_, hdiag, h.pairCompatible T h (Or.inl ⟨rfl, rfl⟩)⟩
  by_contra hn
  -- a pair without cusps on one side is a boundary edge
  have he : T.IsEdge s := by
    by_contra hne
    obtain ⟨t, -, hc⟩ := T.exists_crosses s hdiag (T.label_eq_none_of_not_isEdge hne)
    exact FareySet.not_crosses_of_not_isInnerPair hn t hc
  obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp he
  exact hX.2 (cutsOutUnpuncturedPolygon_of_hasCuspPair T hπ hL h
    (Or.inr ⟨i, hi, fun hin => hn ((T.isInnerPair_iff hi).mpr hin)⟩))

include T in
/-- An arc curve has a pair of cusps that is simple and inner. -/
theorem exists_hasCuspPair_of_isSimpleArcCurve {X : Set S} (hX : IsSimpleArcCurve (𝓡∂ 2) M X) :
    ∃ s, HasCuspPair p cusp X s ∧ FareySet.IsInnerPair s ∧ FareySet.IsSimplePair G s := by
  obtain ⟨s, hs⟩ := exists_hasCuspPair T hX
  exact ⟨s, hs, hs.isInnerPair_and_isSimplePair T hX⟩

/-- The orbit of the pairs of cusps of an arc. -/
noncomputable def arcOrbit : Arc (𝓡∂ 2) M → FareySet.ArcOrbit C G :=
  Quot.lift
    (fun X => FareySet.ArcOrbit.mk _ (exists_hasCuspPair_of_isSimpleArcCurve T X.2).choose_spec.2.1
      (exists_hasCuspPair_of_isSimpleArcCurve T X.2).choose_spec.2.2)
    fun X Y hXY => by
      have : LocallyConnectedSpace S :=
        ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
      exact FareySet.ArcOrbit.mk_eq_mk_iff.mpr
        (((exists_hasCuspPair_of_isSimpleArcCurve T X.2).choose_spec.1.of_ambientIsotopic T Y.2
          hXY).exists_smul_eq T (exists_hasCuspPair_of_isSimpleArcCurve T Y.2).choose_spec.1)

/-- The orbit of an arc is that of any pair of cusps of any representative. -/
theorem arcOrbit_eq_mk {a : Arc (𝓡∂ 2) M} {X : Set S} (ha : a.IsRepresentative X) {s : Sym2 C}
    (h : HasCuspPair p cusp X s) :
    ∃ (hi : FareySet.IsInnerPair s) (hs : FareySet.IsSimplePair G s),
      arcOrbit T a = FareySet.ArcOrbit.mk s hi hs := by
  obtain ⟨hX, rfl⟩ := ha
  obtain ⟨hi, hs⟩ := h.isInnerPair_and_isSimplePair T hX
  refine ⟨hi, hs, ?_⟩
  exact FareySet.ArcOrbit.mk_eq_mk_iff
    (hi := (exists_hasCuspPair_of_isSimpleArcCurve T hX).choose_spec.2.1)
    (hs := (exists_hasCuspPair_of_isSimpleArcCurve T hX).choose_spec.2.2) |>.mpr
    ((exists_hasCuspPair_of_isSimpleArcCurve T hX).choose_spec.1.exists_smul_eq T h)

/-- The arc of a closed inner edge of a triangulation on the Farey set. -/
theorem arcOrbit_edge (U : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp U.label T₀ π) {i : ι} (hi : U.IsInnerEdge i) {s : Sym2 C}
    (hs : U.label s = some i) : ∃ (hin : FareySet.IsInnerPair s) (hsim : FareySet.IsSimplePair G s),
      arcOrbit T (Arc.mk _ (isSimpleArcCurve_closure_edgeSet U hπ hL hi)) =
        FareySet.ArcOrbit.mk s hin hsim :=
  arcOrbit_eq_mk T ⟨_, rfl⟩ (hasCuspPair_closure_edgeSet U hπ hL hi hs)

/-- An arc whose orbit is an edge of a triangulation on the Farey set is its closed edge. -/
theorem isRepresentative_closure_edgeSet_of_arcOrbit
    (U : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp U.label T₀ π) {i : ι} {a : Arc (𝓡∂ 2) M} {s : Sym2 C}
    {hin : FareySet.IsInnerPair s} {hsim : FareySet.IsSimplePair G s}
    (ha : arcOrbit T a = FareySet.ArcOrbit.mk s hin hsim) (hs : U.label s = some i) :
    a.IsRepresentative (closure (Subtype.val '' T₀.edgeSet i)) := by
  have := T.isFareyAction
  have hi : U.IsInnerEdge i := (U.isInnerPair_iff hs).mp hin
  obtain ⟨⟨X, hX⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨t, ht, -, -⟩ := exists_hasCuspPair_of_isSimpleArcCurve T hX
  obtain ⟨hti, htsim, hta⟩ := arcOrbit_eq_mk T (a := Arc.mk X hX) ⟨hX, rfl⟩ ht
  obtain ⟨g, hg⟩ := FareySet.ArcOrbit.mk_eq_mk_iff.mp (hta.symm.trans ha)
  refine ⟨isSimpleArcCurve_closure_edgeSet U hπ hL hi, (Quot.sound ?_).symm⟩
  exact ambientIsotopic_closure_edgeSet U hπ hL (hg ▸ ht.map T g) hs hi

/-- **An arc is determined by its orbit.** -/
theorem arcOrbit_injective : Function.Injective (arcOrbit T) := by
  have := T.isFareyAction
  intro a b hab
  obtain ⟨s, hi, hsim, ha⟩ := (arcOrbit T a).exists_mk
  obtain ⟨U, -, hU⟩ := T.exists_subset_arcs (X := {arcOrbit T a}) (pairwise_singleton _ _)
  have he : U.IsEdge s := by rw [← U.mk_mem_arcs_iff (hi := hi) (hs := hsim), ha]; exact hU rfl
  obtain ⟨i, hli⟩ := U.isEdge_iff_exists.mp he
  obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts U
  obtain ⟨h₁, e₁⟩ := isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL ha.symm hli
  obtain ⟨h₂, e₂⟩ := isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL
    (hab.symm.trans ha.symm) hli
  rw [← e₁, ← e₂]

/-- **Every simple inner orbit is that of an arc.** -/
theorem arcOrbit_surjective : Function.Surjective (arcOrbit T) := by
  have := T.isFareyAction
  intro o
  obtain ⟨s, hi, hsim, rfl⟩ := o.exists_mk
  obtain ⟨U, -, hU⟩ := T.exists_subset_arcs (X := {FareySet.ArcOrbit.mk s hi hsim})
    (pairwise_singleton _ _)
  obtain ⟨i, hli⟩ := U.isEdge_iff_exists.mp ((U.mk_mem_arcs_iff).mp (hU rfl))
  obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts U
  obtain ⟨_, _, h⟩ := arcOrbit_edge T U hπ hL ((U.isInnerPair_iff hli).mp hi) hli
  exact ⟨_, h⟩

/-- The orbit map is a bijection from the arcs to the simple inner orbits. -/
theorem arcOrbit_bijective : Function.Bijective (arcOrbit T) :=
  ⟨arcOrbit_injective T, arcOrbit_surjective T⟩

/-- **Arcs are compatible exactly when their orbits are.** -/
theorem compatible_arcOrbit_iff (a b : Arc (𝓡∂ 2) M) :
    (arcOrbit T a).Compatible (arcOrbit T b) ↔ a.Compatible b := by
  have := T.isFareyAction
  constructor
  · intro h
    by_cases hab : a = b
    · exact Or.inl hab
    obtain ⟨s, hi, hsim, ha⟩ := (arcOrbit T a).exists_mk
    obtain ⟨t, hi', hsim', hb⟩ := (arcOrbit T b).exists_mk
    obtain ⟨U, -, hU⟩ := T.exists_subset_arcs (X := {arcOrbit T a, arcOrbit T b})
      (pairwise_pair.mpr fun _ => ⟨h, h.symm⟩)
    obtain ⟨i, hli⟩ := U.isEdge_iff_exists.mp
      ((U.mk_mem_arcs_iff (hi := hi) (hs := hsim)).mp (by rw [ha]; exact hU (by simp)))
    obtain ⟨j, hlj⟩ := U.isEdge_iff_exists.mp
      ((U.mk_mem_arcs_iff (hi := hi') (hs := hsim')).mp (by rw [hb]; exact hU (by simp)))
    obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts U
    have r₁ := isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL ha.symm hli
    have r₂ := isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL hb.symm hlj
    have hij : i ≠ j := by
      rintro rfl
      obtain ⟨_, e₁⟩ := r₁
      obtain ⟨_, e₂⟩ := r₂
      exact hab (e₁.symm.trans e₂)
    refine Or.inr ⟨_, _, r₁, r₂, fun x ⟨hx, hx'⟩ => ?_⟩
    by_contra hxM
    have key : ∀ k, x ∈ closure (Subtype.val '' T₀.edgeSet k) →
        (⟨x, hxM⟩ : {x : S // x ∉ (↑M : Set S)}) ∈ T₀.edgeSet k := fun k hk => by
      obtain ⟨f, l, rfl⟩ := T₀.side_surjective k
      rw [← FareySet.range_edgeArc] at hk ⊢
      rw [← (FareySet.isClosedEmbedding_edgeArc T₀ f l).isClosed_range.closure_eq]
      exact closure_subtype.2 hk
    exact Set.disjoint_left.1 (T₀.edgeSet_disjoint hij) (key i hx) (key j hx')
  · rintro (rfl | ⟨X, Y, hX, hY, hXY⟩)
    · exact FareySet.ArcOrbit.compatible_self _
    obtain ⟨hXa, -⟩ := id hX
    obtain ⟨hYb, -⟩ := id hY
    obtain ⟨s, hs, -, -⟩ := exists_hasCuspPair_of_isSimpleArcCurve T hXa
    obtain ⟨t, ht, -, -⟩ := exists_hasCuspPair_of_isSimpleArcCurve T hYb
    obtain ⟨_, _, ea⟩ := arcOrbit_eq_mk T hX hs
    obtain ⟨_, _, eb⟩ := arcOrbit_eq_mk T hY ht
    rw [ea, eb, FareySet.ArcOrbit.compatible_mk_iff]
    exact hs.pairCompatible T ht (Or.inr hXY)

/-- **Ideal triangulations by arcs are the maximal sets of pairwise compatible orbits.** -/
theorem isIdealTriangulation_iff_image_arcOrbit (X : Set (Arc (𝓡∂ 2) M)) :
    IsIdealTriangulation X ↔ (arcOrbit T '' X).Pairwise FareySet.ArcOrbit.Compatible ∧
      ∀ o, (∀ o' ∈ arcOrbit T '' X, o.Compatible o') → o ∈ arcOrbit T '' X := by
  refine and_congr ?_ ?_
  · rw [(arcOrbit_injective T).injOn.pairwise_image]
    exact forall₅_congr fun a _ b _ _ => (compatible_arcOrbit_iff T a b).symm
  · simp only [(arcOrbit_surjective T).forall, forall_mem_image, compatible_arcOrbit_iff,
      (arcOrbit_injective T).mem_set_image]

/-- **An ideal triangulation is the set of arcs of a triangulation on the Farey set**, reached
from a given one by flips. -/
theorem exists_arcs_eq_image_arcOrbit {X : Set (Arc (𝓡∂ 2) M)} (hX : IsIdealTriangulation X) :
    ∃ U, Relation.ReflTransGen
      (fun U U' : FareySet.IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U ∧
      U.arcs = arcOrbit T '' X := by
  have := T.isFareyAction
  obtain ⟨h1, h2⟩ := (isIdealTriangulation_iff_image_arcOrbit T X).mp hX
  exact T.exists_arcs_eq_of_maximal h1 h2

end MarkedSurface
