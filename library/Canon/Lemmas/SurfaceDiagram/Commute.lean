/-
Kauffman triples on a link diagram: counting crossings, surgeries in disjoint charts.
-/
import Canon.Lemmas.SurfaceDiagram.Loops
import Canon.Lemmas.SurfaceDiagram.Smoothing
import Canon.Lemmas.SurfaceDiagram.Surgery

/-!
# Kauffman triples commute

Smoothing a crossing of a link diagram lowers the number of crossings by one, and two smoothings
at different crossings can be performed in either order: surgeries in crossing charts with
disjoint domains commute.  A surgery also commutes with the removal of a trivial loop that its
chart misses.

## Main results

* `Skein.SurfaceDiagram.IsSurgery.comm`: surgeries in charts with disjoint domains commute.
* `Skein.SurfaceDiagram.IsKauffmanTriple.ncard_crossings`: a smoothing has one crossing less.
* `Skein.SurfaceDiagram.exists_isKauffmanTriple`: a diagram with a crossing has a Kauffman
  triple over it.
* `Skein.SurfaceDiagram.IsotopicB.ncard_crossings`: isotopic diagrams have equally many
  crossings.
* `Skein.SurfaceDiagram.IsKauffmanTriple.exists_of_isotopic`: a Kauffman triple can be carried
  along an isotopy of its diagram.
* `Skein.SurfaceDiagram.IsKauffmanTriple.exists_commute`: two Kauffman triples over one diagram
  have isotopic smoothings or, up to isotopy, common second smoothings.
* `Skein.SurfaceDiagram.IsKauffmanTriple.exists_of_isLoopRemovalOf`: a Kauffman triple commutes,
  up to isotopy, with the removal of a trivial loop.
* `Skein.SurfaceDiagram.IsSurgery.isLoopRemovalOf`: a surgery commutes with the removal of a
  trivial loop away from its chart.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- Surgeries in two charts with disjoint domains commute: if `D₁` and `D₂` are the surgeries of
`D` in the charts `e` and `e'`, then the surgery of `D₁` in `e'` is also the surgery of `D₂` in
`e`. -/
theorem IsSurgery.comm [IsManifold (𝓡∂ 2) ∞ F] {D D₁ D₂ D₁₂ : SurfaceDiagram B}
    {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {P P' : Set (EuclideanSpace ℝ (Fin 2))} (hd : Disjoint e.source e'.source)
    (h₁ : IsSurgery D D₁ e P) (h₂ : IsSurgery D D₂ e' P') (h₁₂ : IsSurgery D₁ D₁₂ e' P') :
    IsSurgery D₂ D₁₂ e P := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have hq' : q ∉ e'.source := Set.disjoint_left.1 hd hq
    exact ⟨(h₁₂.2 q hq').1.trans (h₁.1 q hq).1, (h₁₂.2 q hq').2.trans (h₁.1 q hq).2⟩
  · by_cases hq' : q ∈ e'.source
    · exact ⟨(h₁₂.1 q hq').1.trans (h₂.1 q hq').1.symm,
        (h₁₂.1 q hq').2.trans (h₂.1 q hq').2.symm⟩
    · exact ⟨((h₁₂.2 q hq').1.trans (h₁.2 q hq).1).trans (h₂.2 q hq').1.symm,
        ((h₁₂.2 q hq').2.trans (h₁.2 q hq).2).trans (h₂.2 q hq').2.symm⟩

/-- A crossing chart of a diagram is still a crossing chart after a surgery in a chart with
disjoint domain. -/
theorem IsCrossingChart.of_isSurgery [IsManifold (𝓡∂ 2) ∞ F] {D D₁ : SurfaceDiagram B} {p : F}
    {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hc : IsCrossingChart D p e')
    (hd : Disjoint e.source e'.source) (hs : IsSurgery D D₁ e P) : IsCrossingChart D₁ p e' where
  isSmoothChart := hc.isSmoothChart
  mem_source := hc.mem_source
  map_eq_zero := hc.map_eq_zero
  closedBall_subset := hc.closedBall_subset
  mem_iff q hq := ((hs.2 q (Set.disjoint_right.1 hd hq)).1).trans (hc.mem_iff q hq)
  mark_eq := ((hs.2 p (Set.disjoint_right.1 hd hc.mem_source)).2).trans hc.mark_eq

/-- Isotopic link diagrams have the same number of crossings. -/
theorem IsotopicB.ncard_crossings [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsotopicB D') :
    D.crossings.ncard = D'.crossings.ncard := by
  obtain ⟨Φ, h1, -, -, him⟩ := h
  have him' : IsImage (timeMap Φ.toHomeomorph h1 1) D D' := him
  rw [him'.crossings_eq, Set.ncard_image_of_injective _ (timeMap Φ.toHomeomorph h1 1).injective]

/-- Smoothing a crossing lowers the number of crossings by one. -/
theorem IsKauffmanTriple.ncard_crossings [IsManifold (𝓡∂ 2) ∞ F] {D DA DB : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) :
    DA.crossings.ncard + 1 = D.crossings.ncard ∧ DB.crossings.ncard + 1 = D.crossings.ncard := by
  obtain ⟨p, e, hc, hA, hB'⟩ := isKauffmanTriple_iff.1 h
  rw [hc.crossings_eq hA, hc.crossings_eq hB']
  have h1 := Set.ncard_sdiff_singleton_add_one hc.mem_crossings D.finite_crossings
  exact ⟨h1, h1⟩

/-- The two smoothings of a Kauffman triple over a diagram isotopic to `D` can be chosen isotopic
to the two smoothings of a given Kauffman triple over `D`. -/
theorem IsKauffmanTriple.exists_of_isotopic [IsManifold (𝓡∂ 2) ∞ F] {D DA DB D' : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) (hD : D.IsotopicB D') :
    ∃ DA' DB' : SurfaceDiagram B, D'.IsKauffmanTriple DA' DB' ∧ DA.IsotopicB DA' ∧
      DB.IsotopicB DB' := by
  obtain ⟨p, e, hc, hA, hB'⟩ := isKauffmanTriple_iff.1 h
  obtain ⟨φ, hφ, him, hiso⟩ := hD.exists_isImage
  obtain ⟨DA', himA⟩ := exists_isImage φ hφ DA
  obtain ⟨DB', himB⟩ := exists_isImage φ hφ DB
  exact ⟨DA', DB', isKauffmanTriple_iff.2
    ⟨φ p, _, hc.image φ him, hA.image φ him himA, hB'.image φ him himB⟩,
    hiso _ _ himA, hiso _ _ himB⟩

section T2

variable [T2Space F]

/-- A link diagram with a crossing has a Kauffman triple over it. -/
theorem exists_isKauffmanTriple [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) (h : D.crossings.Nonempty) :
    ∃ DA DB : SurfaceDiagram B, D.IsKauffmanTriple DA DB := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨e, hc, -⟩ := exists_isCrossingChart D hp Filter.univ_mem
  obtain ⟨DA, hA⟩ := hc.exists_isSurgery isPicture_smoothingA
  obtain ⟨DB, hB'⟩ := hc.exists_isSurgery isPicture_smoothingB
  exact ⟨DA, DB, isKauffmanTriple_iff.2 ⟨p, e, hc, hA, hB'⟩⟩

/-- A connected component of a link diagram that misses the domain of a crossing chart is still a
connected component after a surgery in that chart with a picture. -/
theorem IsSurgery.connectedComponentIn_eq [IsManifold (𝓡∂ 2) ∞ F] {D D₁ : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsSurgery D D₁ e P) (hc : IsCrossingChart D p e) (hP : IsPicture P) {c : F}
    (hcD : c ∈ D.carrier) (hd : Disjoint e.source (connectedComponentIn D.carrier c)) :
    connectedComponentIn D₁.carrier c = connectedComponentIn D.carrier c := by
  have hsub : connectedComponentIn D.carrier c ⊆ D₁.carrier := fun q hq =>
    ((hs.2 q fun hqe => Set.disjoint_left.1 hd hqe hq).1).2 (connectedComponentIn_subset _ _ hq)
  apply Subset.antisymm
  · obtain ⟨W, hWo, hW⟩ := exists_isOpen_connectedComponentIn_eq
      (exists_isCrossingAt_of_local_model D) c
    have hKc : IsCompact (e.symm '' Metric.closedBall 0 2) :=
      (isCompact_closedBall 0 2).image_of_continuousOn
        (e.continuousOn_symm.mono hc.closedBall_subset)
    have hKsub : e.symm '' Metric.closedBall 0 2 ⊆ e.source := by
      rintro _ ⟨y, hy, rfl⟩
      exact e.map_target (hc.closedBall_subset hy)
    refine connectedComponentIn_subset_of_inter_eq
      (isClosed_connectedComponentIn D.isCompact_carrier c) (hWo.sdiff hKc.isClosed) ?_
      (mem_connectedComponentIn hcD)
    ext q
    constructor
    · rintro ⟨hq₁, hqW, hqK⟩
      rw [hW]
      refine ⟨?_, hqW⟩
      by_cases hqe : q ∈ e.source
      · have hqP := (hs.1 q hqe).1.1 hq₁
        have hball : e q ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun hb =>
          hqK ⟨e q, Metric.ball_subset_closedBall hb, e.left_inv hqe⟩
        exact (hc.mem_iff q hqe).2 ((hP.mem_iff_of_notMem_ball _ hball).1 hqP)
      · exact (hs.2 q hqe).1.1 hq₁
    · intro hq
      have hq' := hq
      rw [hW] at hq'
      exact ⟨hsub hq, hq'.2, fun hqK => Set.disjoint_left.1 hd (hKsub hqK) hq⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hcD) hsub

/-- Removing a trivial loop commutes with a surgery in a crossing chart whose domain misses the
loop. -/
theorem IsSurgery.isLoopRemovalOf [IsManifold (𝓡∂ 2) ∞ F]
    {T : Set F → Prop} {D D' D₁ D₁' : SurfaceDiagram B} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsSurgery D D₁ e P) (hc : IsCrossingChart D p e) (hP : IsPicture P)
    (hs' : IsSurgery D' D₁' e P) {c : F} (hcD : c ∈ D.carrier)
    (hd : Disjoint e.source (connectedComponentIn D.carrier c))
    (hCc : T (connectedComponentIn D.carrier c))
    (hCx : Disjoint (connectedComponentIn D.carrier c) D.crossings)
    (hcar : D'.carrier = D.carrier \ connectedComponentIn D.carrier c) (hmark : D'.mark = D.mark) :
    IsLoopRemovalOf T D₁ D₁' := by
  have hcomp := hs.connectedComponentIn_eq hc hP hcD hd
  have hc₁ : c ∈ D₁.carrier :=
    ((hs.2 c fun hce => Set.disjoint_left.1 hd hce (mem_connectedComponentIn hcD)).1).2 hcD
  refine ⟨c, hc₁, ?_, ?_, ?_, ?_⟩
  · rw [hcomp]
    exact hCc
  · rw [hcomp, hc.crossings_eq hs]
    exact hCx.mono_right sdiff_subset
  · rw [hcomp]
    ext q
    by_cases hq : q ∈ e.source
    · have hqC : q ∉ connectedComponentIn D.carrier c := fun h => Set.disjoint_left.1 hd hq h
      rw [(hs'.1 q hq).1, mem_sdiff, (hs.1 q hq).1]
      exact ⟨fun h => ⟨h, hqC⟩, fun h => h.1⟩
    · rw [(hs'.2 q hq).1, hcar, mem_sdiff, mem_sdiff, (hs.2 q hq).1]
  · funext q
    by_cases hq : q ∈ e.source
    · rw [(hs'.1 q hq).2, (hs.1 q hq).2]
    · rw [(hs'.2 q hq).2, (hs.2 q hq).2, hmark]

/-- Two Kauffman triples over one diagram either smooth the same crossing, and then have isotopic
smoothings, or smooth two crossings, and then, up to isotopy, their smoothings have common
smoothings at the other crossing. -/
theorem IsKauffmanTriple.exists_commute [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D DA DB DA' DB' : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) (h' : D.IsKauffmanTriple DA' DB') :
    (DA.IsotopicB DA' ∧ DB.IsotopicB DB') ∨
      ∃ DA₁ DB₁ DA₁' DB₁' DAA DAB DBA DBB : SurfaceDiagram B,
        DA.IsotopicB DA₁ ∧ DB.IsotopicB DB₁ ∧ DA'.IsotopicB DA₁' ∧ DB'.IsotopicB DB₁' ∧
        DA₁.IsKauffmanTriple DAA DAB ∧ DB₁.IsKauffmanTriple DBA DBB ∧
        DA₁'.IsKauffmanTriple DAA DBA ∧ DB₁'.IsKauffmanTriple DAB DBB := by
  obtain ⟨p, e, hc, hA, hBs⟩ := isKauffmanTriple_iff.1 h
  obtain ⟨p', e', hc', hA', hBs'⟩ := isKauffmanTriple_iff.1 h'
  by_cases hpp : p = p'
  · subst hpp
    exact Or.inl ⟨hc.isotopic_of_isSurgery hB hc' isPicture_smoothingA hA hA',
      hc.isotopic_of_isSurgery hB hc' isPicture_smoothingB hBs hBs'⟩
  · right
    obtain ⟨U, U', hU, hU', hpU, hpU', hUU'⟩ := t2_separation hpp
    obtain ⟨e₁, hc₁, he₁⟩ := exists_isCrossingChart D hc.mem_crossings (hU.mem_nhds hpU)
    obtain ⟨e₁', hc₁', he₁'⟩ := exists_isCrossingChart D hc'.mem_crossings (hU'.mem_nhds hpU')
    have hd : Disjoint e₁.source e₁'.source := hUU'.mono he₁ he₁'
    obtain ⟨DA₁, hA₁⟩ := hc₁.exists_isSurgery isPicture_smoothingA
    obtain ⟨DB₁, hB₁⟩ := hc₁.exists_isSurgery isPicture_smoothingB
    obtain ⟨DA₁', hA₁'⟩ := hc₁'.exists_isSurgery isPicture_smoothingA
    obtain ⟨DB₁', hB₁'⟩ := hc₁'.exists_isSurgery isPicture_smoothingB
    have hcA : IsCrossingChart DA₁ p' e₁' := hc₁'.of_isSurgery hd hA₁
    have hcB : IsCrossingChart DB₁ p' e₁' := hc₁'.of_isSurgery hd hB₁
    have hcA' : IsCrossingChart DA₁' p e₁ := hc₁.of_isSurgery hd.symm hA₁'
    have hcB' : IsCrossingChart DB₁' p e₁ := hc₁.of_isSurgery hd.symm hB₁'
    obtain ⟨DAA, hAA⟩ := hcA.exists_isSurgery isPicture_smoothingA
    obtain ⟨DAB, hAB⟩ := hcA.exists_isSurgery isPicture_smoothingB
    obtain ⟨DBA, hBA⟩ := hcB.exists_isSurgery isPicture_smoothingA
    obtain ⟨DBB, hBB⟩ := hcB.exists_isSurgery isPicture_smoothingB
    exact ⟨DA₁, DB₁, DA₁', DB₁', DAA, DAB, DBA, DBB,
      hc.isotopic_of_isSurgery hB hc₁ isPicture_smoothingA hA hA₁,
      hc.isotopic_of_isSurgery hB hc₁ isPicture_smoothingB hBs hB₁,
      hc'.isotopic_of_isSurgery hB hc₁' isPicture_smoothingA hA' hA₁',
      hc'.isotopic_of_isSurgery hB hc₁' isPicture_smoothingB hBs' hB₁',
      isKauffmanTriple_iff.2 ⟨p', e₁', hcA, hAA, hAB⟩,
      isKauffmanTriple_iff.2 ⟨p', e₁', hcB, hBA, hBB⟩,
      isKauffmanTriple_iff.2 ⟨p, e₁, hcA', hA₁.comm hd hA₁' hAA, hB₁.comm hd hA₁' hBA⟩,
      isKauffmanTriple_iff.2 ⟨p, e₁, hcB', hA₁.comm hd hB₁' hAB, hB₁.comm hd hB₁' hBB⟩⟩

/-- A Kauffman triple and the removal of a trivial loop commute up to isotopy: the smoothings of
the diagram, moved by an isotopy, lose the same loop and become the smoothings of the diagram
without the loop. -/
theorem IsKauffmanTriple.exists_of_isLoopRemovalOf [IsManifold (𝓡∂ 2) ∞ F]
    (hB : B ⊆ (𝓡∂ 2).boundary F)
    {T : Set F → Prop} {D DA DB D' : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) (hl : IsLoopRemovalOf T D D') :
    ∃ DA₁ DB₁ DA₁' DB₁' : SurfaceDiagram B, DA.IsotopicB DA₁ ∧ DB.IsotopicB DB₁ ∧
      D'.IsKauffmanTriple DA₁' DB₁' ∧ IsLoopRemovalOf T DA₁ DA₁' ∧ IsLoopRemovalOf T DB₁ DB₁' := by
  obtain ⟨p, e, hc, hA, hBs⟩ := isKauffmanTriple_iff.1 h
  obtain ⟨c, hcD, hCc, hCx, hcar, hmark⟩ := hl
  have hCcl : IsClosed (connectedComponentIn D.carrier c) :=
    isClosed_connectedComponentIn D.isCompact_carrier c
  have hpC : p ∉ connectedComponentIn D.carrier c := fun hp =>
    Set.disjoint_left.1 hCx hp hc.mem_crossings
  obtain ⟨e₁, hc₁, he₁⟩ := exists_isCrossingChart D hc.mem_crossings
    (hCcl.isOpen_compl.mem_nhds hpC)
  have hd : Disjoint e₁.source (connectedComponentIn D.carrier c) :=
    Set.disjoint_left.2 fun q hq hqC => he₁ hq hqC
  obtain ⟨DA₁, hA₁⟩ := hc₁.exists_isSurgery isPicture_smoothingA
  obtain ⟨DB₁, hB₁⟩ := hc₁.exists_isSurgery isPicture_smoothingB
  have hc₁' : IsCrossingChart D' p e₁ :=
    ⟨hc₁.isSmoothChart, hc₁.mem_source, hc₁.map_eq_zero, hc₁.closedBall_subset,
      fun q hq => by
        rw [hcar, mem_sdiff, ← hc₁.mem_iff q hq]
        exact ⟨fun hq' => hq'.1, fun hq' => ⟨hq', fun hqC => he₁ hq hqC⟩⟩,
      by rw [hmark]; exact hc₁.mark_eq⟩
  obtain ⟨DA₁', hA₁'⟩ := hc₁'.exists_isSurgery isPicture_smoothingA
  obtain ⟨DB₁', hB₁'⟩ := hc₁'.exists_isSurgery isPicture_smoothingB
  exact ⟨DA₁, DB₁, DA₁', DB₁', hc.isotopic_of_isSurgery hB hc₁ isPicture_smoothingA hA hA₁,
    hc.isotopic_of_isSurgery hB hc₁ isPicture_smoothingB hBs hB₁,
    isKauffmanTriple_iff.2 ⟨p, e₁, hc₁', hA₁', hB₁'⟩,
    hA₁.isLoopRemovalOf hc₁ isPicture_smoothingA hA₁' hcD hd hCc hCx hcar hmark,
    hB₁.isLoopRemovalOf hc₁ isPicture_smoothingB hB₁' hcD hd hCc hCx hcar hmark⟩

end T2

end SurfaceDiagram

end Skein
