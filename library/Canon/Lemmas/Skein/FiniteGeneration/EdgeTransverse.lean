/-
Transversality of the shadows of the cores of a link of a thickened surface to the edges of a cut
system of the surface.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutGood
import Canon.Lemmas.Skein.FiniteGeneration.Transverse

/-!
# Transversality to the edges of a cut system of a surface

Let `F` be an oriented surface.  The edges of a cut system of `F` are given by plane charts
`ε : ℝ × ℝ → F` (`Skein.IsPlaneChart`): an edge is the image `ε '' (D ×ˢ {0})` of a part `D` of
the axis, closed in the interior of `F`.  This file moves the cores of a framed link of the
thickened surface `F × ℝ`, without changing the span of the classes of the framed links with
these cores, until their shadows are regular, cross the edges transversally, avoid finitely many
given points, and have no crossing on an edge: until the core system is in general position with
respect to the cut system (`Skein.CutSystem.IsGood`).

A plane chart gives a fibre chart of the thickened surface
(`Skein.IsPlaneChart.exists_isFibreChart`); the statements are then those for fibre charts
(`Skein.Fibred.exists_isCoreSystem_isTransverseAt`), applied to the part of the edges in a
compact neighbourhood of the shadows.

## Main results

* `Skein.Fibred.finite_setOf_fst_mem_edge`: a core system whose shadows cross an edge
  transversally has finitely many points over the edge.
* `Skein.Fibred.exists_isCoreSystem_deriv_planeCoord_ne_zero`: transversality to the edges of
  finitely many plane charts.
* `Skein.CutSystem.exists_isGood`: every core system can be replaced, without changing the span
  of the classes of its framed links, by a core system in general position with respect to a
  cut system.
* `Skein.CutSystem.IsGood.finite_hits`: a core system in general position has finitely many
  points over the edges.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The end points of the edges of a piece of a cut system are finitely many. -/
theorem CutPiece.finite_setOf_edgeEnds (P : CutPiece I F) :
    {z | ∃ a, ∃ x ∈ edgeEnds (P.ray a), P.edge a (x, 0) = z}.Finite := by
  have hfin : ∀ r : Bool, (edgeEnds r).Finite := by
    rintro (_ | _)
    · rw [edgeEnds_false]
      exact (finite_singleton _).insert _
    · rw [edgeEnds_true]
      exact finite_singleton _
  have h : (⋃ a, (fun x => P.edge a (x, 0)) '' edgeEnds (P.ray a)).Finite :=
    finite_iUnion fun a => (hfin _).image _
  refine h.subset ?_
  rintro z ⟨a, x, hx, rfl⟩
  exact mem_iUnion.2 ⟨a, x, hx, rfl⟩

namespace Fibred

/-! ### The shadows of a core system of the thickened surface -/

section Shadows

variable {n : ℕ} {c : Fin n → ℝ → F × ℝ}

/-- The shadows of a core system of the thickened surface form a compact set. -/
theorem IsCoreSystem.isCompact_iUnion_range_fst (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c) :
    IsCompact (⋃ i, range fun s => (c i s).1) := by
  have h : ∀ i, (range fun s => (c i s).1) = (fun s => (c i s).1) '' Icc (0 : ℝ) 1 := by
    intro i
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨s, rfl⟩
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have h := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at h
    show (c i (Int.fract s)).1 = (c i s).1
    rw [h]
  rw [iUnion_congr h]
  exact isCompact_iUnion fun i =>
    isCompact_Icc.image (continuous_fst.comp (hc.1 i).continuous)

/-- The shadows of a core system of the thickened surface consist of interior points of the
surface. -/
theorem IsCoreSystem.iUnion_range_fst_subset_interior (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c) :
    (⋃ i, range fun s => (c i s).1) ⊆ I.interior F := by
  intro y hy
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
  have h : c i s ∈ (I.prod 𝓘(ℝ, ℝ)).interior (F × ℝ) := hc.2.2.2.2 i s
  rw [ModelWithCorners.interior_prod] at h
  exact h.1

end Shadows

/-! ### An edge in a compact part of the interior -/

section Edge

variable {ε : ℝ × ℝ → F} {D : Set ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {L : Set F}

/-- The part of an edge in a compact set of interior points is carried to a compact set by a
chart of the surface defined on the image of the plane chart around the edge, if the edge is
closed in the interior of the surface. -/
theorem isCompact_image_inter_edge
    (hD : closure (ε '' (D ×ˢ {0})) ⊆ ε '' (D ×ˢ {0}) ∪ I.boundary F)
    (hsrc : e.source = range ε) (hL : IsCompact L) (hLint : L ⊆ I.interior F) :
    IsCompact (e '' (L ∩ ε '' (D ×ˢ {0}))) := by
  have h1 : L ∩ ε '' (D ×ˢ {0}) = L ∩ closure (ε '' (D ×ˢ {0})) := by
    refine Subset.antisymm (inter_subset_inter_right _ subset_closure) ?_
    rintro y ⟨hyL, hy⟩
    rcases hD hy with h | h
    · exact ⟨hyL, h⟩
    · exact absurd h (disjoint_left.1 I.disjoint_interior_boundary (hLint hyL))
  have h2 : IsCompact (L ∩ ε '' (D ×ˢ {0})) := by
    rw [h1]
    exact hL.inter_right isClosed_closure
  refine h2.image_of_continuousOn (e.continuousOn.mono ?_)
  rw [hsrc]
  exact inter_subset_right.trans (image_subset_range _ _)

/-- A point of an edge in the set `L` lies in the domain of a chart of the surface defined on
the image of the plane chart around the edge, and if the second coordinate of the chart is that
of the plane chart, the chart sends it to the axis. -/
theorem mem_image_inter_edge (hε : IsPlaneChart I ε) (hsrc : e.source = range ε)
    (he : ∀ x, e x 1 = (planeCoord ε x).2) {y : F} (hyL : y ∈ L) (hy : y ∈ ε '' (D ×ˢ {0})) :
    y ∈ e.source ∧ e y ∈ e '' (L ∩ ε '' (D ×ˢ {0})) ∧ e y 1 = 0 := by
  refine ⟨?_, ⟨y, ⟨hyL, hy⟩, rfl⟩, ?_⟩
  · rw [hsrc]
    exact image_subset_range _ _ hy
  · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hy
    rw [mem_singleton_iff] at ht
    rw [he, hε.planeCoord_apply, ht]

end Edge

variable [IsManifold I ∞ F] [FiniteDimensional ℝ E]

/-! ### Finitely many points over an edge -/

/-- **A transverse core system has finitely many points over an edge.**  If the shadows of a
core system of the thickened surface cross the edge `ε '' (D ×ˢ {0})` of a plane chart `ε`
transversally, the edge being closed in the interior of the surface, only finitely many points
of the cores lie over the edge. -/
theorem finite_setOf_fst_mem_edge [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) {ε : ℝ × ℝ → F} (hε : IsPlaneChart I ε) {D : Set ℝ}
    (hD : closure (ε '' (D ×ˢ {0})) ⊆ ε '' (D ×ˢ {0}) ∪ I.boundary F) {n : ℕ}
    {c : Fin n → ℝ → F × ℝ} (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c)
    (htr : ∀ i s, (c i s).1 ∈ ε '' (D ×ˢ {0}) →
      deriv (fun t => (planeCoord ε (c i t).1).2) s ≠ 0) :
    {x | (∃ i s, c i s = x) ∧ x.1 ∈ ε '' (D ×ˢ {0})}.Finite := by
  have hp := isFibred_fst hE o
  obtain ⟨e, ψ, hfib, hsrc, -, he, -⟩ := hε.exists_isFibreChart hE o
  have hmem : ∀ i s, (c i s).1 ∈ ⋃ i, range fun s => (c i s).1 := fun i s =>
    mem_iUnion.2 ⟨i, s, rfl⟩
  have hZ := isCompact_image_inter_edge (e := e) hD hsrc hc.isCompact_iUnion_range_fst
    hc.iUnion_range_fst_subset_interior
  have hfun : ∀ i, (fun t => e (c i t).1 1) = fun t => (planeCoord ε (c i t).1).2 := fun i =>
    funext fun t => he _
  have htr' : IsTransverseAt Prod.fst e
      (e '' ((⋃ i, range fun s => (c i s).1) ∩ ε '' (D ×ˢ {0}))) c := by
    intro i s hs hZmem _
    obtain ⟨y, ⟨-, hy⟩, hye⟩ := hZmem
    have hys : y ∈ e.source := by
      rw [hsrc]
      exact image_subset_range _ _ hy
    have hyeq : y = (c i s).1 := e.injOn hys hs hye
    show deriv (fun t => e (c i t).1 1) s ≠ 0
    rw [hfun i]
    exact htr i s (hyeq ▸ hy)
  refine (hfib.finite_setOf_proj_mem_of_isTransverseAt hp hc hZ htr').subset ?_
  rintro x ⟨⟨i, s, rfl⟩, hx⟩
  obtain ⟨h1, h2, h3⟩ := mem_image_inter_edge hε hsrc he (hmem i s) hx
  exact ⟨⟨i, s, rfl⟩, e (c i s).1, ⟨h2, h3⟩, e.left_inv h1⟩

/-! ### Transversality to the edges -/

/-- **Transversality to the edges of plane charts.**  Let `F` be an oriented surface, let `ε a`
be finitely many plane charts of `F` with edges `ε a '' (D a ×ˢ {0})` which are closed in the
interior of `F`, and let `V` be a finite set of points of `F`.  Every core system of the
thickened surface `F × ℝ` whose shadows lie in an open set `W` can be replaced, without changing
the span of the classes of the framed links with these cores, by a core system whose shadows are
regular, cross every edge transversally, avoid the points of `V`, have no crossing on an edge,
and still lie in `W`. -/
theorem exists_isCoreSystem_deriv_planeCoord_ne_zero [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {κ : Type*} [Finite κ]
    {ε : κ → ℝ × ℝ → F} (hε : ∀ a, IsPlaneChart I (ε a)) {D : κ → Set ℝ}
    (hD : ∀ a, closure (ε a '' (D a ×ˢ {0})) ⊆ ε a '' (D a ×ˢ {0}) ∪ I.boundary F)
    {V : Set F} (hV : V.Finite) {W : Set F} (hW : IsOpen W) {n : ℕ} {c : Fin n → ℝ → F × ℝ}
    (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c) (hcW : ∀ i s, (c i s).1 ∈ W) :
    ∃ c' : Fin n → ℝ → F × ℝ, IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c' ∧
      coreSpan (thickenedOrientation o) R A c' = coreSpan (thickenedOrientation o) R A c ∧
      IsRegularOver (thickenedOrientation o) Prod.fst c' univ ∧
      (∀ a i s, (c' i s).1 ∈ ε a '' (D a ×ˢ {0}) →
        deriv (fun t => (planeCoord (ε a) (c' i t).1).2) s ≠ 0) ∧
      (∀ i s, (c' i s).1 ∉ V) ∧
      (∀ a, Disjoint (crossingSet Prod.fst c') (ε a '' (D a ×ˢ {0}))) ∧
      ∀ i s, (c' i s).1 ∈ W := by
  classical
  have hp := isFibred_fst hE o
  -- a compact neighbourhood of the shadows in the interior of the surface
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace H F
  obtain ⟨L, hL, hSL, hLint⟩ := exists_compact_between hc.isCompact_iUnion_range_fst
    (I.isOpen_interior (n := ∞) (by simp)) hc.iUnion_range_fst_subset_interior
  -- the fibre charts of the edges
  choose e ψ hfib hsrc _ he _ using fun a => (hε a).exists_isFibreChart hE o
  -- fibre charts around the interior points of `V`
  set V' : Set F := {v | v ∈ V ∧ I.IsInteriorPoint v} with hV'
  have : Finite ↥V' := (hV.subset fun v hv => hv.1).to_subtype
  have hV'int : ∀ v : ↥V', (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint ((v : F), (0 : ℝ)) := by
    intro v
    have h : ((v : F), (0 : ℝ)) ∈ (I.interior F) ×ˢ (𝓘(ℝ, ℝ).interior ℝ) :=
      ⟨v.2.2, BoundarylessManifold.isInteriorPoint⟩
    rw [← ModelWithCorners.interior_prod] at h
    exact h
  choose e' ψ' hfib' hsrc' using fun v : ↥V' => hp _ (hV'int v)
  -- the statement for fibre charts
  obtain ⟨c', hc', hspan, hreg, htr, hav, hcr, hc'W⟩ :=
    exists_isCoreSystem_isTransverseAt hp R A hc (κ := κ ⊕ ↥V') (e := Sum.elim e e')
      (ψ := Sum.elim ψ ψ')
      (Z := Sum.elim (fun a => e a '' (L ∩ ε a '' (D a ×ˢ {0}))) fun _ => ∅)
      (P := Sum.elim (fun _ => ∅) fun v => {e' v v})
      (by
        rintro (a | v)
        · exact hfib a
        · exact hfib' v)
      (by
        rintro (a | v)
        · exact isCompact_image_inter_edge (hD a) (hsrc a) hL hLint
        · exact isCompact_empty)
      (by
        rintro (a | v)
        · exact finite_empty
        · exact finite_singleton _)
      (isOpen_interior.inter hW) fun i s => ⟨hSL (mem_iUnion.2 ⟨i, s, rfl⟩), hcW i s⟩
  have hc'L : ∀ i s, (c' i s).1 ∈ L := fun i s => interior_subset (hc'W i s).1
  refine ⟨c', hc', hspan, hreg, fun a i s hmem => ?_, fun i s hv => ?_, fun a => ?_,
    fun i s => (hc'W i s).2⟩
  · -- transversality, read in the plane chart
    obtain ⟨h1, h2, h3⟩ := mem_image_inter_edge (hε a) (hsrc a) (he a) (hc'L i s) hmem
    have h4 := htr (Sum.inl a) i s h1 h2 h3
    have hfun : (fun t => (planeCoord (ε a) (c' i t).1).2) = fun t => e a (c' i t).1 1 :=
      funext fun t => (he a _).symm
    rw [hfun]
    exact h4
  · -- the points of `V`
    have hint : I.IsInteriorPoint (c' i s).1 :=
      hc'.iUnion_range_fst_subset_interior (mem_iUnion.2 ⟨i, s, rfl⟩)
    exact hav (Sum.inr ⟨(c' i s).1, hv, hint⟩) i s (hsrc' _) rfl
  · -- no crossing on an edge
    refine disjoint_left.2 fun y hy hmem => ?_
    have hyL : y ∈ L := by
      obtain ⟨i, j, s, s', h1, -, -⟩ := hy
      rw [← h1]
      exact hc'L i s
    obtain ⟨h1, h2, h3⟩ := mem_image_inter_edge (hε a) (hsrc a) (he a) hyL hmem
    exact hcr (Sum.inl a) y hy h1 h2 h3

end Fibred

/-! ### General position with respect to a cut system -/

namespace CutSystem

open Skein.Fibred

variable [IsManifold I ∞ F] [FiniteDimensional ℝ E] [T2Space F]

/-- **General position with respect to a cut system.**  Every core system of the thickened
surface `F × ℝ` can be replaced, without changing the span of the classes of the framed links
with these cores, by a core system in general position with respect to a cut system of the
oriented surface `F`. -/
theorem exists_isGood (cs : CutSystem I F) (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {c : Fin n → ℝ → F × ℝ} (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c) :
    ∃ c' : Fin n → ℝ → F × ℝ, cs.IsGood o c' ∧
      coreSpan (thickenedOrientation o) R A c' = coreSpan (thickenedOrientation o) R A c := by
  obtain ⟨c', hc', hspan, hreg, htr, hav, hcr, -⟩ :=
    exists_isCoreSystem_deriv_planeCoord_ne_zero hE o R A cs.isPlaneChart_edge
      cs.closure_edgeSet_subset cs.finite_setOf_edgeEnds isOpen_univ hc fun _ _ => mem_univ _
  exact ⟨c', ⟨hc', hreg, htr, fun a x hx i s hz => hav i s ⟨a, x, hx, hz.symm⟩,
    disjoint_iUnion_right.2 hcr⟩, hspan⟩

/-- **A core system in general position has finitely many points over the edges** of the cut
system. -/
theorem IsGood.finite_hits {cs : CutSystem I F} (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I F} {n : ℕ} {c : Fin n → ℝ → F × ℝ} (h : cs.IsGood o c) :
    (cs.hits c).Finite := by
  have hfin : (⋃ a, {x | (∃ i s, c i s = x) ∧ x.1 ∈ cs.edgeSet a}).Finite :=
    finite_iUnion fun a => finite_setOf_fst_mem_edge hE o (cs.isPlaneChart_edge a)
      (cs.closure_edgeSet_subset a) h.isCoreSystem (h.deriv_ne_zero a)
  refine hfin.subset ?_
  rintro x ⟨hx, hg⟩
  obtain ⟨a, ha⟩ := cs.mem_graph_iff.1 hg
  exact mem_iUnion.2 ⟨a, hx, ha⟩

end CutSystem

end Skein
