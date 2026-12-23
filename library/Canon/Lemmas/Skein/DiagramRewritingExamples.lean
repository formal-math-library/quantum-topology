/-
The pictures of the rewriting rules on diagrams of the half-plane and of the torus.
-/
import Canon.Lemmas.Skein.DiagramClasses
import Canon.Lemmas.Skein.HalfPlaneCylinders
import Canon.Lemmas.Skein.HalfPlaneDiagrams
import Canon.Lemmas.Skein.TorusDiagram

/-!
# Diagrams to which the rewriting rules apply

Each rule of the rewriting relation of stated diagrams is applied over a disc of the surface in
which the diagram is a standard picture.  This file gives a diagram for each picture:

* the standard trivial arc of the half-plane, for the trivial arc rules;
* the exchange arc and the exchange loop of the half-plane, for the exchange of states;
* the round loop of the half-plane, for the trivial loop rule;
* the crossing tangle of the torus and its two smoothings, for the crossing rule.

The exchange loop and the round loop are isotopic diagrams, so they have the same class; the
classes of the arcs are told from the class of the empty diagram and from the class of the
round loop by the states of their ends.

## Main definitions and statements

* `Skein.isDiagramArcUnion_returnTangle`, `Skein.isDiagramExchange_exchangeArc`,
  `Skein.isDiagramLoopUnion_roundLoop`, `Skein.isDiagramCrossing_torus`: the four pictures.
* `Skein.isotopic_exchangeLoopDiagram_roundLoopDiagram`, `Skein.mk_exchangeLoopDiagram`: the
  two loops are isotopic diagrams.
* `Skein.mk_returnDiagram_ne_mk_empty`, `Skein.eq_or_eq_of_mk_returnDiagram_eq`,
  `Skein.mk_exchangeDiagram_ne_mk_roundLoopDiagram`: classes of diagrams that differ.
* `Skein.torusCrossingDiagram`, `Skein.torusASmoothingDiagram`, `Skein.torusBSmoothingDiagram`:
  the crossing tangle of the torus and its two smoothings as diagrams.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- In the half-plane the standard trivial arc with the state `μ` on its higher end and the
state `ν` on its lower end is the empty diagram together with a trivial arc in a half-disc: the
chart is the identity and the heights are not changed. -/
theorem isDiagramArcUnion_returnTangle (μ ν : ℤˣ) :
    StatedTangle.IsDiagramArcUnion halfPlaneOrientation μ ν (emptyHalfPlaneTangle ℤˣ)
      (returnTangle μ ν) := by
  refine ⟨id, id, isOrientedHalfDisc_id, ⟨contDiff_id, fun h => by simp⟩, disjoint_empty _,
    fun p hp => absurd hp (notMem_empty p), ?_, ?_⟩
  · rw [returnTangle_bands, Prod.map_id, image_id]
    exact (empty_union _).symm
  · funext l
    ext p
    rw [mem_returnTangle_ends, Prod.map_id, image_id, image_id]
    simp [addEnds, emptyHalfPlaneTangle]

/-- In the half-plane the exchange arc with the state `μ` on its higher end and the state `ν`
on its lower end, the same arc with the two states exchanged, and the exchange loop differ by
an exchange of states in a half-disc: the chart is the identity and the heights are not
changed. -/
theorem isDiagramExchange_exchangeArc (μ ν : ℤˣ) :
    StatedTangle.IsDiagramExchange halfPlaneOrientation μ ν (exchangeArc μ ν) (exchangeArc ν μ)
      (exchangeLoop ℤˣ) := by
  refine ⟨id, id, isOrientedHalfDisc_id, ⟨contDiff_id, fun h => by simp⟩, ?_, ?_, ?_, rfl, ?_,
    ?_, ?_⟩
  · rw [image_id, Prod.map_id, image_id]
    exact exchangeArc_bands_inter_cylinder μ ν
  · rw [image_id, Prod.map_id, image_id]
    exact exchangeLoop_bands_inter_cylinder
  · rw [image_id]
    exact exchangeArc_bands_diff_cylinder μ ν
  · intro p hp hb
    exact absurd ((Manifold.mem_boundary_euclideanHalfSpace_iff p.1).1 hb)
      (exchangeLoop_fst_ne_zero p hp)
  · funext l
    ext p
    rw [mem_exchangeArc_ends, Prod.map_id, image_id, image_id]
    simp [addEnds, exchangeLoop_ends]
  · funext l
    ext p
    rw [mem_exchangeArc_ends, Prod.map_id, image_id, image_id]
    simp [addEnds, exchangeLoop_ends]

/-- The chart `(u, v) ↦ (exp u, v)` of the half-plane is an orientation-preserving chart. -/
theorem isOrientedDisc_halfPlaneChart :
    IsOrientedDisc halfPlaneOrientation HalfPlaneBand.halfPlaneChart :=
  ⟨HalfPlaneBand.contMDiff_halfPlaneChart, HalfPlaneBand.preserves_halfPlaneChart,
    HalfPlaneBand.injective_halfPlaneChart.injOn⟩

/-- In the half-plane the round loop is the empty diagram together with a trivial loop in a
disc: the chart is `(u, v) ↦ (exp u, v)` and the heights are not changed. -/
theorem isDiagramLoopUnion_roundLoop :
    StatedTangle.IsDiagramLoopUnion halfPlaneOrientation (emptyHalfPlaneTangle ℤˣ)
      (roundLoop ℤˣ) := by
  refine ⟨HalfPlaneBand.halfPlaneChart, id, isOrientedDisc_halfPlaneChart,
    ⟨contDiff_id, fun h => by simp⟩, disjoint_empty _, ?_, rfl⟩
  rw [roundLoop_bands]
  exact (empty_union _).symm

/-- On the torus the crossing tangle and its two smoothings differ by the skein relation in a
disc: the chart is `(x, y) ↦ (exp (2πi x / 8), exp (2πi y / 8))` and the heights are divided by
`8`. -/
theorem isDiagramCrossing_torus :
    StatedTangle.IsDiagramCrossing Surface.torusOrientation
      (RibbonGrid.plus RibbonGrid.isLatticeCover_torusCover RibbonGrid.torusBoundary ℤˣ)
      (RibbonGrid.zero RibbonGrid.isLatticeCover_torusCover RibbonGrid.torusBoundary ℤˣ)
      (RibbonGrid.infty RibbonGrid.isLatticeCover_torusCover RibbonGrid.torusBoundary ℤˣ) := by
  have hf : IsHeightChange fun z : ℝ => z / 8 := by
    refine ⟨by fun_prop, fun h => ?_⟩
    have h1 : HasDerivAt (fun z : ℝ => z / 8) (1 / 8) h := (hasDerivAt_id h).div_const 8
    rw [h1.deriv]
    norm_num
  refine ⟨RibbonGrid.torusDisc, fun z => z / 8,
    ⟨RibbonGrid.contMDiff_torusDisc, RibbonGrid.preserves_torusDisc, ?_⟩, hf,
    RibbonGrid.exists_crossStrip_torusBall ℤˣ, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  all_goals rw [standardDisc_eq]
  · exact RibbonGrid.injOn_torusDisc
  · exact RibbonGrid.plus_torusCover_inter_cylinder ℤˣ
  · exact RibbonGrid.zero_torusCover_inter_cylinder ℤˣ
  · exact RibbonGrid.infty_torusCover_inter_cylinder ℤˣ
  · exact RibbonGrid.plus_diff_zero_torusCover_cylinder ℤˣ
  · exact RibbonGrid.plus_diff_infty_torusCover_cylinder ℤˣ

/-- **The exchange loop and the round loop are isotopic diagrams.** -/
theorem isotopic_exchangeLoopDiagram_roundLoopDiagram :
    PositiveDiagram.Isotopic exchangeLoopDiagram roundLoopDiagram := by
  obtain ⟨c, hsm, hpos, h0, h1⟩ := exists_diagramFamily_exchangeLoop_roundLoop (L := ℤˣ)
  have hbd : ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ bandSystemSet (c u) (fun j : Fin 0 => j.elim0), p.1.1 0 ≠ 0 := by
    intro u hu p hp h
    rw [bandSystemSet_fin_zero_right] at hp
    have hint := HalfPlaneBand.bandSet_subset_interior (hpos u hu).1.1.1 hp
    have hb : p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.2
        ((Manifold.mem_boundary_euclideanHalfSpace_iff p.1).2 h)
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb hint
  let T : ℝ → PositiveDiagram halfPlaneOrientation := fun u =>
    if hu : u ∈ Icc (0 : ℝ) 1 then
      ⟨⟨(bandSystemSet (c u) (fun j : Fin 0 => j.elim0),
          bandEnds (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0)),
        ⟨1, 0, c u, _, _, (hpos u hu).1, rfl, rfl⟩⟩,
        ⟨⟨1, 0, c u, _, _, hpos u hu, rfl⟩,
          isPositivelyOrdered_of_forall_fst_ne_zero (hbd u hu)⟩⟩
    else exchangeLoopDiagram
  have hT : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), (T u).1.1 =
      (bandSystemSet (c u) (fun j : Fin 0 => j.elim0),
        bandEnds (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0)) := by
    intro u hu
    have e : T u = ⟨⟨(bandSystemSet (c u) (fun j : Fin 0 => j.elim0),
          bandEnds (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0)),
        ⟨1, 0, c u, _, _, (hpos u hu).1, rfl, rfl⟩⟩,
        ⟨⟨1, 0, c u, _, _, hpos u hu, rfl⟩,
          isPositivelyOrdered_of_forall_fst_ne_zero (hbd u hu)⟩⟩ := dif_pos hu
    rw [e]
  have hends : ∀ (B : Set (EuclideanHalfSpace 2 × ℝ)) (u : ℝ), bandSet (c u) = B →
      ((bandSystemSet (c u) (fun j : Fin 0 => j.elim0),
        bandEnds (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ))
          (fun j : Fin 0 => (j.elim0 : Bool → ℤˣ))) :
        Set (EuclideanHalfSpace 2 × ℝ) × (ℤˣ → Set (EuclideanHalfSpace 2 × ℝ))) =
      (B, fun _ => ∅) := by
    intro B u hB
    refine Prod.ext ?_ (funext fun l => bandEnds_fin_zero _ _ l)
    rw [← hB]
    exact bandSystemSet_fin_zero_right _ _
  refine ⟨1, 0, c, fun _ j => j.elim0, fun j => j.elim0, T, hsm, fun u hu => ⟨hpos u hu, hT u hu⟩,
    ?_, ?_⟩
  · refine Subtype.ext (Subtype.ext ?_)
    rw [hT 0 (left_mem_Icc.2 zero_le_one), hends _ 0 h0]
    rfl
  · refine Subtype.ext (Subtype.ext ?_)
    rw [hT 1 (right_mem_Icc.2 zero_le_one), hends _ 1 h1]
    rfl

/-- The exchange loop and the round loop have the same class. -/
theorem mk_exchangeLoopDiagram :
    PositiveDiagram.Class.mk exchangeLoopDiagram = PositiveDiagram.Class.mk roundLoopDiagram :=
  Quot.sound isotopic_exchangeLoopDiagram_roundLoopDiagram

/-- The image in the stated skein module of a multiple of the class of the empty diagram of
the half-plane. -/
theorem toSkein_single_empty {R : Type*} [CommRing R] {r : Rˣ} (c : R) :
    PositiveDiagram.toSkein R r (Finsupp.single
        (PositiveDiagram.Class.mk (PositiveDiagram.empty halfPlaneOrientation)) c) =
      c • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) :=
  PositiveDiagram.toSkein_single R r _ c

/-- The standard trivial arc is not in the class of the empty diagram. -/
theorem mk_returnDiagram_ne_mk_empty (μ ν : ℤˣ) :
    PositiveDiagram.Class.mk (returnDiagram μ ν) ≠
      PositiveDiagram.Class.mk (PositiveDiagram.empty halfPlaneOrientation) := by
  intro h
  obtain ⟨p, hp⟩ := (PositiveDiagram.Class.ends_nonempty_iff_of_mk_eq h μ).1
    ((returnDiagram_ends_nonempty_iff μ ν μ).2 (Or.inl rfl))
  exact hp

/-- Two standard trivial arcs of one class have the same states. -/
theorem eq_or_eq_of_mk_returnDiagram_eq {μ ν μ' ν' : ℤˣ}
    (h : PositiveDiagram.Class.mk (returnDiagram μ ν) =
      PositiveDiagram.Class.mk (returnDiagram μ' ν')) (l : ℤˣ) :
    (μ = l ∨ ν = l) ↔ (μ' = l ∨ ν' = l) :=
  (returnDiagram_ends_nonempty_iff μ ν l).symm.trans
    ((PositiveDiagram.Class.ends_nonempty_iff_of_mk_eq h l).trans
      (returnDiagram_ends_nonempty_iff μ' ν' l))

/-- The exchange arc is not in the class of the round loop. -/
theorem mk_exchangeDiagram_ne_mk_roundLoopDiagram (μ ν : ℤˣ) :
    PositiveDiagram.Class.mk (exchangeDiagram μ ν) ≠ PositiveDiagram.Class.mk roundLoopDiagram := by
  intro h
  obtain ⟨p, hp⟩ := (PositiveDiagram.Class.ends_nonempty_iff_of_mk_eq h μ).1
    ((exchangeDiagram_ends_nonempty_iff μ ν μ).2 (Or.inl rfl))
  exact hp

/-- The crossing tangle of the torus as a positively ordered stated diagram. -/
def torusCrossingDiagram : PositiveDiagram Surface.torusOrientation :=
  ⟨RibbonGrid.plus RibbonGrid.isLatticeCover_torusCover RibbonGrid.torusBoundary ℤˣ,
    RibbonGrid.isInDiagramPosition_plus_torusCover ℤˣ, RibbonGrid.isPositivelyOrdered_torus _⟩

/-- The `A`-smoothing of the crossing tangle of the torus as a positively ordered stated
diagram. -/
def torusASmoothingDiagram : PositiveDiagram Surface.torusOrientation :=
  ⟨RibbonGrid.zero RibbonGrid.isLatticeCover_torusCover RibbonGrid.torusBoundary ℤˣ,
    RibbonGrid.isInDiagramPosition_zero_torusCover ℤˣ, RibbonGrid.isPositivelyOrdered_torus _⟩

/-- The `B`-smoothing of the crossing tangle of the torus as a positively ordered stated
diagram. -/
def torusBSmoothingDiagram : PositiveDiagram Surface.torusOrientation :=
  ⟨RibbonGrid.infty RibbonGrid.isLatticeCover_torusCover RibbonGrid.torusBoundary ℤˣ,
    RibbonGrid.isInDiagramPosition_infty_torusCover ℤˣ, RibbonGrid.isPositivelyOrdered_torus _⟩

end Skein
