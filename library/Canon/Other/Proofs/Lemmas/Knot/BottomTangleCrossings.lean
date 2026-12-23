import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BottomTangleColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.EdgeLabellings
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelPieceCrossings
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlicedPlanarity

/-!
# The crossing numbers of bottom tangles with zero linking matrix

On a numbered diagram the signed number of crossings of one component under another is their
linking number, and that of a component with itself its framing number. So all these numbers
vanish for a bottom tangle whose closure has linking matrix zero.

## Main results

* `Canon.SlicedTangle.IsNumberedDiagram.labelCrossings_eq`
* `Canon.BottomTangleDiagram.HasZeroLinkingMatrix.pieceCrossings_eq_zero`
* `Canon.BottomTangleDiagram.hasZeroLinkingMatrix_of_labelCrossings_eq_zero`
-/

noncomputable section

namespace Canon

universe u

namespace SlicedTangle

variable {κ : Type u}

/-- The crossing numbers of labels are sums over the crossings of the drawn diagram. -/
theorem labelCrossings_apply [DecidableEq κ] (d : SlicedTangle κ (NoCoupon κ) [] []) (i j : κ) :
    labelCrossings d.slices (i, j) = ∑ c : Fin d.linkDiagram.numCrossings,
      if d.crossingLabels[c.1]? = some (j, i) then d.linkDiagram.sign c else 0 := by
  classical
  let φ : (κ × κ) × Bool → ℤ := fun z =>
    if z.1 = (j, i) then (if z.2 then 1 else -1) else 0
  have hword : ∀ w : List (Slice κ (NoCoupon κ)), labelCrossings w (i, j) =
      (((w.filterMap Slice.crossingLabels).zip (crossingSigns w)).map φ).sum := by
    intro w
    induction w with
    | nil => simp [crossingSigns]
    | cons x w ih =>
      obtain ⟨l, g, r⟩ := x
      cases g with
      | coupon box => exact nomatch box
      | crossing a b o =>
        rw [labelCrossings_cons, Finsupp.add_apply, ih]
        simp only [Slice.labelCrossing, Slice.crossingLabels, crossingSigns, Slice.crossingSigns,
          List.filterMap_cons, List.flatMap_cons, List.singleton_append, List.zip_cons_cons,
          List.map_cons, List.sum_cons, Finsupp.single_apply, φ, crossingUnit]
        refine congrArg (· + _) (if_congr ?_ rfl rfl)
        cases o <;> simp [Prod.ext_iff, and_comm]
      | cup a | cap a =>
        rw [labelCrossings_cons, Finsupp.add_apply, ih]
        simp [Slice.labelCrossing, crossingSigns, Slice.crossingSigns, List.filterMap_cons,
          Slice.crossingLabels]
  have hsign : List.ofFn d.linkDiagram.isPositive = crossingSigns d.slices := by
    refine (PartialCode.ofFn_sign_addWord d.slices d.isPath (PartialCode.initial [])).trans ?_
    exact List.nil_append _
  rw [hword, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem ?_ fun k h₁ h₂ => ?_)
  · rw [← hsign]
    simp [crossingLabels, ← length_crossingLabels]
  · simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, φ]
    rw [List.getElem?_eq_getElem (by simpa [length_crossingLabels] using h₂)]
    simp only [← hsign, List.getElem_ofFn, crossingLabels, Option.some.injEq]
    rfl

/-- On a numbered diagram the crossing numbers of the labels form the linking matrix. -/
theorem IsNumberedDiagram.labelCrossings_eq {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (h : d.IsNumberedDiagram) (i j : Fin F.numComponents) :
    labelCrossings d.slices (i, j) = F.linkingMatrix j i := by
  classical
  obtain ⟨L, hL, strand, e, hP, hiso, hlab, -⟩ := h
  let V := hP.visits hL
  obtain ⟨j, rfl⟩ := e.surjective j
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [labelCrossings_apply]
  refine Eq.trans ?_ (hiso.linkingMatrix_eq j i).symm
  have hsum : ∀ x y : Fin L.numComponents, (∑ c : Fin d.linkDiagram.numCrossings,
      if d.crossingLabels[c.1]? = some (e x, e y) then d.linkDiagram.sign c else 0) =
      ∑ c, if (V.strand (c, true)).1 = x ∧ (V.strand (c, false)).1 = y then
        d.linkDiagram.sign c else 0 := fun x y => Finset.sum_congr rfl fun c _ =>
    if_congr (by simp [hlab c, V, LinkDiagram.IsProjectionVia.visits]) rfl rfl
  rw [hsum]
  by_cases hji : j = i
  · subst hji
    exact ((dif_pos rfl).trans (V.framingNumber_blackboard j)).symm
  · exact ((dif_neg hji).trans (V.linkingNumber_eq_sum_sign hji)).symm

/-- New labels push the crossing numbers forward. -/
theorem labelCrossings_map_colourStrands {κ' : Type u} (f : κ → κ') :
    ∀ w : List (Slice κ (NoCoupon κ)),
      labelCrossings (w.map (Slice.colourStrands f) : List (Slice κ' (NoCoupon κ'))) =
        (labelCrossings w).mapDomain (Prod.map f f)
  | [] => by simp
  | ⟨l, x, r⟩ :: w => by
    rw [List.map_cons, labelCrossings_cons, labelCrossings_cons, Finsupp.mapDomain_add,
      labelCrossings_map_colourStrands f w]
    refine congrArg (· + _) ?_
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      cases o <;> simp [Slice.labelCrossing, Slice.colourStrands, Generator.colourStrands,
        crossingUnit, crossingIsPositive]
    | cup a | cap a =>
      simp [Slice.labelCrossing, Slice.colourStrands, Generator.colourStrands]

/-- Vertical strands do not change the crossing numbers. -/
theorem labelCrossings_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    labelCrossings (w.map (Slice.whisker · l r)) = labelCrossings w := by
  simp only [labelCrossings, List.map_map]
  rfl

end SlicedTangle

namespace BottomTangleDiagram

open SlicedTangle

variable {κ : Type u}

/-- The arcs without curls have no crossings. -/
theorem labelCrossings_colouredArcs : ∀ {n : ℕ} (c : Fin n → κ),
    labelCrossings (colouredArcs c 0) = 0
  | 0, _ => rfl
  | _ + 1, c => by
    rw [colouredArcs, labelCrossings_append, labelCrossings_whisker]
    refine (congrArg (_ + ·) (labelCrossings_colouredArcs fun i => c i.succ)).trans ?_
    simp [colouredArc, Slice.labelCrossing]

theorem map_fst_pairEnds : ∀ {n : ℕ} (c : Fin n → κ),
    (pairEnds c).map Prod.fst = pairColours c
  | 0, _ => rfl
  | _ + 1, c => by simp [pairEnds, pairColours, map_fst_pairEnds fun i => c i.succ]

variable {n : ℕ} {T : BottomTangleDiagram n}

variable (T) in
/-- A colouring of a bottom tangle by its components labels the pieces injectively, and the
crossing numbers of the labels are those of the pieces. -/
theorem exists_injective_pieceCrossings {v : List (Slice (Fin n) (NoCoupon (Fin n)))}
    (hv : IsPath (pairEnds _root_.id) v [])
    (hrec : v.map (Slice.colourStrands fun _ => ()) = T.diagram.slices) :
    ∃ g : Fin T.diagram.strandTrace.numPieces → Fin n, Function.Injective g ∧
      T.diagram.pieceCrossings.mapDomain (Prod.map g g) = labelCrossings v := by
  have hlen : (bottomEnds n).length = 2 * n := by simp [List.length_flatten, mul_comm]
  let g : Fin (StrandTrace.initial (bottomEnds n)).numPieces → Fin n := fun z =>
    ⟨z.1 / 2, by have : z.1 < 2 * n := hlen ▸ z.isLt; omega⟩
  have htop : List.ofFn (fun j => g ((StrandTrace.initial (bottomEnds n)).top j)) =
      (pairEnds (_root_.id : Fin n → Fin n)).map Prod.fst := by
    rw [map_fst_pairEnds]
    refine List.ext_getElem (by rw [List.length_ofFn, length_pairColours]) fun j hj hj' => ?_
    rw [length_pairColours, hlen] at hj'
    rw [List.getElem_ofFn, getElem_pairColours _ _ _ (by omega)]
    rfl
  obtain ⟨g', hbot, hM⟩ := exists_mapDomain_wordCrossings T.diagram.isPath
    (StrandTrace.initial (bottomEnds n)) g hv hrec htop
  have hinv : Function.LeftInverse g' fun i : Fin n =>
      T.diagram.strandTrace.bottom ⟨2 * i.1 + 1, by rw [hlen]; omega⟩ := fun i =>
    (hbot _).trans (Fin.ext (by simp [g, StrandTrace.initial, StrandTrace.bottom]; omega))
  exact ⟨g', (hinv.rightInverse_of_surjective T.bijective_component.2).injective,
    (hM 0).trans (by simp)⟩

/-- For zero linking matrix the signed number of crossings of each component under each component,
itself included, is zero. -/
theorem HasZeroLinkingMatrix.pieceCrossings_eq_zero (hT : T.HasZeroLinkingMatrix) :
    T.diagram.pieceCrossings = 0 := by
  obtain ⟨L₀, h₀, hrep⟩ := hT
  obtain ⟨v, hv, hrec, hlab⟩ := T.exists_componentColouring
  obtain ⟨r, hF⟩ := SlicedTangle.exists_representsFramed_reverseComponents hrep
  let d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] :=
    ⟨_, (isPath_colouredArcs _root_.id (0 : Fin n → ℤ)).append hv⟩
  have hd : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      T.framedClosure 0 := by
    refine SlicedTangle.ext ?_
    show (colouredArcs _root_.id 0 ++ v).map _ = _
    rw [List.map_append, colourStrands_colouredArcs, hrec]
    exact congrArg (· ++ _) (colouredArcs_unit 0)
  rw [← hd] at hF
  obtain ⟨σ, hσ⟩ := (hlab 0 d.isPath).exists_isNumberedDiagram
    (hF.of_isIso (linkDiagram_colourStrands_isIso _ d).symm)
  -- the crossing numbers of the components
  have hzero : labelCrossings v = 0 := by
    refine Finsupp.mapDomain_injective (σ.injective.prodMap σ.injective) ?_
    rw [Finsupp.mapDomain_zero, ← zero_add (labelCrossings v),
      ← labelCrossings_colouredArcs (_root_.id : Fin n → Fin n), ← labelCrossings_append,
      ← labelCrossings_map_colourStrands]
    ext ⟨i, j⟩
    refine (hσ.labelCrossings_eq i j).trans ?_
    refine (L₀.linkingMatrix_reverseComponents r j i).trans ?_
    exact (congrArg _ (congrFun₂ h₀ j i)).trans (mul_zero _)
  obtain ⟨g, hg, hM⟩ := T.exists_injective_pieceCrossings hv hrec
  refine Finsupp.mapDomain_injective (hg.prodMap hg) ?_
  rw [hM, hzero, Finsupp.mapDomain_zero]

/-- Conversely, a bottom tangle whose components can be coloured with all crossing numbers of the
colours zero has zero linking matrix. -/
theorem hasZeroLinkingMatrix_of_labelCrossings_eq_zero
    {v : List (Slice (Fin n) (NoCoupon (Fin n)))} (hv : IsPath (pairEnds _root_.id) v [])
    (hrec : v.map (Slice.colourStrands fun _ => ()) = T.diagram.slices)
    (h : labelCrossings v = 0) : T.HasZeroLinkingMatrix := by
  obtain ⟨g, hg, hM⟩ := T.exists_injective_pieceCrossings hv hrec
  obtain ⟨w, hw, hwrec, hlab⟩ := T.exists_componentColouring
  obtain ⟨g', -, hM'⟩ := T.exists_injective_pieceCrossings hw hwrec
  have hzero : labelCrossings w = 0 := by
    rw [← hM', show T.diagram.pieceCrossings = 0 from
      Finsupp.mapDomain_injective (hg.prodMap hg) (by rw [hM, h, Finsupp.mapDomain_zero]),
      Finsupp.mapDomain_zero]
  obtain ⟨L, M, -, hL⟩ := LinkDiagram.IsPlanar.exists_represents
    (SlicedTangle.isPlanar_linkDiagram (T.framedClosure 0))
  let F : SpatialFramedLink := M.blackboard hL.1.immersed
  have hF : (T.framedClosure 0).linkDiagram.RepresentsFramed F :=
    ⟨M, hL, SpatialFramedLink.isIsotopic_refl _⟩
  refine ⟨F, ?_, .of_linkDiagram hF (UnorientedDiagram.isIso_refl _)⟩
  let d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] :=
    ⟨_, (isPath_colouredArcs _root_.id (0 : Fin n → ℤ)).append hw⟩
  have hd : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      T.framedClosure 0 := by
    refine SlicedTangle.ext ?_
    show (colouredArcs _root_.id 0 ++ w).map _ = _
    rw [List.map_append, colourStrands_colouredArcs, hwrec]
    exact congrArg (· ++ _) (colouredArcs_unit 0)
  rw [← hd] at hF
  obtain ⟨σ, hσ⟩ := (hlab 0 d.isPath).exists_isNumberedDiagram
    (hF.of_isIso (linkDiagram_colourStrands_isIso _ d).symm)
  ext i j
  refine (hσ.labelCrossings_eq j i).symm.trans ?_
  show labelCrossings ((colouredArcs _root_.id (0 : Fin n → ℤ) ++ w).map
    (Slice.colourStrands σ)) (j, i) = 0
  rw [labelCrossings_map_colourStrands, labelCrossings_append, labelCrossings_colouredArcs, hzero]
  simp


end BottomTangleDiagram

end Canon
