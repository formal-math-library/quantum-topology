/-
The cut cables of a diagram and of its mirror image have the same arcs and dual complexes.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Models.FurtherTheory.CobordismDual.Tangle

/-!
# The cut cable of the mirror image

The cut cable of a coloured link diagram has the arcs of that of the mirror image.  Its complex has
falling differentials with Cooper and Krushkal's projector in the boxes and rising ones with
Rozansky's, the dual of theirs.  The two are linked: the complex with rising differentials is, up to
shifts, the dual of that of the mirror image with falling ones.

## Main definitions

* `FurtherTheory.CutCable.mirrorOrientation`, `FurtherTheory.CutCable.mirrorCut`: the orientation
  and the cut points of a diagram on its mirror image.
* `FurtherTheory.CutCable.holes`: what is put into the holes of a cut cable.

## Main results

* `FurtherTheory.CutCable.cutCable_mirror`: the cut cable of the mirror image has the same arcs.
* `FurtherTheory.CutCable.nonempty_homotopyEquiv_dualComplex_mirror`: the complexes are dual.
-/

namespace FurtherTheory

namespace CutCable

open BarNatan CategoryTheory CobordismDual Opposite Diagram Diagram.PD

variable {R : Type} [CommRing R]

/-- The differential of a complex in two degrees, between any names of them. -/
theorem double_d_rel {V : Type*} [Category V] [Limits.HasZeroMorphisms V] [Limits.HasZeroObject V]
    {X₀ X₁ : V} (f : X₀ ⟶ X₁) {c : ComplexShape ℤ} {i₀ i₁ : ℤ} (h : c.Rel i₀ i₁) (hne : i₀ ≠ i₁)
    {a b : ℤ} (ha : a = i₀) (hb : b = i₁) :
    (HomologicalComplex.double f h).d a b =
      ((HomologicalComplex.double f h).XIsoOfEq ha ≪≫ HomologicalComplex.doubleXIso₀ f h).hom ≫ f ≫
        ((HomologicalComplex.double f h).XIsoOfEq hb ≪≫
          HomologicalComplex.doubleXIso₁ f h hne).inv := by
  subst ha hb
  rw [HomologicalComplex.double_d f h hne]
  simp

/-- The dual of the complex of a crossing with falling differentials is that of the crossing with
the other strand on top, with rising ones, moved down by one in both degrees. -/
theorem nonempty_dualComplex_crossingHole_iso (ov : Bool) {δ δ' : ℤ}
    (hδ : (ComplexShape.down ℤ).Rel 0 δ) (hδ' : (ComplexShape.up ℤ).Rel 0 δ') :
    Nonempty ((dualComplex (crossingHole R hδ (!ov)) :
        CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ) ≅
      shiftedComplex (ShiftedDotted.shiftBy R 4 (-1)) (-1) (Or.inl rfl)
        (crossingHole R hδ' ov)) := by
  obtain rfl : δ = -1 := by simp at hδ; omega
  obtain rfl : δ' = 1 := by simp at hδ'; omega
  let E := Mat_.embedding (ShiftedDotted R 4)
  let Φ := ShiftedDotted.shiftBy R 4 (-1)
  let D := dualMat 4 R
  let f := E.map (bracketSaddle R (!ov))
  let g := E.map (bracketSaddle R ov)
  have := additive_mapMat Φ
  let u₀ := (HomologicalComplex.double f hδ).XIsoOfEq (rfl : (0 : ℤ) = 0) ≪≫
    HomologicalComplex.doubleXIso₀ f hδ
  let u₁ := (HomologicalComplex.double f hδ).XIsoOfEq (rfl : (-1 : ℤ) = -1) ≪≫
      HomologicalComplex.doubleXIso₁ f hδ (by decide)
  let w₀ := (HomologicalComplex.double g hδ').XIsoOfEq (show -1 - -1 = (0 : ℤ) by simp) ≪≫
    HomologicalComplex.doubleXIso₀ g hδ'
  let w₁ := (HomologicalComplex.double g hδ').XIsoOfEq (show 0 - -1 = (1 : ℤ) by simp) ≪≫
    HomologicalComplex.doubleXIso₁ g hδ' zero_ne_one
  refine nonempty_iso_of_isZero (p := -1) (q := 0) (by simp) (fun i h h' => isZero_dualMat
      (HomologicalComplex.isZero_double_X f hδ _ ?_ ?_))
    (fun i h h' => Functor.map_isZero Φ.mapMat_
      (HomologicalComplex.isZero_double_X g hδ' _ ?_ ?_))
    (D.mapIso u₁.symm.op ≪≫
      E.mapIso (eqToIso (dualObj_crossing ov false 1 0 (by simp))) ≪≫ Φ.mapMat_.mapIso w₀.symm)
    (D.mapIso u₀.symm.op ≪≫
      E.mapIso (eqToIso (dualObj_crossing ov true 0 1 (by simp))) ≪≫ Φ.mapMat_.mapIso w₁.symm) ?_
  · exact h'
  · exact h
  · omega
  · omega
  · have h : D.map f.op ≫ E.map (eqToHom (dualObj_crossing ov true 0 1 (by simp))) =
        E.map (eqToHom (dualObj_crossing ov false 1 0 (by simp))) ≫ Φ.mapMat_.map g :=
      (E.map_comp _ _).symm.trans ((congrArg E.map (dualMap_bracketSaddle ov)).trans
        (E.map_comp _ _))
    exact transported_square D Φ.mapMat_ (double_d_rel f hδ (by decide) _ _)
      (double_d_rel g hδ' zero_ne_one _ _)
      (E.mapIso (eqToIso (dualObj_crossing ov false 1 0 (by simp))))
      (E.mapIso (eqToIso (dualObj_crossing ov true 0 1 (by simp)))) h

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- The band of a component with crossings starts at its cut point. -/
theorem cutBand_of_inl {j : Fin k} {q : Quotient P.componentSetoid}
    (hq : e.symm j = Sum.inl q) : ∃ hp : ∀ p : Fin (n j),
      (p : ℕ) < P.strandMult (colourMult e n) (cut.dart q),
      cutBand e n hn cut j =
        some fun p : Fin (n j) => dartEnd (cutDart e n hn (cut.dart q) (p : ℕ) (hp p)) := by
  unfold cutBand
  split
  · next q' hq' =>
    obtain rfl : q = q' := Sum.inl_injective (hq.symm.trans hq')
    have hp : ∀ p : Fin (n j), (p : ℕ) < P.strandMult (colourMult e n) (cut.dart q) := by
      intro p
      have h' : P.componentOf (cut.dart q) = e.symm j := by
        rw [componentOf, cut.mk_dart]
        exact hq.symm
      rw [strandMult, h']
      simp only [colourMult, Equiv.apply_symm_apply]
      exact p.isLt
    exact ⟨hp, rfl⟩
  · next i hi => exact absurd (hq.symm.trans hi) Sum.inl_ne_inr

/-- An orientation of a diagram is one of its mirror image. -/
def mirrorOrientation {D : PD} (o : D.Orientation) : D.mirror.Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- The places where a diagram is cut, on its mirror image. -/
def mirrorCut {P : PD} {o : P.Orientation} (cut : P.CutPoints o) :
    P.mirror.CutPoints (mirrorOrientation o) :=
  ⟨cut.dart, cut.mk_dart, cut.out_dart⟩

/-- The strands of the mirror image run alike. -/
theorem nextInCableAux_mirror (m : P.Component → ℕ) (f : ℕ) : ∀ d : P.Dart,
    P.mirror.nextInCableAux m f d = P.nextInCableAux m f d := by
  induction f with
  | zero => exact fun _ => rfl
  | succ f ih =>
    intro d
    have h := ih (P.opp (P.edge d))
    change (if P.InCable m (P.edge d).1 then P.edge d else
        P.mirror.nextInCableAux m f (P.opp (P.edge d))) =
      if P.InCable m (P.edge d).1 then P.edge d else P.nextInCableAux m f (P.opp (P.edge d))
    rw [h]

/-- The cable of the mirror image has the same arcs. -/
theorem edge_cable_mirror (m : P.Component → ℕ) :
    (P.mirror.cable m).edge = (P.cable m).edge := by
  have h : P.mirror.nextInCable m = P.nextInCable m :=
    funext fun d => nextInCableAux_mirror m _ d
  have h' : ∀ x, P.mirror.cableEdge m x = P.cableEdge m x := by
    intro x
    have h2 : ∀ d p, P.mirror.cableExit m d p = P.cableExit m d p := fun d p => by
      change P.cableEntry m (P.mirror.nextInCable m d) _ = P.cableEntry m (P.nextInCable m d) _
      rw [h]
      rfl
    unfold cableEdge
    rw [h2, h2, h2, h2]
    rfl
  funext d
  change P.mirror.cableArc m d = P.cableArc m d
  unfold cableArc
  change (P.cableLabel m d.1 (P.mirror.cableEdge m (P.cableTriple m d.1, d.2)).1,
    (P.mirror.cableEdge m (P.cableTriple m d.1, d.2)).2) = _
  rw [h']
  rfl

/-- The arcs depend only on the ends that are joined. -/
theorem cutPair_congr {ι κ : Type} [DecidableEq ι] [Fintype κ] {ks : ι → ℕ} {l : ℕ} {n : κ → ℕ}
    {A A' : ArcDiagram ι ks l} {b b' : ∀ j, Option (Fin (n j) → ArcEnd ι ks l)}
    (hA : A'.pair = A.pair) (hb : b' = b) (h : ArcDiagram.IsCut A b) (h' : ArcDiagram.IsCut A' b') :
    ArcDiagram.cutPair h' = ArcDiagram.cutPair h := by
  subst hb
  obtain ⟨p, hp, hp', loops⟩ := A
  obtain ⟨p', hpp, hpp', loops'⟩ := A'
  obtain rfl : p' = p := hA
  rfl

/-- The mirror image is cut at the same places. -/
theorem cutBand_mirror : cutBand (P := P.mirror) e n hn (mirrorCut cut) = cutBand e n hn cut := by
  funext j
  rcases hj : e.symm j with q | i
  · obtain ⟨_, h⟩ := cutBand_of_inl e n hn cut hj
    obtain ⟨_, h'⟩ := cutBand_of_inl (P := P.mirror) e n hn (mirrorCut cut) hj
    rw [h]
    exact h'
  · have key : ∀ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin k) (cut : P.CutPoints o)
        (i : Fin P.loops), e.symm j = (Sum.inr i : Quotient P.componentSetoid ⊕ Fin P.loops) →
          cutBand e n hn cut j = none := by
      intro P o e cut i hi
      unfold cutBand
      split
      · next q hq => exact absurd (hi.symm.trans hq) Sum.inr_ne_inl
      · rfl
    rw [key _ _ _ _ _ hj]
    exact key P.mirror _ e (mirrorCut cut) _ hj

/-- The cut cable of the mirror image has the same arcs. -/
theorem cutCable_mirror :
    FurtherNotions.CutCable.atCutPoints (cutCable (P := P.mirror) e n) hn (mirrorCut cut) =
      cutCable e n hn cut := by
  have hpair : (ArcDiagram.ofPD (P.mirror.cable (colourMult e n))).pair =
      (ArcDiagram.ofPD (P.cable (colourMult e n))).pair := by
    funext x
    rcases x with q | ⟨c, i⟩
    · exact q.elim0
    · exact congrArg (dartEnd (Q := P.cable (colourMult e n)))
        (congrFun (edge_cable_mirror (colourMult e n)) (c, i))
  have h := cutPair_congr hpair (cutBand_mirror e n hn cut)
    (isParallel_cutBand e n hn cut).isCut
    (isParallel_cutBand (P := P.mirror) e n hn (mirrorCut cut)).isCut
  have key : ∀ A B : ArcDiagram (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k)
      (ArcDiagram.cutSizes (fun _ => 4) n) 0, A.pair = B.pair → A.loops = B.loops → A = B := by
    rintro ⟨p, hp, hp', l⟩ ⟨p', hpp, hpp', l'⟩ (rfl : p = p') (rfl : l = l')
    rfl
  exact key _ _ ((FurtherNotions.CutCable.cutCable_pair (P := P.mirror) e n hn (mirrorCut cut)).trans
    (h.trans (FurtherNotions.CutCable.cutCable_pair e n hn cut).symm)) rfl

/-- What is put into the holes of the cut cable, with the strands at a crossing exchanged if `f`
says so. -/
noncomputable def holes (R : Type) [CommRing R] {c : ComplexShape ℤ} (hc : StepsByOne c)
    (f : Bool → Bool) :
    ∀ i : Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k,
      HomologicalComplex (Mat_ (ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) n i))) c
  | Sum.inl x => crossingHole R (rel_next_of_stepsByOne hc 0)
      (f ((P.cable (colourMult e n)).oddOver x))
  | Sum.inr j => categorifiedProjector R hc (n j)

/-- These complexes are bounded above. -/
theorem boundedAbove_holes (R : Type) [CommRing R] {c : ComplexShape ℤ} (hc : StepsByOne c)
    (f : Bool → Bool) : ∀ i, boundedAbove (holes e n R hc f i)
  | Sum.inl _ => boundedAbove_crossingHole R _ _
  | Sum.inr j => boundedAbove_categorifiedProjector R hc (n j)

/-- The complex of an arc diagram depends only on its arcs and on what is put into its holes. -/
theorem aboveComplexOp_congr {c : ComplexShape ℤ} (hc : StepsByOne c)
    (A A' : ArcDiagram (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k)
      (ArcDiagram.cutSizes (fun _ => 4) n) 0) (hAA : A = A') (hA : A.IsDrawable)
    (hA' : A'.IsDrawable)
    (Ω Ω' : ∀ i : Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k,
      HomologicalComplex (Mat_ (ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) n i))) c)
    (hΩ : Ω = Ω') (h : ∀ i, boundedAbove (Ω i)) (h' : ∀ i, boundedAbove (Ω' i)) :
    A.aboveComplexOp hA hc Ω h = A'.aboveComplexOp hA' hc Ω' h' := by
  subst hAA hΩ
  rfl

/-- The complex of a coloured diagram, over its cut cable. -/
theorem colouredComplex_eq {c : ComplexShape ℤ} (hc : StepsByOne c) :
    colouredComplex R e n hn cut hc =
      (cutCable e n hn cut).aboveComplexOp (isDrawable_cutCable e n hn cut) hc
        (holes e n R hc id) (boundedAbove_holes e n R hc id) := by
  refine aboveComplexOp_congr e n hc _ _ rfl _ _ _ (holes e n R hc id) ?_ _ _
  exact funext fun
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

/-- The complex of the mirror image, over the cut cable of the diagram. -/
theorem colouredComplex_mirror {c : ComplexShape ℤ} (hc : StepsByOne c) :
    colouredComplex (P := P.mirror) R e n hn (mirrorCut cut) hc =
      (cutCable e n hn cut).aboveComplexOp (isDrawable_cutCable e n hn cut) hc
        (holes e n R hc not) (boundedAbove_holes e n R hc not) := by
  refine aboveComplexOp_congr e n hc _ _ (cutCable_mirror e n hn cut) _ _ _ (holes e n R hc not)
    ?_ _ _
  exact funext fun
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

/-- How far the dual of a hole of the mirror image is moved. -/
def holeShift (N k : ℕ) : Fin N ⊕ₗ Fin k → ℤ
  | Sum.inl _ => -1
  | Sum.inr _ => 0

/-- All holes together move the dual by one for every crossing. -/
theorem sum_holeShift (N k : ℕ) : ∑ x, holeShift N k x = -N := by
  rw [← (toLex : Fin N ⊕ Fin k ≃ _).sum_comp, Fintype.sum_sum_type]
  change ∑ _i : Fin N, (-1 : ℤ) + ∑ _j : Fin k, (0 : ℤ) = _
  simp

/-- What is put into the holes of the mirror image has as its dual what is put into the holes of the
diagram, moved. -/
theorem nonempty_homotopyEquiv_dualComplex_holes (hd : StepsByOne (ComplexShape.down ℤ))
    (hu : StepsByOne (ComplexShape.up ℤ))
    (x : Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k) :
    Nonempty (HomotopyEquiv
      (dualComplex (holes e n R hd not x) : CochainComplex _ ℤ)
      (shiftedComplex (ShiftedDotted.shiftBy R (ArcDiagram.cutSizes (fun _ => 4) n x)
          (holeShift _ k x)) (holeShift _ k x) hu (holes e n R hu id x))) := by
  rcases x with i | j
  · obtain ⟨f⟩ := nonempty_dualComplex_crossingHole_iso (R := R)
      ((P.cable (colourMult e n)).oddOver i) (rel_next_of_stepsByOne hd 0)
      (rel_next_of_stepsByOne hu 0)
    exact ⟨HomotopyEquiv.ofIso f⟩
  · obtain ⟨f⟩ := nonempty_homotopyEquiv_dualComplex_categorifiedProjector (R := R) hd hu (n j)
    obtain ⟨z⟩ := nonempty_shiftedComplex_zero (n j + n j) hu (categorifiedProjector R hu (n j))
    exact ⟨f.trans (HomotopyEquiv.ofIso z.symm)⟩

/-- **The complex with rising differentials is the dual of that of the mirror image with falling
ones**, which is moved down by the number of crossings of the cable in both degrees. -/
theorem nonempty_homotopyEquiv_dualComplex_mirror (hd : StepsByOne (ComplexShape.down ℤ))
    (hu : StepsByOne (ComplexShape.up ℤ)) :
    Nonempty (HomotopyEquiv
      (dualComplex (colouredComplex (P := P.mirror) R e n hn (mirrorCut cut) hd) :
        CochainComplex _ ℤ)
      (shiftedComplex (ShiftedDotted.shiftBy R 0 (-(P.cable (colourMult e n)).numCrossings))
        (-(P.cable (colourMult e n)).numCrossings) hu (colouredComplex R e n hn cut hu))) := by
  let D := cutCable e n hn cut
  have hD := isDrawable_cutCable e n hn cut
  have hF := ArcDiagram.isSlotAdditive_shiftedDotOp R D hD
  let Ω := holes e n R hu id
  have hΩ : ∀ x, boundedAbove (Ω x) := boundedAbove_holes e n R hu id
  let Ω' := holes e n R hd not
  have hΩ' : ∀ x, boundedAbove (Ω' x) := boundedAbove_holes e n R hd not
  let σ := holeShift (P.cable (colourMult e n)).numCrossings k
  obtain ⟨e₂⟩ := nonempty_dualComplex_aboveComplexOp_iso D hD hd hu Ω' hΩ'
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_boundedAboveOperation
    (fun x => boundedAbove_dualComplex (hΩ' x))
    (fun x => boundedAbove_shiftedComplex (ShiftedDotted.shiftBy R _ (σ x)) (σ x) hu (hΩ x)) hF hu
    (nonempty_homotopyEquiv_dualComplex_holes e n hd hu)
  obtain ⟨e₄⟩ := nonempty_boundedAboveOperation_shift
    (fun x => ShiftedDotted.shiftBy R (ArcDiagram.cutSizes (fun _ => 4) n x) (σ x))
    (ShiftedDotted.shiftBy R 0 (∑ x, σ x)) (D.shiftedDotOpShiftIso hD σ) hF hF hu σ
    Ω hΩ
  have key : ∀ (K : ChainComplex (Mat_ (ShiftedDotted R 0)) ℤ)
      (L : CochainComplex (Mat_ (ShiftedDotted R 0)) ℤ) (N : ℤ),
      K = D.aboveComplexOp hD hd Ω' hΩ' → L = D.aboveComplexOp hD hu Ω hΩ → N = ∑ x, σ x →
        Nonempty (HomotopyEquiv (dualComplex K : CochainComplex _ ℤ)
          (shiftedComplex (ShiftedDotted.shiftBy R 0 N) N hu L)) := by
    rintro _ _ _ rfl rfl rfl
    exact ⟨(HomotopyEquiv.ofIso e₂.symm).trans (e₃.trans (HomotopyEquiv.ofIso e₄))⟩
  exact key _ _ _ (colouredComplex_mirror e n hn cut hd) (colouredComplex_eq e n hn cut hu)
    (sum_holeShift _ k).symm

end CutCable

end FurtherTheory
