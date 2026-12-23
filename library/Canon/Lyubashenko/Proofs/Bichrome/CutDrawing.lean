import Canon.Bridge.Proofs.CGP.Exists.GraphLift
import Canon.Bridge.Proofs.CGP.Exists.Value
import Canon.Bridge.Proofs.CGP.Graph.Recolour
import Canon.Lyubashenko.Proofs.Bichrome.CutArcs
import Canon.Lyubashenko.Proofs.Bichrome.LoopDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.IsotopyColours
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedDrawing

/-!
# One cut for all colours of the link

A closed diagram with marked annuli is drawn with a colour of its own at each annulus.  The word
of the drawing is cut at a colour of the rest, with the minima of the annuli at the bottom.  Filling
in the colours of the annuli gives, for all of them at once, expressions that present the
recoloured diagrams.

## Main definitions

* `Lyubashenko.Bichrome.UncutColour`: coupons that meet no marked colour.
* `Lyubashenko.Bichrome.fillWith`, `Lyubashenko.Bichrome.fillWord`: a word with the marked colours
  filled in.

## Main results

* `Lyubashenko.Bichrome.isPresentedBy_of_isDrawing`: the presentations of a drawn diagram.
* `Lyubashenko.Bichrome.exists_uncutWord`: one word gives the cuts for all colours of the annuli.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

open Canon Canon.SlicedTangle
open RibbonDiagramB.OtherBridge (BracketedColour bracketBox bracketWord forgetWord rowsExpression
  rowsReading slices_forget_bracketWord rowsValue_rowsExpression isomorphic_of_rowsValue_eq)

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- The colours with one new colour for each of `n` annuli, read with the unit there. -/
abbrev baseOf (C : Type u) [Category.{v} C] [MonoidalCategory C] (n : ℕ) : C ⊕ Fin n → C :=
  Sum.elim _root_.id fun _ => 𝟙_ C

/-- A colour of a coupon none of whose ends has one of the new colours. -/
def UncutColour (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (n : ℕ)
    (s t : List (TangleEnd (C ⊕ Fin n))) : Type v :=
  {_f : CouponColour C (s.map (Prod.map (baseOf C n) _root_.id))
      (t.map (Prod.map (baseOf C n) _root_.id)) // ∀ a ∈ s ++ t, a.1.isLeft = true}

omit [RightRigidCategory C] in
theorem map_fill_eq (X : Fin n → C) {s : List (TangleEnd (C ⊕ Fin n))}
    (hs : ∀ a ∈ s, a.1.isLeft = true) :
    s.map (Prod.map (Sum.elim _root_.id X) _root_.id) =
      s.map (Prod.map (baseOf C n) _root_.id) := by
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨x | i, o⟩ := a
  · rfl
  · simpa using hs _ ha

/-- A coupon with the new colours filled in by `X`. -/
def fillCoupon (X : Fin n → C) {s t : List (TangleEnd (C ⊕ Fin n))} (f : UncutColour C n s t) :
    CouponColour C (s.map (Prod.map (Sum.elim _root_.id X) _root_.id))
      (t.map (Prod.map (Sum.elim _root_.id X) _root_.id)) :=
  eqToHom (congrArg (endsObject _root_.id)
      (map_fill_eq X fun a ha => f.2 a (List.mem_append_left _ ha))) ≫
    (f.1 : endsObject _root_.id (s.map (Prod.map (baseOf C n) _root_.id)) ⟶
      endsObject _root_.id (t.map (Prod.map (baseOf C n) _root_.id))) ≫
    eqToHom (congrArg (endsObject _root_.id)
      (map_fill_eq X fun a ha => f.2 a (List.mem_append_right _ ha)).symm)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem map_map_inl {σ : C ⊕ Fin n → C} (h : ∀ x : C, σ (.inl x) = x) (s : List (TangleEnd C)) :
    (s.map (Prod.map Sum.inl _root_.id)).map (Prod.map σ _root_.id) = s := by
  rw [List.map_map]
  refine (List.map_congr_left fun a _ => ?_).trans (List.map_id' s)
  exact Prod.ext (h a.1) rfl

/-- A label as one with the new colours. -/
def liftLabel (n : ℕ) (a : CouponLabel C (CouponColour C)) :
    CouponLabel (C ⊕ Fin n) (UncutColour C n) :=
  CouponLabel.mk (a.bottom.map (Prod.map Sum.inl _root_.id))
    (a.top.map (Prod.map Sum.inl _root_.id))
    ⟨eqToHom (congrArg (endsObject _root_.id) (map_map_inl (fun _ => rfl) _)) ≫ a.box ≫
      eqToHom (congrArg (endsObject _root_.id) (map_map_inl (fun _ => rfl) _).symm),
      fun e he => by
        rcases List.mem_append.1 he with he | he <;>
          obtain ⟨e, -, rfl⟩ := List.mem_map.1 he <;> rfl⟩

theorem mapColours_liftLabel (X : Fin n → C) (a : CouponLabel C (CouponColour C)) :
    (liftLabel n a).mapColours (Sum.elim _root_.id X) (fillCoupon X) = a := by
  obtain ⟨s, t, f⟩ := a
  have key : ∀ (s' t' : List (TangleEnd C)) (hs : s' = s) (ht : t' = t)
      (f' : CouponColour C s' t'),
      f' = eqToHom (congrArg (endsObject _root_.id) hs) ≫ f ≫
          eqToHom (congrArg (endsObject _root_.id) ht.symm) →
        Canon.CouponLabel.mk (Coupon := CouponColour C) s' t' f' = ⟨s, t, f⟩ := by
    rintro _ _ rfl rfl _ rfl
    simp
  refine key _ _ (map_map_inl (fun _ => rfl) s) (map_map_inl (fun _ => rfl) t) _ ?_
  simp [liftLabel, fillCoupon, CouponLabel.box]
  erw [eqToHom_trans_assoc, eqToHom_trans]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem map_redPairs {κ κ' : Type*} (f : κ → κ') : ∀ cs : List κ,
    (redPairs cs).map (Prod.map f _root_.id) = redPairs (cs.map f)
  | [] => rfl
  | c :: cs => by simp [redPairs, map_redPairs f cs]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Minima with new colours are minima. -/
theorem map_pairCups {κ κ' : Type*} {K : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {K' : List (TangleEnd κ') → List (TangleEnd κ') → Type*} (f : κ → κ')
    (g : ∀ {s t : List (TangleEnd κ)}, K s t →
      K' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))) :
    ∀ (cs : List κ) (s : List (TangleEnd κ)),
      (pairCups (Coupon := K) cs s).map (Slice.mapColours f g) =
        pairCups (cs.map f) (s.map (Prod.map f _root_.id))
  | [], s => rfl
  | c :: cs, s => by
    simp [pairCups, map_pairCups f g cs s, Slice.mapColours, Generator.mapColours, map_redPairs]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- New colours of a closed up word. -/
theorem map_slices_closeUp {κ κ' : Type*} {K : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {K' : List (TangleEnd κ') → List (TangleEnd κ') → Type*} (f : κ → κ')
    (g : ∀ {s t : List (TangleEnd κ)}, K s t →
      K' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)))
    {c : κ} (T : SlicedTangle κ K [(c, true)] [(c, true)]) :
    T.closeUp.slices.map (Slice.mapColours f g) =
      [⟨[], .cup (f c, true), []⟩] ++
        ((T.slices.map (Slice.mapColours f g)).map
          (Slice.whisker · [] [TangleEnd.flip (f c, true)])) ++
        [⟨[], .cap (f c, true), []⟩] := by
  simp only [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
    List.map_append, map_mapColours_whisker]
  simp [Slice.mapColours, Generator.mapColours, TangleEnd.flip]

section Fill

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- A word with the marked colours filled in and its coupons carried by `g`, with nested rows at
its coupons. -/
def fillWith {K : List (TangleEnd (C ⊕ Fin n)) → List (TangleEnd (C ⊕ Fin n)) → Type w}
    {X : Fin n → C} (g : ∀ {s t : List (TangleEnd (C ⊕ Fin n))}, K s t →
      CouponColour C (s.map (Prod.map (Sum.elim _root_.id X) _root_.id))
        (t.map (Prod.map (Sum.elim _root_.id X) _root_.id))) (V : C)
    (W : SlicedTangle (C ⊕ Fin n) K
      (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ [(.inl V, true)])
      [(.inl V, true)]) :
    SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)] :=
  (bracketWord (W.mapColours (Sum.elim _root_.id X) g)).copy
    (by rw [List.map_id'', List.map_append, map_redPairs, List.map_ofFn]; · rfl
        exact fun _ => rfl)
    rfl

/-- **The closure of the little arcs and a filled word has the class of the filled closed word.** -/
theorem rowsValue_closure_fillWith
    {K : List (TangleEnd (C ⊕ Fin n)) → List (TangleEnd (C ⊕ Fin n)) → Type w} {X : Fin n → C}
    (g : ∀ {s t : List (TangleEnd (C ⊕ Fin n))}, K s t →
      CouponColour C (s.map (Prod.map (Sum.elim _root_.id X) _root_.id))
        (t.map (Prod.map (Sum.elim _root_.id X) _root_.id))) {V : C}
    (W : SlicedTangle (C ⊕ Fin n) K
      (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ [(.inl V, true)])
      [(.inl V, true)]) {d : SlicedTangle (C ⊕ Fin n) K [] []}
    (h : Equivalent (SlicedTangle.closeUp
      ⟨pairCups (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) [(.inl V, true)] ++ W.slices,
        (isPath_pairCups _ _).append W.isPath⟩) d) :
    rowsReading.value (RibbonDiagramB.closure
        ((bottomArcs n X V).comp (cutExpression (fillWith g V W)))) =
      rowsReading.value (rowsExpression (bracketWord (d.mapColours (Sum.elim _root_.id X) g)).slices
        (bracketWord (d.mapColours (Sum.elim _root_.id X) g)).isPath) := by
  let d' : SlicedTangle C (CouponColour C) [] [] := d.mapColours (Sum.elim _root_.id X) g
  refine (rowsValue_closure_bottomArcs (fillWith g V W)).trans ?_
  refine Eq.trans ?_ ((rowsValue_rowsExpression (bracketWord d')).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm
  refine Eq.trans ?_ (Quotient.sound (Equivalent.mapColours _root_.id
    (fun {_ _} f => bracketBox f) (Equivalent.mapColours (Sum.elim _root_.id X) g h)))
  refine DiagramCategory.homMk_eq_of_slices ?_
  show _ = ((SlicedTangle.closeUp (⟨_, (isPath_pairCups _ _).append W.isPath⟩ :
    SlicedTangle _ _ [(Sum.inl V, true)] [(Sum.inl V, true)])).slices.map _).map _
  rw [map_slices_closeUp]
  simp only [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
    fillWith, bracketWord, SlicedTangle.mapColours, List.map_append,
    map_mapColours_whisker, map_pairCups, List.map_ofFn, List.map_cons, List.map_nil]
  simp [Slice.mapColours, Generator.mapColours, TangleEnd.flip, Function.comp_def,
    SlicedTangle.copy]

/-- A word with the marked colours filled in. -/
abbrev fillWord (X : Fin n → C) (V : C)
    (W : SlicedTangle (C ⊕ Fin n) (UncutColour C n)
      (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ [(.inl V, true)])
      [(.inl V, true)]) :
    SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)] :=
  fillWith (fillCoupon X) V W

variable {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
  RibbonGraphB.Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}

/-- The colours and labels of a diagram with a colour of its own at each marked annulus. -/
def uncutLabelling (hann : ∀ i, G.graph.annular (κ i) = true) :
    G.graph.Labelling (C ⊕ Fin n) (UncutColour C n) where
  col := Function.extend κ Sum.inr (Sum.inl ∘ G.colouring.ribbon)
  lab c := liftLabel n (((idTransfer C).labelling G.colouring).lab c)
  bottom_eq c := by
    show (((idTransfer C).labelling G.colouring).lab c).bottom.map _ = _
    rw [((idTransfer C).labelling G.colouring).bottom_eq, List.map_map]
    refine List.map_congr_left fun b hb => Prod.ext (Eq.symm ?_) rfl
    exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
      G.graph.annular_not_leg b.1 b.2 c false (hi ▸ hann i) hb
  top_eq c := by
    show (((idTransfer C).labelling G.colouring).lab c).top.map _ = _
    rw [((idTransfer C).labelling G.colouring).top_eq, List.map_map]
    refine List.map_congr_left fun b hb => Prod.ext (Eq.symm ?_) rfl
    exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
      G.graph.annular_not_leg b.1 b.2 c true (hi ▸ hann i) hb

/-- Filling the new colours gives the graph of the recoloured diagram. -/
theorem isIsotopic_substitute_uncut (hκ : Function.Injective κ)
    (hann : ∀ i, G.graph.annular (κ i) = true)
    (X : Fin n → C) (R : G.Realisation) :
    ClosedEmbeddedRibbonGraph.IsIsotopic
      ((R.recolourAnnuli hann X).embedded
        ((idTransfer C).labelling (G.recolourAnnuli hann X).colouring)
        RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
        (G.recolourAnnuli hann X).not_isFree_empty)
      ((R.embedded (uncutLabelling hann) RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
        G.not_isFree_empty).substitute (Sum.elim _root_.id X) (fillCoupon X)) := by
  have hcol : ∀ r, Sum.elim _root_.id X ((uncutLabelling hann).col r) = G.annuliColours κ X r := by
    intro r
    by_cases h : ∃ i, κ i = r
    · obtain ⟨i, rfl⟩ := h
      rw [G.annuliColours_apply hκ]
      exact congrArg (Sum.elim _root_.id X) (hκ.extend_apply _ _ i)
    · simp [uncutLabelling, RibbonGraphB.Diagram.annuliColours, Function.extend_apply' _ _ _ h]
  refine Canon.ClosedEmbeddedRibbonGraph.IsIsotopic.of_hasPieces ⟨Equiv.refl _, Equiv.refl _,
    Equiv.refl _, fun i => hcol _, fun i => hcol _, fun c => ?_, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine (mapColours_liftLabel X _).trans ?_
  refine (idTransfer C).labelling_lab_eq G.colouring (G.recolourAnnuli hann X).colouring
    (fun top => ?_) ?_
  · refine List.map_congr_left fun b hb => Prod.ext ?_ rfl
    exact (G.annuliColours_of_ne X fun i hi =>
      G.graph.annular_not_leg b.1 b.2 c top ((congrArg G.graph.annular hi).symm.trans (hann i))
        hb).symm
  · exact (RibbonGraphB.arrowMk_eqToHom_comp _ _ _).symm

/-- The strand with the colour of a marked annulus is a loop, and no other strand has it. -/
theorem exists_loop_uncut (hκ : Function.Injective κ) (hann : ∀ i, G.graph.annular (κ i) = true)
    (R : G.Realisation) (i : Fin n) :
    ∃ l, (R.embedded (uncutLabelling hann) RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
        G.not_isFree_empty).1.strandColour (Sum.inl l) = Sum.inr i ∧
      ∀ e, (R.embedded (uncutLabelling hann) RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
        G.not_isFree_empty).1.strandColour e = Sum.inr i → e = Sum.inl l := by
  let Λ := uncutLabelling (G := G) hann
  have hcol : ∀ r, Λ.col r = Sum.inr i → r = κ i := fun r h => by
    by_cases hr : ∃ k, κ k = r
    · obtain ⟨k, rfl⟩ := hr
      exact congrArg κ (Sum.inr.inj ((hκ.extend_apply _ _ k).symm.trans h))
    · exact absurd ((Function.extend_apply' _ _ _ hr).symm.trans h) (by simp)
  let φ := R.strandEquiv Λ RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
    G.not_isFree_empty
  obtain ⟨e | e, he⟩ := φ.surjective (κ i)
  · refine ⟨e, ?_, fun e' he' => φ.injective ?_⟩
    · rw [R.strandColour_embedded, ← R.strandEquiv_apply]
      exact (congrArg Λ.col he).trans (hκ.extend_apply _ _ i)
    · rw [R.strandColour_embedded, ← R.strandEquiv_apply] at he'
      exact (hcol _ he').trans he.symm
  · have h := R.annular_strandEquiv Λ RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
      G.not_isFree_empty (Sum.inr e)
    exact absurd ((congrArg G.graph.annular he).symm.trans h) (by rw [hann i]; simp)

/-- **A diagram is presented by the expressions with the class of a word that draws its graph.** -/
theorem isPresentedBy_of_isDrawing (R : G.Realisation)
    {T : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded ((idTransfer C).labelling G.colouring)
      RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _) G.not_isFree_empty) T)
    {d : SlicedTangle C (CouponColour C) [] []}
    (hd : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) d) {e : RibbonDiagramB C .unit .unit}
    (he : rowsReading.value e =
      rowsReading.value (rowsExpression (bracketWord d).slices (bracketWord d).isPath)) :
    G.IsPresentedBy e := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn e
  obtain ⟨RD⟩ := RibbonGraphB.Diagram.exists_realisation D
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord d).slices (bracketWord d).isPath)
  obtain ⟨RD'⟩ := RibbonGraphB.Diagram.exists_realisation D'
  have hdef : D.IsDeformableTo D' :=
    (isomorphic_of_rowsValue_eq he hD hD').isDeformableTo
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty
  have hisoD := hdef.isIsotopic (Lab := fun K => (idTransfer C).labelling K) (F := id)
    RibbonGraphB.isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p)
    (fun _ _ => rfl)
    (fun K K' _ _ he ha => (idTransfer C).labelling_lab_eq K K' he ha) RD RD'
  obtain ⟨G'', hiso'', hdraw''⟩ := exists_isDrawing_of_figure_eq _ D' RD' hD'
  have hfg : (idTransfer C).mapDiagram (forgetWord (bracketWord d)) = d :=
    SlicedTangle.ext ((slices_mapDiagram_idTransfer _).trans (slices_forget_bracketWord d))
  rw [hfg] at hdraw''
  refine ⟨D, hD, RibbonGraphB.Exists.isDeformableTo_of_isIsotopic RD R
    ((idTransfer C).labelling D.colouring) ((idTransfer C).labelling G.colouring)
    (fun _ _ h => h)
    (fun c c' h => (idTransfer C).arrow_eq_of_labelling_lab_eq bijective_id G.colouring
      D.colouring h)
    CGP.spaceEquiv ?_⟩
  exact .trans _ _ _ hisoD (.trans _ _ _ hiso'' (.trans _ _ _
    (Skein.OneWord.isIsotopic_of_isDrawing hdraw'' hd) (.symm _ _ hT)))

/-- **One word gives the cuts for all colours of the annuli.**  In every drawing of the closed up
word each of the new colours is that of one loop alone. -/
theorem exists_uncutWord (hκ : Function.Injective κ) (hann : ∀ i, G.graph.annular (κ i) = true)
    {r₀ : Fin G.graph.ribbons} (hr₀ : r₀ ∉ range κ) :
    ∃ W : SlicedTangle (C ⊕ Fin n) (UncutColour C n)
        (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++
          [(.inl (G.colouring.ribbon r₀), true)])
        [(.inl (G.colouring.ribbon r₀), true)],
      (∀ T : ClosedEmbeddedRibbonGraph (C ⊕ Fin n) (UncutColour C n) (𝓡 3)
          (EuclideanSpace ℝ (Fin 3)),
        Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) (SlicedTangle.closeUp
          ⟨pairCups (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n))
              [(.inl (G.colouring.ribbon r₀), true)] ++ W.slices,
            (isPath_pairCups _ _).append W.isPath⟩) →
        ∀ i, ∃ l, T.1.strandColour (Sum.inl l) = Sum.inr i ∧
          ∀ e, T.1.strandColour e = Sum.inr i → e = Sum.inl l) ∧
      ∀ X : Fin n → C, ∃ G', G.IsRecolouring κ X G' ∧ G'.IsPresentedBy
        (RibbonDiagramB.closure ((bottomArcs n X (G.colouring.ribbon r₀)).comp
          (cutExpression (fillWord X _ W)))) := by
  classical
  obtain ⟨R⟩ := G.exists_realisation
  set S := R.embedded (uncutLabelling hann) RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
    G.not_isFree_empty
  obtain ⟨S', d, hiso, hdraw, -, -⟩ := Skein.RibbonTangle.exists_isIsotopic_isDrawing S
  have hocc : ∀ r, Occurs ((uncutLabelling hann).col r) d.slices := fun r => by
    obtain ⟨e, he⟩ := (R.strandEquiv (uncutLabelling hann) RibbonGraphB.isEmbeddingOn_ofCoords3
      (subset_univ _) G.not_isFree_empty).surjective r
    obtain ⟨e', he'⟩ := (hiso.exists_strandColour_eq_iff _).1
      ⟨e, show S.1.strandColour e = (uncutLabelling hann).col r by
        rw [R.strandColour_embedded, ← R.strandEquiv_apply, he]⟩
    obtain ⟨x, hx, a, ha, hac⟩ := Skein.RibbonLevel.exists_end_of_isDrawing hdraw e'
    exact he' ▸ hac ▸ occurs_of_mem d.isPath hx ha
  set V := G.colouring.ribbon r₀
  have h₀ : (uncutLabelling hann).col r₀ = Sum.inl V :=
    Function.extend_apply' _ _ _ hr₀
  obtain ⟨W, hW, hWd⟩ := exists_cutWord d (c₀ := Sum.inl V)
    (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) (List.nodup_ofFn.2 Sum.inr_injective)
    (fun h => by obtain ⟨i, hi⟩ := List.mem_ofFn.1 h; simp at hi)
    (h₀ ▸ hocc r₀)
    (fun c hc => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
      exact (show (uncutLabelling hann).col (κ i) = Sum.inr i from hκ.extend_apply _ _ i) ▸
        hocc (κ i))
  refine ⟨⟨W, hW⟩, fun T hT i => ?_, fun X => ⟨G.recolourAnnuli hann X,
    G.figure_recolourAnnuli hκ hann X, ?_⟩⟩
  · obtain ⟨l, hl, hu⟩ := exists_loop_uncut hκ hann R i
    obtain ⟨eL, eE, he⟩ := hiso.exists_strandEquiv
    obtain ⟨eL', eE', he'⟩ := exists_strandEquiv_of_equivalent (Relation.EqvGen.symm _ _ hWd)
      hdraw hT
    refine ⟨eL' (eL l), ((he' (Sum.inl (eL l))).trans (he (Sum.inl l))).trans hl, fun e h => ?_⟩
    obtain ⟨e₁, rfl⟩ := (Equiv.sumCongr eL' eE').surjective e
    obtain ⟨e₀, rfl⟩ := (Equiv.sumCongr eL eE).surjective e₁
    rw [he', he] at h
    rw [hu e₀ h]
    rfl
  -- the drawing with the colours filled in
  let d' : SlicedTangle C (CouponColour C) [] [] :=
    d.mapColours (Sum.elim _root_.id X) (fillCoupon X)
  set D₁ := G.recolourAnnuli hann X
  set R₁ := R.recolourAnnuli hann X
  have hiso₁ : ClosedEmbeddedRibbonGraph.IsIsotopic
      (R₁.embedded ((idTransfer C).labelling D₁.colouring) RibbonGraphB.isEmbeddingOn_ofCoords3
        (subset_univ _) D₁.not_isFree_empty)
      (S'.substitute (Sum.elim _root_.id X) (fillCoupon X)) :=
    .trans _ _ _ (isIsotopic_substitute_uncut hκ hann X R) hiso.substitute
  have hdraw₁ : Skein.IsDrawing (Skein.RibbonPicture.ofGraph
      (S'.substitute (Sum.elim _root_.id X) (fillCoupon X)).1) d' := by
    rw [Skein.RibbonPicture.ofGraph_substitute]
    exact hdraw.mapColours
  exact isPresentedBy_of_isDrawing R₁ hiso₁ hdraw₁
    (rowsValue_closure_fillWith (fillCoupon X) ⟨W, hW⟩ hWd)

end Fill

end Lyubashenko.Bichrome

end
