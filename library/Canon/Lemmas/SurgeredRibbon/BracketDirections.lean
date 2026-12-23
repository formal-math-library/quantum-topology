/-
The labelled ribbon graphs of an extended surgered ribbon graph for other directions on the
surgery ribbons.
-/
import Canon.SurgeredRibbon.Bracket
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.SurgeredRibbon.Directions
import Canon.Lemmas.SurgeredRibbon.Recolour

/-!
# Labelled ribbon graphs for other directions on the surgery ribbons

`RibbonGraphB.ESRG.Rep.exists_isLabelling_isValue`: in a closed graph without coupons, the functor
of Reshetikhin and Turaev takes the same value when some surgery ribbons are reversed and their
labels replaced by the dual ones.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB.ESRG.Rep

open Turned

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {P : Set C}

/-- Let the closed ribbons `Λ` and `Λ'` give directions to the surgery ribbons of a closed graph
without coupons, and let `b` be the ribbons of `Λ` that have the opposite direction in `Λ'`. Let
`t false` keep the labels, and let `t true` replace a label by a dual one.  Then every value for the
directions of `Λ` and the labels `t (b r) (c r)` is a value for those of `Λ'` and the labels `c`. -/
theorem exists_isLabelling_isValue {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {L : Set C}
    {t : Bool → C → C} (ht : ∀ a, t false a = a) (htL : ∀ b, ∀ a ∈ L, t b a ∈ L)
    (htt : ∀ b, ∀ a ∈ L, t b (t b a) = a) (hdual : ∀ a ∈ L, Nonempty (a ≅ (t true a)ᘁ))
    {R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty} (h0 : R.graph.graph.coupons = 0)
    {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : R.graph.IsSurgeryLink R.ribbons Λ) (hΛ' : R.graph.IsSurgeryLink R.ribbons Λ')
    {c : Fin Λ'.graph.ribbons → C} (hc : ∀ r, c r ∈ L)
    {e : Fin Λ.graph.ribbons → Fin Λ'.graph.ribbons} {b : Fin Λ.graph.ribbons → Bool}
    (he : (withColours Λ hΛ.1 (fun r => c (e r)) fun r => turnSign (b r) (Λ.graph.dir r)).figure =
      (withColours Λ' hΛ'.1 c Λ'.graph.dir).figure)
    {l : R.Labelling L} (hl : IsBracket.IsLabelling Λ (fun r => t (b r) (c (e r))) l)
    {f : 𝟙_ C ⟶ 𝟙_ C} (hf : IsBracket.IsValue (S := FreeMonoidalCategory.unit)
      (T := FreeMonoidalCategory.unit) θ (R.labelled l) f) :
    ∃ l' : R.Labelling L, IsBracket.IsLabelling Λ' c l' ∧
      IsBracket.IsValue (S := FreeMonoidalCategory.unit) (T := FreeMonoidalCategory.unit) θ
        (R.labelled l') f := by
  obtain ⟨D, E, hE, hq, rfl⟩ := hf
  let l' : R.Labelling L := ⟨withColours Λ' hΛ'.1 c Λ'.graph.dir,
    ⟨hΛ'.1, hΛ'.2.1, (bands_withColours hΛ'.1 c).trans hΛ'.2.2⟩, hc⟩
  obtain ⟨M, hM⟩ := Diagram.exists_figure_eq_sup
    (withColours R.graph h0 (fun r =>
      (⟨R.graph.colouring.ribbon r, false, by simp⟩ : MarkedColour L)) R.graph.graph.dir)
    (withColours Λ hΛ.1 (fun r =>
      (⟨t (b r) (c (e r)), b r, fun _ => htL _ _ (hc _)⟩ : MarkedColour L)) Λ.graph.dir) hΛ.2.1
  have hM0 : M.graph.coupons = 0 := (Diagram.coupons_eq_zero_iff_figure M).2 (by
    rw [hM]
    exact (congrArg₂ _ (figure_withColours_snd _ _ _ _)
      (figure_withColours_snd _ _ _ _)).trans (union_empty _))
  have hpiece {T : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h0 : T.graph.coupons = 0)
      (col : Fin T.graph.ribbons → MarkedColour L) (dir : Fin T.graph.ribbons → Bool)
      (k : MarkedColour L → C) (m : MarkedColour L → Bool) :
      turnFigure k m (withColours T h0 col dir).figure =
        (withColours T h0 (fun r => k (col r)) fun r => turnSign (m (col r)) (dir r)).figure :=
    (figure_turnDiagram k m (T := withColours T h0 col dir) h0).symm
  have hsame {T : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h0 : T.graph.coupons = 0) :
      (withColours T h0 T.colouring.ribbon T.graph.dir).figure = T.figure :=
    Prod.ext rfl ((figure_withColours_snd T h0 _ _).trans (Diagram.figure_snd_eq_empty h0).symm)
  have hsign (s : Bool) : turnSign false s = s := by cases s <;> rfl
  have h₁ : (turnDiagram (fun W : MarkedColour L => W.colour) (fun _ => false) M hM0).figure =
      R.graph.figure ⊔ l.link.figure := by
    rw [figure_turnDiagram, hM, turnFigure_sup, hpiece, hpiece]
    simp only [hsign]
    refine congrArg₂ _ (hsame h0) (Prod.ext ?_ ?_)
    · exact (figure_withColours_fst hΛ.1 _).trans hl.symm
    · exact (figure_withColours_snd _ _ _ _).trans (Diagram.figure_snd_eq_empty l.2.1.1).symm
  have h₂ : (turnDiagram (fun W : MarkedColour L => t W.mark W.colour)
      (fun W => W.mark) M hM0).figure = R.graph.figure ⊔ l'.link.figure := by
    rw [figure_turnDiagram, hM, turnFigure_sup, hpiece, hpiece]
    simp only [hsign, htt _ _ (hc _), ht]
    exact congrArg₂ _ (hsame h0) he
  obtain ⟨D', -, E', hE', hiso'⟩ := Diagram.exists_isomorphic_drawn
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit)
    (turnDiagram (fun W : MarkedColour L => t W.mark W.colour) (fun W => W.mark) M hM0) hM0
  refine ⟨l', figure_withColours_fst hΛ'.1 c, D', E', hE',
    (Quot.sound (Relation.EqvGen.symm _ _ hiso')).trans (labelled_eq_mk R l' _ h₂).symm, ?_⟩
  have hiso : E.Isomorphic (turnDiagram (fun W : MarkedColour L => W.colour) (fun _ => false) M
      hM0) := (Relation.EqvGen.is_equivalence _).eqvGen_iff.1
    (Quot.eqvGen_exact (hq.trans (labelled_eq_mk R l _ h₁)))
  have ι (V : MarkedColour L) : Nonempty (RibbonDiagramB.signedObj (V.colour, !false) ≅
      RibbonDiagramB.signedObj (t V.mark V.colour, !V.mark)) := by
    obtain ⟨a, _ | _, ha⟩ := V
    · exact ⟨eqToIso (ht a).symm⟩
    · exact hdual a (ha rfl)
  have h : (Boundary.empty : Boundary C).IsCentred := Boundary.isCentred_empty
  have key := ((hiso.isDeformableTo h h).presentedVal_eq hθ h h).trans
    ((presentedVal_turnDiagram hθ (fun V => (ι V).some) M hM0).trans
      ((hiso'.isDeformableTo h h).presentedVal_eq hθ h h))
  exact ((cancel_mono _).1 ((cancel_epi _).1
    ((RibbonDiagramB.hasValue_presentedVal hθ D E hE).symm.trans
      (key.trans (RibbonDiagramB.hasValue_presentedVal hθ D' E' hE'))))).symm

end RibbonGraphB.ESRG.Rep
