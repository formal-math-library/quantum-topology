import Canon.Bridge.Proofs.CGP.RecolourLoops
import Canon.Bridge.Proofs.CGP.SlicedWord
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.PresentationGraph
import Canon.Lyubashenko.Proofs.Bichrome.WordsDrawn
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId

/-!
# A recoloured presentation as the rest with loops

The colours of a diagram are its labels under the identity of a ribbon category. So the graph in
space of an expression that presents a recoloured surgery presentation is isotopic to the rest of
the presentation with the link as loops of the new colours, and the word of the expression draws
a graph isotopic to it.

## Main results

* `RibbonGraphB.Diagram.colourLabelling_eq_labelling`
* `Lyubashenko.exists_figure_eq_isIsotopic_withLoops`: recoloured presentations are the rest
  with loops.
* `Lyubashenko.exists_isDrawing_withLoops`: their words draw it.
* `Lyubashenko.isAdmissibleGraph_restGraph`: the rest is admissible.
-/

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The two ways to add a last unit agree. -/
theorem lineObjIso_hom_eq : ∀ (s : List (Canon.TangleEnd V))
    (e : lineObj s = RibbonGraphB.tensorList (s.map (Canon.endObject id))),
    (lineObjIso s).hom = eqToHom e ≫ (RibbonGraphB.endsTensorIso s).hom
  | [], e => (Category.id_comp (𝟙 (𝟙_ V))).symm
  | [a], e => by simp [lineObjIso, RibbonGraphB.endsTensorIso]; rfl
  | a :: b :: s, e => by
    have e' : lineObj (b :: s) =
        RibbonGraphB.tensorList ((b :: s).map (Canon.endObject id)) :=
      congrArg RibbonGraphB.tensorList
        (List.map_congr_left fun c _ => (endObject_id_eq c).symm)
    have key : ∀ {P P' Q Q' R : V} (p : P = P') (q : Q = Q') (g : Q' ⟶ R) (h : P ⊗ Q = P' ⊗ Q'),
        eqToHom p ⊗ₘ (eqToHom q ≫ g) = eqToHom h ≫ P' ◁ g := by
      rintro _ _ _ _ _ rfl rfl g h
      simp
    show eqToHom (endObject_id_eq a).symm ⊗ₘ (lineObjIso (b :: s)).hom = _
    rw [lineObjIso_hom_eq (b :: s) e']
    exact key _ _ _ e

end RibbonSkein.OtherBridge

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] {A B : Boundary C}

/-- **The colours of a diagram are its labels under the identity.** -/
theorem colourLabelling_eq_labelling (D : Diagram A B) :
    D.colourLabelling = (Lyubashenko.Bichrome.idTransfer C).labelling D.colouring := by
  have key : ∀ (s t : List (Canon.TangleEnd C)) (X Y : C) (f : X ⟶ Y)
      (hs : RibbonSkein.OtherBridge.lineObj s = X) (ht : Y = RibbonSkein.OtherBridge.lineObj t)
      (hX : X = tensorList (s.map (Canon.endObject id)))
      (hY : Y = tensorList (t.map (Canon.endObject id))),
      (RibbonSkein.OtherBridge.lineObjIso s).inv ≫ eqToHom hs ≫ f ≫ eqToHom ht ≫
          (RibbonSkein.OtherBridge.lineObjIso t).hom =
        (endsTensorIso s).inv ≫ eqToHom hX.symm ≫ f ≫ eqToHom hY ≫ (endsTensorIso t).hom := by
    intro s t X Y f hs ht hX hY
    rw [Iso.inv_comp_eq, RibbonSkein.OtherBridge.lineObjIso_hom_eq t (ht.symm.trans hY),
      RibbonSkein.OtherBridge.lineObjIso_hom_eq s (hs.trans hX), Category.assoc,
      Iso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]
  have hlab : ∀ c, D.colourLabelling.lab c =
      ((Lyubashenko.Bichrome.idTransfer C).labelling D.colouring).lab c := fun c =>
    (congrArg (Canon.CouponLabel.mk (Coupon := Canon.CouponColour C) _ _)
      (key _ _ _ _ _ _ _ (D.graph.baseColour_eq D.colouring.ribbon c false)
        (D.graph.baseColour_eq D.colouring.ribbon c true))).trans
      (Lyubashenko.Bichrome.translateCoupon_idTransfer _).symm
  have hext : ∀ (L L' : D.graph.Labelling C (Canon.CouponColour C)),
      L.col = L'.col → L.lab = L'.lab → L = L' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl
    rfl
  exact hext _ _ rfl (funext hlab)

end RibbonGraphB.Diagram

namespace Lyubashenko

open CGP Canon.Skein.RibbonLevel
open RibbonGraphB (isEmbeddingOn_ofCoords3)
open RibbonDiagramB.OtherBridge (BracketedColour rowsExpression forgetWord rowsReading)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- The framed link of the annuli misses the graph of the rest. -/
theorem disjoint_framedLink_restGraph (h : IsSurgeryPresentation Tb φ G κ T)
    (R : h.rest.Realisation) :
    Disjoint (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink.image
      (restGraph h R).1.image := by
  refine (disjoint_image_restGraph h R).mono_left fun x hx => ?_
  obtain ⟨y, hy, e⟩ := hx
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
  exact e ▸ mem_iUnion.2 ⟨i, t, rfl⟩

/-- **The rest is admissible** for red colours that it avoids, if the presented graph has a
colour in the ideal. -/
theorem isAdmissibleGraph_restGraph (h : IsSurgeryPresentation Tb φ G κ T)
    (R : h.rest.Realisation) {red : C → Prop} {I : ObjectProperty C}
    (hred : ∀ ρ, ρ ∉ range κ → ¬ red (G.colouring.ribbon ρ))
    {e : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (he : e ∈ T.strands)
    (hI : I e.2.2.2) : Bichrome.IsAdmissibleGraph red I (restGraph h R) := by
  obtain ⟨ρ, hρ, hcol⟩ := exists_ribbon_of_mem_strands h he
  have hblue : ∀ j, ¬ red (h.rest.colouring.ribbon j) := fun j => hred _ fun ⟨i, hi⟩ =>
    ((G.graph.keptRibbon (Finset.univ.image κ)) j).2
      (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
  refine ⟨fun c a ha => ?_, ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    all_goals
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact hblue _
  have hmem : ρ ∉ Finset.univ.image κ := fun hm =>
    let ⟨i, _, hi⟩ := Finset.mem_image.1 hm
    hρ ⟨i, hi⟩
  obtain ⟨j, hj⟩ : ∃ j, h.rest.colouring.ribbon j = e.2.2.2 := by
    refine ⟨(G.graph.keptRibbon (Finset.univ.image κ)).symm ⟨ρ, hmem⟩, ?_⟩
    show G.colouring.ribbon _ = _
    rw [Equiv.apply_symm_apply]
    exact hcol
  suffices hs : ∃ s, (restGraph h R).1.strandColour s = e.2.2.2 by
    obtain ⟨s, hs⟩ := hs
    exact ⟨s, hs ▸ hj ▸ hblue j, hs ▸ hI⟩
  cases ha : h.rest.graph.annular j
  · refine ⟨Sum.inr ((RibbonGraphB.Diagram.Realisation.edgeIndex h.rest).symm ⟨j, ha⟩), ?_⟩
    show h.rest.colouring.ribbon (RibbonGraphB.Diagram.Realisation.edgeIndex h.rest _).1 = _
    rw [Equiv.apply_symm_apply]
    exact hj
  · refine ⟨Sum.inl ((RibbonGraphB.Diagram.Realisation.loopIndex h.rest).symm ⟨j, ha⟩), ?_⟩
    show h.rest.colouring.ribbon (RibbonGraphB.Diagram.Realisation.loopIndex h.rest _).1 = _
    rw [Equiv.apply_symm_apply]
    exact hj

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- **A recoloured presentation is the rest with loops**: an expression that presents the
presentation recoloured by `X` has the figure of a diagram all whose graphs in space are isotopic
to the rest with the link as loops coloured by `X`. -/
theorem exists_figure_eq_isIsotopic_withLoops (h : IsSurgeryPresentation Tb φ G κ T)
    (R : h.rest.Realisation) (X : Fin n → C)
    {G' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} (hG' : G.IsRecolouring κ X G')
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : G'.IsPresentedBy E) :
    ∃ D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
        RibbonGraphB.Boundary.empty,
      D.figure = E.figure ∧ ∀ RD : D.Realisation,
        Canon.ClosedEmbeddedRibbonGraph.IsIsotopic
          (RD.embedded D.colourLabelling isEmbeddingOn_ofCoords3 (subset_univ _)
            D.not_isFree_empty)
          (Canon.RibbonValue.withLoops (restGraph h R)
            (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink X
            (disjoint_framedLink_restGraph h R)) := by
  obtain ⟨D, hDE, hdef⟩ := hE
  refine ⟨D, hDE, fun RD => ?_⟩
  obtain ⟨RG'⟩ := G'.exists_realisation
  obtain ⟨RG⟩ := G.exists_realisation
  have hann : ∀ i, G.graph.annular (κ i) = true := fun i => (h.2.2.1 i).1
  let R₀ : h.rest.Realisation := RG.withoutAnnuli h.annular_of_mem
  obtain ⟨h2, h1⟩ := G.figure_recolourAnnuli h.2.1 hann X
  have hfig : G'.figure = (G.recolourAnnuli hann X).figure :=
    Prod.ext (hG'.2.trans h1.symm) (hG'.1.trans h2.symm)
  have ho : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      RibbonGraphB.spaceOrientation).PreservesAt (Manifold.Orientation.euclidean 3)
        Skein.ofCoords3 p := RibbonGraphB.preserves_ofCoords3
  have hlab : ∀ {Γ Γ' : RibbonGraphB} (K : Γ.Colouring C) (K' : Γ'.Colouring C)
      (c : Fin Γ.coupons) (c' : Fin Γ'.coupons),
      (∀ top, (Γ.legs c top).map (fun b => (K.ribbon b.1, Γ.upward b !top)) =
        (Γ'.legs c' top).map fun b => (K'.ribbon b.1, Γ'.upward b !top)) →
      Arrow.mk (K.coupon c) = Arrow.mk (K'.coupon c') →
        ((Bichrome.idTransfer C).labelling K).lab c =
          ((Bichrome.idTransfer C).labelling K').lab c' :=
    fun K K' c c' he ha => (Bichrome.idTransfer C).labelling_lab_eq K K' he ha
  have s1 := hdef.isIsotopic (Lab := fun K => (Bichrome.idTransfer C).labelling K) (F := id)
    isEmbeddingOn_ofCoords3 ho (fun _ _ => rfl) hlab RD RG'
  have s2 := RibbonGraphB.Diagram.Realisation.isIsotopic_of_figure_eq
    (Lab := fun K => (Bichrome.idTransfer C).labelling K) (F := id)
    isEmbeddingOn_ofCoords3 ho (fun _ _ => rfl) hlab RG' (RG.recolourAnnuli hann X) hfig
  have hc : Canon.EmbeddedRibbonGraph.IsCarriedBy id
      (R₀.embedded ((Bichrome.idTransfer C).labelling h.rest.colouring) isEmbeddingOn_ofCoords3
        (subset_univ _) h.rest.not_isFree_empty).1 (restGraph h R).1 := by
    rw [restGraph, RibbonGraphB.Diagram.colourLabelling_eq_labelling]
    exact RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq (D := h.rest) (D' := h.rest) id
      (fun _ => rfl) (fun _ => rfl) (fun c c' => hlab _ _ c c') R₀ R isEmbeddingOn_ofCoords3
      (subset_univ _) _ (fun p _ => ho p) isEmbeddingOn_ofCoords3 (subset_univ _) _
      (fun p _ => ho p) rfl
  have hd : Disjoint ((G.annuliLink h.2.1 hann).toFramedLink.toRibbonGraph
        (Coupon := Canon.CouponColour C) X).1.image (restGraph h R).1.image := by
    erw [Canon.FramedLink.image_toRibbonGraph]
    exact disjoint_framedLink_restGraph h R
  have hd₀ : Disjoint ((G.annuliLink h.2.1 hann).toFramedLink.toRibbonGraph
        (Coupon := Canon.CouponColour C) X).1.image
      (R₀.embedded ((Bichrome.idTransfer C).labelling h.rest.colouring) isEmbeddingOn_ofCoords3
        (subset_univ _) h.rest.not_isFree_empty).1.image := by
    rw [R₀.image_embedded, ← image_restGraph h R]
    exact hd
  have s3 := RG.isCarriedBy_withLoops (Lab := fun K => (Bichrome.idTransfer C).labelling K)
    (F := id) (fun _ _ => rfl) hlab h.2.1 hann (fun i => (h.2.2.1 i).2.1) X hd₀
  have s4 := (Canon.EmbeddedRibbonGraph.isCarriedBy_id _).union hc hd₀ hd
  rw [RibbonGraphB.Diagram.colourLabelling_eq_labelling]
  refine Relation.EqvGen.trans _ _ _ s1 (Relation.EqvGen.trans _ _ _ s2 (Relation.EqvGen.trans _
    ⟨((G.annuliLink h.2.1 hann).toFramedLink.toRibbonGraph (Coupon := Canon.CouponColour C)
      X).1.union (R₀.embedded ((Bichrome.idTransfer C).labelling h.rest.colouring)
        isEmbeddingOn_ofCoords3 (subset_univ _) h.rest.not_isFree_empty).1 hd₀, ?_⟩ _
      s3.isIsotopic s4.isIsotopic))
  show _ + _ = 0
  rw [((G.annuliLink h.2.1 hann).toFramedLink.toRibbonGraph (Coupon := Canon.CouponColour C) X).2,
    (R₀.embedded ((Bichrome.idTransfer C).labelling h.rest.colouring) isEmbeddingOn_ofCoords3
      (subset_univ _) h.rest.not_isFree_empty).2]

/-- **The word of a recoloured presentation draws the rest with loops.** -/
theorem exists_isDrawing_withLoops (h : IsSurgeryPresentation Tb φ G κ T)
    (R : h.rest.Realisation) (X : Fin n → C)
    {G' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} (hG' : G.IsRecolouring κ X G')
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : G'.IsPresentedBy E) (d : Canon.SlicedTangle C (BracketedColour C) [] [])
    (hd : rowsReading.value E =
      Canon.SlicedTangle.DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d) :
    ∃ G₀ : ClosedGraph C,
      Canon.ClosedEmbeddedRibbonGraph.IsIsotopic (Canon.RibbonValue.withLoops (restGraph h R)
          (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink X
          (disjoint_framedLink_restGraph h R)) G₀ ∧
        Canon.Skein.IsDrawing (Canon.Skein.RibbonPicture.ofGraph G₀.1)
          ((Bichrome.idTransfer C).mapDiagram (forgetWord d)) := by
  obtain ⟨D, hDE, hiso⟩ := exists_figure_eq_isIsotopic_withLoops h R X hG' hE
  obtain ⟨RD⟩ := D.exists_realisation
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn (rowsExpression d.slices d.isPath)
  obtain ⟨R'⟩ := RibbonGraphB.Diagram.exists_realisation D'
  have hrows : rowsReading.value E = rowsReading.value (rowsExpression d.slices d.isPath) :=
    hd.trans ((RibbonDiagramB.OtherBridge.rowsValue_rowsExpression d).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  have hdef : D.IsDeformableTo D' :=
    (RibbonDiagramB.OtherBridge.isomorphic_of_rowsValue_eq hrows hDE hD').isDeformableTo
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty
  have hD := hdef.isIsotopic (Lab := fun K => (Bichrome.idTransfer C).labelling K) (F := id)
    isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p) (fun _ _ => rfl)
    (fun K K' _ _ he ha => (Bichrome.idTransfer C).labelling_lab_eq K K' he ha) RD R'
  obtain ⟨G₀, h₀, hdraw⟩ := Bichrome.exists_isDrawing_of_figure_eq d D' R' hD'
  have hw := hiso RD
  rw [RibbonGraphB.Diagram.colourLabelling_eq_labelling] at hw
  exact ⟨G₀, .trans _ _ _ (.symm _ _ hw) (.trans _ _ _ hD h₀), hdraw⟩

end Lyubashenko

end
