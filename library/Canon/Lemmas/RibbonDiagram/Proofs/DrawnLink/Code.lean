/-
The link diagram read off a closed ribbon diagram without coupons is a diagram of its framed link.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.DrawnColours
import Canon.Lemmas.CGP.Sweep.Flat
import Canon.Lemmas.FurtherNotions.RibbonMoves
import Canon.Lemmas.RibbonDiagram.Proofs.DrawnLink.DrawnWord
import Canon.Lemmas.RibbonDiagram.Proofs.DrawnLink.Graph
import Canon.Lemmas.RibbonDiagram.Proofs.DrawnLink.Numbered

/-!
# The link diagram of a closed ribbon diagram

A closed ribbon diagram without coupons is a framed link in space whose components have directions
and colours.  The oriented link diagram that is read off an expression for it
(`RibbonDiagramB.linkCode`) is a diagram of this framed link with the blackboard framing, and the
colours read off are those of the components.

The proof writes the expression as a sweep.  The slices of the sweep have the same link diagram, and
they are isotopic to every sliced diagram of the framed link.

## Main results

* `RibbonDiagramB.exists_isBlackboardDiagramOf_linkCode`
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB Set
open Canon Canon.SlicedTangle
open scoped Manifold ContDiff

noncomputable section

namespace RibbonDiagramB

attribute [local instance] Row.rightRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
  {E : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {n : ℕ} {N : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {κ : Fin n → C}

/-- A closed diagram with its colours lifted to the category that the ribbon graphs generate. -/
private abbrev liftClosed (E : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    Diagram (Boundary.empty : Boundary (GraphAb C)) Boundary.empty :=
  Export.liftOpen (boundary_liftRow_pts FreeMonoidalCategory.unit)
    (boundary_liftRow_pts FreeMonoidalCategory.unit) E

/-- A closed diagram that is a framed link stays so when the colours are lifted. -/
private theorem isUnionWithLink_liftClosed
    (hN : Export.IsUnionWithLink (InManifold.void _) N κ (Published3.Links.spaceGraph E)) :
    Export.IsUnionWithLink (InManifold.void _) N (fun i => liftColour (κ i))
      (Published3.Links.spaceGraph (liftClosed E)) := by
  have hfig : IsLiftFigure E.figure (liftClosed E).figure := Export.isLiftFigure_liftOpen E
  refine ⟨fun i t h => notMem_empty _ ((InManifold.void_support (C := GraphAb C) _).subset h),
    ?_, ?_⟩
  · refine eq_empty_of_forall_notMem ?_
    rintro w ⟨w₀, hw₀, -⟩
    obtain ⟨a, ha, -⟩ := hfig.2.1 w₀ hw₀
    exact notMem_empty _ (hN.2.1.subset (show (Skein.ofCoords3 ∘ w₀.1, a) ∈
      (Published3.Links.spaceGraph E).coupons from ⟨(w₀.1, a), ha, rfl, IsSameCoupon.refl _⟩))
  · let g : (Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) →
        Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × GraphAb C :=
      fun z => ⟨z.1, z.2.1, z.2.2.1, liftColour z.2.2.2⟩
    have h : (Published3.Links.spaceGraph (liftClosed E)).strands =
        g '' (Published3.Links.spaceGraph E).strands := by
      ext z
      constructor
      · rintro ⟨_, hz, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hfig.1.subset hz
        exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨_, hfig.1.superset (mem_image_of_mem _ hy), rfl⟩
    rw [h, hN.2.2]
    ext z
    constructor
    · rintro ⟨_, hz | ⟨i, t, x, hx, y, hy, w, rfl⟩, rfl⟩
      · exact hz.elim
      · exact Or.inr ⟨i, t, x, hx, y, hy, w, rfl⟩
    · rintro (hz | ⟨i, t, x, hx, y, hy, w, rfl⟩)
      · exact hz.elim
      · exact ⟨_, Or.inr ⟨i, t, x, hx, y, hy, w, rfl⟩, rfl⟩

/-- New colours given three times. -/
private theorem map_colourStrands {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ)
    (l : List (Slice α (NoCoupon α))) :
    ((l.map (Slice.colourStrands f : _ → Slice β (NoCoupon β))).map
      (Slice.colourStrands g : _ → Slice γ (NoCoupon γ))).map
        (Slice.colourStrands h : _ → Slice δ (NoCoupon δ)) =
      l.map (Slice.colourStrands fun a => h (g (f a))) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon b => exact b.elim
  | _ => simp [Slice.colourStrands, Generator.colourStrands, Prod.map]

/-- The slices of a sweep for a coloured framed link are a diagram of the framed link whose strands,
numbered by the components, have been given the colours. -/
theorem exists_isNumberedDiagram_sliced {S : Sweep C [] []}
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.figure = S.diagram.figure) (hE : D.IsDeformableTo E)
    (hN : Export.IsUnionWithLink (InManifold.void _) N κ (Published3.Links.spaceGraph E)) :
    ∃ d : SlicedTangle (Fin N.toPeriodOneFramed.numComponents)
        (NoCoupon (Fin N.toPeriodOneFramed.numComponents)) [] [],
      d.IsNumberedDiagram ∧ d.colourStrands κ = S.sliced := by
  let : Canon.RibbonCategory (GraphAb C) :=
    TensorCat.toOtherRibbonCategory graphTwist isRibbon_graphTwist
  obtain ⟨ν, hν, hF, hiso⟩ := DrawnLink.exists_isNormalTo N
  obtain ⟨-, d, -, -, hd⟩ :=
    (⟨N.toPeriodOneFramed.toLink, ν, hν⟩ :
      SpatialFramedLink).exists_isIsotopic_isDrawing_isNumberedDiagram
  have hP : (liftClosed E).IsPresentedBy (liftExpr S.diagram) :=
    ⟨liftClosed D, FurtherNotions.RibbonPresentation.figure_liftOpen (X := FreeMonoidalCategory.unit)
      (Y := FreeMonoidalCategory.unit) (E := S.diagram) (D := D) hD,
      Export.isDeformableTo_liftOpen hE⟩
  obtain ⟨e, he, hew⟩ := DrawnLink.exists_isNumberedDiagram_of_equivalent hd
    (DrawnLink.equivalent_colourStrands hP S.isDrawnBy hF (isUnionWithLink_liftClosed hN) hd)
  refine ⟨_, he.colourStrands_of_isIsotopicVia hiso, SlicedTangle.ext (List.map_injective_iff.2
    (Slice.colourStrands_injective liftColour_injective) (Eq.trans ?_
      (congrArg SlicedTangle.slices hew)))⟩
  exact map_colourStrands (Equiv.refl _) κ liftColour e.slices

/-- **The link diagram of a closed ribbon diagram without coupons.**  Let the closed expression `L`
have the drawing `E`, and let `E` be in space the framed link `N` whose component `i` has the colour
`κ i`.  The oriented link diagram that `linkCode` reads off `L` is a diagram of `N` with the
blackboard framing, and the colour that it gives to a component is the colour of the component of
`N` drawn there. -/
theorem exists_isBlackboardDiagramOf_linkCode {P : Diagram.PD} {o : P.Orientation}
    {χ : P.Component → C} (h : L.linkCode = some ⟨P, o, χ⟩) (hE : E.figure = L.figure)
    (hN : Export.IsUnionWithLink (InManifold.void _) N κ (Published3.Links.spaceGraph E)) :
    ∃ e : P.Component ≃ Fin n, P.IsBlackboardDiagramOf o N e ∧ ∀ q, κ (e q) = χ q := by
  obtain ⟨S, hS, hcode⟩ := exists_sweep_linkCode L (by rw [h]; exact Option.some_ne_none _)
  rw [h] at hcode
  obtain ⟨D, hD⟩ := isDrawn S.diagram
  obtain ⟨d, hd, hdS⟩ := exists_isNumberedDiagram_sliced hD
    ((FurtherNotions.RibbonPresentation.isotopicB_iff_isDeformableTo hD hE).1 hS.symm) hN
  obtain ⟨e, he, hlab⟩ := DrawnLink.exists_isBlackboardDiagramOf hd
    ((S.toLinkDiagram_linkCode hcode).trans ((congrArg linkDiagram hdS).symm.trans
      (DrawnLink.linkDiagram_colourStrands hd κ)))
  refine ⟨e, he, ?_⟩
  have key : ∀ x s, κ (e (P.componentOf (P.slotDart o (x, s)))) =
      χ (P.componentOf (P.slotDart o (x, s))) := fun x s => by
    have h := (congrArg (·[x.1]?) ((congrArg crossingLabels hdS).symm.trans
      (DrawnLink.crossingLabels_colourStrands d κ))).symm.trans (S.crossingLabels_sliced hcode x)
    obtain ⟨h₁, h₀⟩ := Prod.mk.inj (Option.some.inj ((congrArg (Option.map (Prod.map κ κ))
      (hlab x)).symm.trans (List.getElem?_map.symm.trans h)))
    have hopp : ∀ s, P.componentOf (P.slotDart o (x, s + 2)) =
        P.componentOf (P.slotDart o (x, s)) := fun s =>
      (congrArg P.componentOf (P.slotDart_opposite o (x, s))).trans (P.componentOf_opp _)
    fin_cases s
    · exact h₀
    · exact h₁
    · exact (congrArg (fun q => κ (e q)) (hopp 0)).trans (h₀.trans (congrArg χ (hopp 0)).symm)
    · exact (congrArg (fun q => κ (e q)) (hopp 1)).trans (h₁.trans (congrArg χ (hopp 1)).symm)
  rintro (q | k)
  · induction q using Quotient.inductionOn with | _ d => ?_
    obtain ⟨⟨x, s⟩, rfl⟩ := (P.slotDart o).surjective d
    exact key x s
  · exact (Fin.cast (S.loops_eq_zero hcode) k).elim0

end RibbonDiagramB
