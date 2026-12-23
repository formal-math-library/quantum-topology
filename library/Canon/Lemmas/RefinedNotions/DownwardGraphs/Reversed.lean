/-
Ribbon graphs whose downward bands stand for their colours, with all their bands reversed.
-/
import Canon.CGP.SurgeryInvariant.DownwardGraph
import Canon.Lemmas.CGP.ReversedRibbons.Manifold

/-!
# Reversing the bands of a ribbon graph

When all bands of a ribbon graph are reversed and the colours are kept, downward bands become upward
ones.  So a ribbon graph whose downward bands stand for their colours becomes one whose upward bands
do, in the cube and in a manifold, and every ribbon graph of the second kind arises in this way.

## Main definitions

* `RefinedNotions.DownwardDiagram.reversed`: a closed graph in the cube with all its bands reversed.
* `RefinedNotions.DownwardDiagram.ofReversed`: the way back.
* `RefinedNotions.DownwardGraph.reversed`: a graph in a manifold with all its bands reversed.
* `RefinedNotions.DownwardGraph.ofReversed`: the way back.

## Main results

* `RefinedNotions.DownwardDiagram.figure_reversed`: the figure of the reversed graph.
* `RefinedNotions.DownwardGraph.reversed_ofReversed`: every graph in a manifold is a reversed one.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB CGP.ReversedRibbons
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The direction of a reversed band at a coupon. -/
theorem upward_reverseGraph {Γ : RibbonGraphB} {k : Fin Γ.coupons} {top : Bool} (below : Bool)
    {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs k top) :
    (reverseGraph Γ).upward b below = !Γ.upward b below := by
  have h : Γ.annular b.1 = false := Bool.eq_false_iff.2 fun h => Γ.annular_not_leg _ _ _ _ h hb
  change ((b.2 == (Γ.annular b.1 == Γ.dir b.1)) == below) = !((b.2 == Γ.dir b.1) == below)
  rw [h]
  cases b.2 <;> cases Γ.dir b.1 <;> cases below <;> rfl

/-- What the bands at a base of a coupon contribute after they are reversed. -/
theorem baseColour_reversed (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (k : Fin Γ.coupons)
    (top : Bool) : (reverseGraph Γ).baseColour col k top =
      tensorList ((Γ.legs k top).map (downwardColour Γ col !top)) := by
  refine congrArg tensorList (List.map_congr_left fun b hb => ?_)
  unfold legColour downwardColour
  rw [upward_reverseGraph (Γ := Γ) _ hb]
  cases Γ.upward b !top <;> rfl

/-- What the bands at a base of a coupon contribute after they are reversed, when the downward bands
of the reversed graph stand for their colours. -/
theorem tensorList_reversed (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (k : Fin Γ.coupons)
    (top : Bool) : tensorList ((Γ.legs k top).map (downwardColour (reverseGraph Γ) col !top)) =
      Γ.baseColour col k top := by
  refine congrArg tensorList (List.map_congr_left fun b hb => ?_)
  unfold legColour downwardColour
  rw [upward_reverseGraph (Γ := Γ) _ hb]
  cases Γ.upward b !top <;> rfl

/-- The colours of a graph on the graph with all its bands reversed. -/
def DownwardColouring.reversed {Γ : RibbonGraphB} (K : DownwardColouring C Γ) :
    (reverseGraph Γ).Colouring C where
  ribbon := K.ribbon
  coupon k := eqToHom (baseColour_reversed Γ K.ribbon k false) ≫ K.coupon k ≫
    eqToHom (baseColour_reversed Γ K.ribbon k true).symm

namespace DownwardDiagram

/-- A closed ribbon graph in the cube with all its bands reversed. -/
def reversed (Λ : DownwardDiagram C) : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  reverseWith Λ.shape Λ.colouring.reversed

/-- **The figure of a reversed graph.** The directions of its bands are opposite. -/
theorem figure_reversed (Λ : DownwardDiagram C) :
    Λ.reversed.figure = ((fun z => (z.1, -z.2.1, z.2.2)) '' Λ.figure.1, Λ.figure.2) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, _, flipParam_mem_Icc hs, a, ha, b, hb, _, rfl⟩,
      (strandPoint_reverseWith Λ.colouring.reversed r s a b c).symm⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨r, flipParam (Λ.shape.graph.annular r) s, flipParam_mem_Icc hs, a, ha, b, hb,
      c * outward (!Λ.shape.graph.annular r), Eq.trans ?_
        (strandPoint_reverseWith Λ.colouring.reversed r _ a b _).symm⟩
    rw [flipParam_flipParam, mul_assoc, outward_mul_self, mul_one]
    rfl
  · exact congrArg range (funext fun k => Prod.ext rfl (arrow_eqToHom_conj _ _ _))

/-- The closed ribbon graph in the cube that becomes the given one when all its bands are
reversed. -/
def ofReversed (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) : DownwardDiagram C where
  shape := reverseWith D ⟨fun _ => default, fun _ => default⟩
  colouring :=
    { ribbon := D.colouring.ribbon
      coupon k := eqToHom (tensorList_reversed D.graph D.colouring.ribbon k false) ≫
        D.colouring.coupon k ≫
          eqToHom (tensorList_reversed D.graph D.colouring.ribbon k true).symm }

/-- The figure of the graph with the bands reversed back. -/
theorem figure_ofReversed (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (ofReversed D).figure = ((fun z => (z.1, -z.2.1, z.2.2)) '' D.figure.1, D.figure.2) := by
  have h (r : Fin D.graph.ribbons) (s a b c : ℝ) :
      ((ofReversed D).shape.strand r s, (a * outward ((ofReversed D).shape.graph.dir r)) •
        deriv ((ofReversed D).shape.strand r) s, b • (ofReversed D).shape.framing r s +
          c • deriv ((ofReversed D).shape.strand r) s, (ofReversed D).colouring.ribbon r) =
      (D.strand r (flipParam (D.graph.annular r) s),
        -((a * outward (D.graph.dir r)) • deriv (D.strand r) (flipParam (D.graph.annular r) s)),
        b • D.framing r (flipParam (D.graph.annular r) s) + (c * outward (!D.graph.annular r)) •
          deriv (D.strand r) (flipParam (D.graph.annular r) s), D.colouring.ribbon r) :=
    congrArg (fun z => (z.1, z.2.1, z.2.2.1, D.colouring.ribbon r))
      (strandPoint_reverseWith (T := D) (K := Blank) ⟨fun _ => default, fun _ => default⟩ r s a b c)
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, _, flipParam_mem_Icc hs, a, ha, b, hb, _, rfl⟩, (h r s a b c).symm⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨r, flipParam (D.graph.annular r) s, flipParam_mem_Icc hs, a, ha, b, hb,
      c * outward (!D.graph.annular r), Eq.trans ?_ (h r _ a b _).symm⟩
    rw [flipParam_flipParam, mul_assoc, outward_mul_self, mul_one]
  · exact congrArg range (funext fun k => Prod.ext rfl (arrow_eqToHom_conj _ _ _))

/-- Every closed ribbon graph in the cube is a reversed one. -/
theorem figure_reversed_ofReversed (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (ofReversed D).reversed.figure = D.figure := by
  rw [figure_reversed, figure_ofReversed]
  refine Prod.ext ((image_image _ _ _).trans ?_) rfl
  simp only [neg_neg, Prod.mk.eta, image_id']

/-- A graph and the reversed graph have the same points. -/
theorem support_reversed (Λ : DownwardDiagram C) : Λ.reversed.support = Λ.shape.support :=
  congrArg₂ (· ∪ ·) (iUnion_congr fun r => image_strand_reverseWith Λ.colouring.reversed r) rfl

/-- The points of the graph with the bands reversed back. -/
theorem support_ofReversed (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (ofReversed D).shape.support = D.support :=
  congrArg₂ (· ∪ ·) (iUnion_congr fun r => image_strand_reverseWith (T := D) (D := Blank) _ r) rfl

end DownwardDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [IsManifold I ∞ M] [MonoidalCategory C] [RightRigidCategory C] in
/-- The image in a manifold of a figure with opposite directions. -/
theorem image_neg (ψ : ℝ × ℝ × ℝ → M) (F : Figure C) :
    Figure.image I ψ ((fun z => (z.1, -z.2.1, z.2.2)) '' F.1, F.2) =
      ((fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' (Figure.image I ψ F).1, (Figure.image I ψ F).2) := by
  refine Prod.ext ?_ rfl
  simp only [Figure.image, image_image]
  exact image_congr fun z _ => congrArg
    (fun τ => (⟨ψ z.1, τ, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : M, TangentSpace I x × TangentSpace I x × C))
    (ContinuousLinearMap.map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1) z.2.1)

namespace DownwardGraph

/-- A drawing with all its bands reversed. -/
def reversedDrawing (P : InManifold.Drawing Blank o) (K : DownwardColouring C P.diagram.graph) :
    InManifold.Drawing C o :=
  ⟨((DownwardDiagram.mk P.diagram K).reversed, P.nhd, P.chart), P.2.1,
    (DownwardDiagram.support_reversed _).trans_subset P.2.2.1, P.2.2.2⟩

/-- The figure of a drawing with all its bands reversed. -/
theorem figure_reversedDrawing (P : InManifold.Drawing Blank o)
    (K : DownwardColouring C P.diagram.graph) : (reversedDrawing P K).graph.figure =
      ((fun z => ⟨z.1, -z.2.1, z.2.2⟩) ''
        (Figure.image I P.chart (DownwardDiagram.mk P.diagram K).figure).1,
        (Figure.image I P.chart (DownwardDiagram.mk P.diagram K).figure).2) :=
  (congrArg (Figure.image I P.chart) (DownwardDiagram.figure_reversed _)).trans
    (image_neg P.chart _)

/-- A ribbon graph in a manifold with all its bands reversed. -/
@[simps carrier strands coupons]
def reversed (T : DownwardGraph C o) : InManifold C o where
  carrier := T.carrier
  strands := (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' T.strands
  coupons := T.coupons
  exists_drawing := by
    obtain ⟨h1, h2, h3⟩ | ⟨P, K, h1, h2⟩ := T.exists_drawing
    · exact Or.inl ⟨h1, by rw [h2, image_empty], h3⟩
    · exact Or.inr ⟨reversedDrawing P K,
        (congrArg (P.chart '' ·) (DownwardDiagram.support_reversed _)).trans h1,
        (figure_reversedDrawing P K).trans (by rw [h2])⟩

/-- A graph with bands has a drawing, and the reversed drawing is one of the reversed graph. -/
theorem exists_graph_eq (T : DownwardGraph C o) (h : T.strands.Nonempty) :
    ∃ (P : InManifold.Drawing Blank o) (K : DownwardColouring C P.diagram.graph),
      P.graph = T.shape ∧ (reversedDrawing P K).graph = T.reversed := by
  obtain ⟨-, h2, -⟩ | ⟨P, K, -, h2⟩ := T.exists_drawing
  · exact absurd h2 h.ne_empty
  · exact ⟨P, K, InManifold.ext_figure (((DownwardDiagram.mk P.diagram K).image_figure_shape
      P.chart).trans (by rw [h2]; rfl)),
      InManifold.ext_figure ((figure_reversedDrawing P K).trans (by rw [h2]; rfl))⟩

/-- The ribbon graph in a manifold that becomes the given one when all its bands are reversed. -/
@[simps carrier strands coupons]
def ofReversed (T : InManifold C o) : DownwardGraph C o where
  carrier := T.carrier
  strands := (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' T.strands
  coupons := T.coupons
  exists_drawing := by
    obtain ⟨h1, h2, h3⟩ | ⟨P, h1, h2⟩ := T.exists_drawing
    · exact Or.inl ⟨h1, by rw [h2, image_empty], h3⟩
    · have h := DownwardDiagram.support_ofReversed P.diagram
      refine Or.inr ⟨⟨((DownwardDiagram.ofReversed P.diagram).shape, P.nhd, P.chart), P.2.1,
        h.trans_subset P.2.2.1, P.2.2.2⟩, (DownwardDiagram.ofReversed P.diagram).colouring,
        (congrArg (P.chart '' ·) h).trans h1, ?_⟩
      exact (congrArg (Figure.image I P.chart) (DownwardDiagram.figure_ofReversed _)).trans
        ((image_neg P.chart _).trans (by rw [h2]))

/-- **Every ribbon graph in a manifold is a reversed one.** -/
theorem reversed_ofReversed (T : InManifold C o) : (ofReversed T).reversed = T := by
  refine InManifold.ext_figure (Prod.ext ((image_image _ _ _).trans ?_) rfl)
  simp only [neg_neg, Prod.mk.eta, Sigma.eta, image_id']
  rfl

/-- A ribbon graph in a manifold with its bands reversed twice. -/
theorem ofReversed_reversed (T : DownwardGraph C o) : ofReversed T.reversed = T := by
  obtain ⟨X, S, K, h⟩ := T
  simp only [ofReversed, reversed, image_image, neg_neg, Prod.mk.eta, Sigma.eta]
  congr 1
  exact image_id' S

end DownwardGraph

end RefinedNotions
