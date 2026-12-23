/-
Expressions that present deformable closed ribbon diagrams are related by the moves.
-/
import Canon.Lemmas.RibbonDiagram.FreeValueLift
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence
import Canon.RibbonGraph.Deformation

/-!
# Deformable diagrams are presented by isotopic expressions

Let `C` be a ribbon category.  If two closed expressions in elementary graphs draw closed ribbon
diagrams that can be deformed into each other, then the moves of `RibbonDiagramB.IsotopicB` relate
the two expressions (`RibbonDiagramB.isotopicB_of_isDeformableTo`).  So the moves present the
isotopy of closed coloured ribbon graphs in the cube, and every invariant of the moves is an
invariant of the graphs.

The proof colours a diagram by the ribbon category of graphs modulo the moves, made preadditive:
the value of diagrams in that category is invariant under deformations, and on a drawing it is the
class of the expression.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonDiagramB

attribute [local instance] Row.rightRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The signed colours on a base of a coupon, in the order of attachment. -/
def legEnds (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) (top : Bool) :
    List (C × Bool) :=
  (Γ.legs c top).map fun b => (col b.1, Γ.upward b !top)

/-- The object of a base of a coupon is the object of the row of its signed colours. -/
theorem baseColour_eq_obj (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)
    (top : Bool) : Γ.baseColour col c top = obj (listRow (legEnds Γ col c top)) := by
  rw [obj_listRow, RibbonGraphB.baseColour, legEnds, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  simp only [RibbonGraphB.legColour, Function.comp_apply]
  cases Γ.upward b !top <;> rfl

/-- The object of a base of a coupon with lifted colours is the row of its signed colours. -/
theorem baseColour_liftColour (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)
    (top : Bool) : Γ.baseColour (fun r => liftColour (col r)) c top =
      (⟨(listRow (legEnds Γ col c top) : Row C)⟩ : GraphAb C) := by
  rw [baseColour_eq_obj, ← obj_liftRow, liftRow_listRow]
  refine congrArg (fun l => obj (listRow l)) ?_
  simp only [legEnds, List.map_map]
  rfl

/-- The colour of a coupon with its colour and its legs lifted: the class of the coupon. -/
abbrev freeCoupon {l m : List (C × Bool)} (f : obj (listRow l) ⟶ obj (listRow m)) :
    (⟨(listRow l : Row C)⟩ : GraphAb C) ⟶ ⟨(listRow m : Row C)⟩ :=
  classHom (RibbonDiagramB.coupon (listRow l) (listRow m) f)

/-- Coupons with the same legs and the same colour have the same class. -/
theorem arrow_freeCoupon_congr {l l' m m' : List (C × Bool)}
    {f : obj (listRow l) ⟶ obj (listRow m)} {f' : obj (listRow l') ⟶ obj (listRow m')}
    (hl : l = l') (hm : m = m') (h : Arrow.mk f = Arrow.mk f') :
    Arrow.mk (freeCoupon f) = Arrow.mk (freeCoupon f') := by
  subst hl hm
  rw [Arrow.mk_injective _ _ h]

/-- A colouring with the colours and the coupons lifted. -/
def liftColouring (Γ : RibbonGraphB) (K : Γ.Colouring C) : Γ.Colouring (GraphAb C) where
  ribbon r := liftColour (K.ribbon r)
  coupon c := eqToHom (baseColour_liftColour Γ K.ribbon c false) ≫
    freeCoupon (eqToHom (baseColour_eq_obj Γ K.ribbon c false).symm ≫ K.coupon c ≫
      eqToHom (baseColour_eq_obj Γ K.ribbon c true)) ≫
    eqToHom (baseColour_liftColour Γ K.ribbon c true).symm

/-- A closed diagram has no free base. -/
theorem not_isFree_of_closed (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (b : Fin D.graph.ribbons × Bool) : ¬ D.graph.IsFree b := fun hb => by
  obtain ⟨top, a, ha, -⟩ := D.free_end b hb
  cases top <;> simp [Boundary.empty] at ha

/-- A closed diagram coloured by other colours and coupons of another category. -/
def withColouring {C' : Type*} [Category C'] [MonoidalCategory C'] [RightRigidCategory C']
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (K : D.graph.Colouring C') :
    Diagram (Boundary.empty : Boundary C') Boundary.empty where
  graph := D.graph
  colouring := K
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered top a ha := by cases top <;> simp [Boundary.empty] at ha
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := absurd hb (not_isFree_of_closed D b)

/-- A closed diagram with its colours and coupons lifted. -/
abbrev liftDiagram (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    Diagram (Boundary.empty : Boundary (GraphAb C)) Boundary.empty :=
  withColouring D (liftColouring D.graph D.colouring)

/-- The coupon of the lifted diagram is the lift of the coupon. -/
theorem isLiftArrow_coupon (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (c : Fin D.graph.coupons) :
    IsLiftArrow (Arrow.mk (D.colouring.coupon c))
      (Arrow.mk ((liftColouring D.graph D.colouring).coupon c)) :=
  ⟨_, _, _, (arrow_eqToHom_conj _ _ _).symm, arrow_eqToHom_conj _ _ _⟩

/-- The figure of the lifted diagram lifts the figure. -/
theorem isLiftFigure_liftDiagram (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    IsLiftFigure D.figure (liftDiagram D).figure := by
  refine ⟨?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, isLiftArrow_coupon D c⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, isLiftArrow_coupon D c⟩

/-- Diagrams with one figure have lifts with one figure. -/
theorem figure_liftDiagram_congr {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h : D.figure = D'.figure) : (liftDiagram D).figure = (liftDiagram D').figure := by
  refine Prod.ext ?_ ?_
  · rw [(isLiftFigure_liftDiagram D).1, (isLiftFigure_liftDiagram D').1, h]
  have key : ∀ {W X : Diagram (Boundary.empty : Boundary C) Boundary.empty},
      W.figure = X.figure → (liftDiagram W).figure.2 ⊆ (liftDiagram X).figure.2 := by
    rintro W X h _ ⟨c, rfl⟩
    refine ⟨Diagram.couponEquiv h c, Prod.ext (funext fun q => ?_) ?_⟩
    · exact Diagram.plaque_couponEquiv h c q.2
    · refine (arrow_eqToHom_conj _ _ _).trans (Eq.trans ?_ (arrow_eqToHom_conj _ _ _).symm)
      have hl : ∀ top, legEnds X.graph X.colouring.ribbon (Diagram.couponEquiv h c) top =
          legEnds W.graph W.colouring.ribbon c top := by
        intro top
        unfold legEnds
        rw [Diagram.legs_couponEquiv h c top, List.map_map]
        refine List.map_congr_left fun b hb => Prod.ext ?_ ?_
        · exact Diagram.ribbon_ribbonEquiv h b.1
        · exact Diagram.upward_baseMap h (W.annular_eq_false_of_mem_legs hb) _
      refine arrow_freeCoupon_congr (hl false) (hl true) ?_
      exact (arrow_eqToHom_conj _ _ _).trans ((Diagram.arrow_couponEquiv h c).trans
        (arrow_eqToHom_conj _ _ _).symm)
  exact (key h).antisymm (key h.symm)

/-- The data of a diagram with its colours and coupons lifted. -/
def liftData (x : Σ Γ : RibbonGraphB, Γ.Colouring C ×
    (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) :
    Σ Γ : RibbonGraphB, Γ.Colouring (GraphAb C) ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) :=
  ⟨x.1, liftColouring x.1 x.2.1, x.2.2⟩

/-- A deformation step lifts. -/
theorem isDeformationStep_liftDiagram
    {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : D.IsDeformationStep D') :
    (liftDiagram D).IsDeformationStep (liftDiagram D') := by
  obtain ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := h
  refine ⟨γ, ν, κ, hγ, hν, hκ, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨S, hSt⟩ := hS t ht
    exact ⟨liftDiagram S, congrArg liftData hSt⟩
  · exact congrArg liftData h0
  · exact congrArg liftData h1

/-- Deformations lift. -/
theorem isDeformableTo_liftDiagram
    {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : D.IsDeformableTo D') :
    (liftDiagram D).IsDeformableTo (liftDiagram D') := by
  induction h with
  | rel x y h =>
    rcases h with h | h
    · exact Relation.EqvGen.rel _ _ (Or.inl (figure_liftDiagram_congr h))
    · exact Relation.EqvGen.rel _ _ (Or.inr (isDeformationStep_liftDiagram h))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The lifted drawing of an expression is the drawing of the lifted expression. -/
theorem figure_liftDiagram_eq (hθ : TensorCat.IsRibbon θ)
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hD : D.figure = E.figure) :
    (liftDiagram D).figure = (liftExpr E).figure := by
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Diagram (Boundary.empty : Boundary (GraphAb C)) Boundary.empty,
      D₁.figure = (liftExpr E).figure := isDrawn (liftExpr E)
  have hE := isLiftFigure_figure E
  -- the colours of `D₁` are lifted colours
  have hcol : ∀ r, ∃ X : C, D₁.colouring.ribbon r = liftColour X := by
    intro r
    have hz : (D₁.strand r 0, (1 * outward (D₁.graph.dir r)) • deriv (D₁.strand r) 0,
        (1 : ℝ) • D₁.framing r 0 + (0 : ℝ) • deriv (D₁.strand r) 0, D₁.colouring.ribbon r) ∈
        (liftExpr E).figure.1 :=
      hD₁ ▸ ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hE.1] at hz
    obtain ⟨y, -, e⟩ := hz
    exact ⟨y.2.2.2, (congrArg (fun z => z.2.2.2) e).symm⟩
  choose col hcol using hcol
  have hcol' : D₁.colouring.ribbon = fun r => liftColour (col r) := funext hcol
  -- the coupons of `D₁` are lifted coupons
  have hc : ∀ c, ∃ f : obj (listRow (legEnds D₁.graph col c false)) ⟶
      obj (listRow (legEnds D₁.graph col c true)),
      Arrow.mk (D₁.colouring.coupon c) = Arrow.mk (freeCoupon f) := by
    intro c
    have hw : (unitSquare.domRestrict (D₁.plaque c), Arrow.mk (D₁.colouring.coupon c)) ∈
        (liftExpr E).figure.2 := hD₁ ▸ ⟨c, rfl⟩
    obtain ⟨a, -, l, m, f, -, hb⟩ := hE.2.1 _ hw
    have hbase : ∀ top, D₁.graph.baseColour D₁.colouring.ribbon c top =
        (⟨(listRow (legEnds D₁.graph col c top) : Row C)⟩ : GraphAb C) := fun top => by
      rw [hcol', baseColour_liftColour]
    obtain rfl : l = legEnds D₁.graph col c false := by
      have e : listRow (legEnds D₁.graph col c false) = listRow l :=
        congrArg FreeAb.obj ((hbase false).symm.trans
          (congrArg (fun φ : Arrow (GraphAb C) => φ.left) hb))
      rw [← ends_listRow l, ← e, ends_listRow]
    obtain rfl : m = legEnds D₁.graph col c true := by
      have e : listRow (legEnds D₁.graph col c true) = listRow m :=
        congrArg FreeAb.obj ((hbase true).symm.trans
          (congrArg (fun φ : Arrow (GraphAb C) => φ.right) hb))
      rw [← ends_listRow m, ← e, ends_listRow]
    exact ⟨f, hb⟩
  choose f hf using hc
  let D₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty := withColouring D₁
    ⟨col, fun c => eqToHom (baseColour_eq_obj _ col c false) ≫ f c ≫
      eqToHom (baseColour_eq_obj _ col c true).symm⟩
  have h₀ : (liftDiagram D₀).figure = (liftExpr E).figure := by
    rw [← hD₁]
    refine Prod.ext ?_ (congrArg range (funext fun c => Prod.ext rfl ?_))
    · show (liftDiagram D₀).strandFigure = D₁.strandFigure
      simp only [Diagram.strandFigure, hcol]
      rfl
    · refine (arrow_eqToHom_conj _ _ _).trans (Eq.trans ?_ (hf c).symm)
      exact arrow_freeCoupon_congr rfl rfl
        ((arrow_eqToHom_conj _ _ _).trans (arrow_eqToHom_conj _ _ _))
  refine (figure_liftDiagram_congr (hD.trans ?_)).trans h₀
  exact (((h₀ ▸ isLiftFigure_liftDiagram D₀ : IsLiftFigure D₀.figure _)).eq_of_lift hθ hE).symm

/-- **Expressions that present deformable closed diagrams are related by the moves.**  In a
ribbon category, if the closed expressions `E` and `E'` draw closed ribbon diagrams that can be
deformed into each other through ribbon diagrams, then `E` and `E'` are isotopic in the sense of
the moves `RibbonDiagramB.IsotopicB`. -/
theorem isotopicB_of_isDeformableTo (hθ : TensorCat.IsRibbon θ)
    {E E' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.figure = E.figure) (hD' : D'.figure = E'.figure) (h : D.IsDeformableTo D') :
    IsotopicB E E' := by
  have hA : (Boundary.empty : Boundary (GraphAb C)).IsCentred := Boundary.isCentred_empty
  have hv := (isDeformableTo_liftDiagram h).presentedVal_eq
    (isRibbon_graphTwist (C := C)) hA hA
  have e := hasValue_presentedVal (isRibbon_graphTwist (C := C)) (liftExpr E) (liftDiagram D)
    (figure_liftDiagram_eq hθ hD)
  have e' := hasValue_presentedVal (isRibbon_graphTwist (C := C)) (liftExpr E') (liftDiagram D')
    (figure_liftDiagram_eq hθ hD')
  have hev : eval (graphTwist (C := C)) (liftExpr E) = eval graphTwist (liftExpr E') :=
    (cancel_mono (rowEval _).inv).1 ((cancel_epi (rowEval _).hom).1 (e.symm.trans (hv.trans e')))
  have hc : Arrow.mk (classHom E) = Arrow.mk (classHom E') := by
    rw [← arrow_eval_liftExpr, ← arrow_eval_liftExpr, hev]
  exact Row.isotopic (FreeAb.single_injective (Arrow.mk_injective _ _ hc))

end RibbonDiagramB

end
