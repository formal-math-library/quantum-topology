/-
A strand encircled by a closed ribbon, and by a surgery ribbon.
-/
import Canon.SurgeredRibbon.Labelled
import Canon.RibbonDiagram.Figure
import Canon.ModifiedTrace
import Canon.Lemmas.SurgeredRibbon.Recolour
import Canon.Lemmas.RibbonDiagram.EmptyFigure
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.Horizontal

/-!
# A strand encircled by a surgery ribbon

The open Hopf link is a strand encircled by a closed ribbon.  Its expression in elementary
graphs is written for any rows in the place of the strand and of the closed ribbon, so that the
strand alone and the closed ribbon alone are drawn by expressions too, and the figure of the
open Hopf link is the union of their figures.  The strand is then the graph and the closed
ribbon the surgery ribbon of a ribbon diagram with surgery ribbons, and the labelled ribbon
graph for a label `a` is drawn by the open Hopf link of the colour of the strand and `a`.

## Main definitions

* `RibbonDiagramB.encircled`: a row encircled by a closed ribbon, in elementary graphs.
* `RibbonDiagramB.encircledStrand`, `RibbonDiagramB.encircledAxis`,
  `RibbonDiagramB.encirclingLoop`: the open Hopf link, its strand and its closed ribbon.

## Main results

* `RibbonDiagramB.figure_encircledStrand`: the figure of the open Hopf link.
* `RibbonDiagramB.eval_encircledStrand`: its image under the functor of Reshetikhin and Turaev.
* `RibbonGraphB.ESRG.Rep.exists_encircled`: the strand encircled by a surgery ribbon.
* `RibbonGraphB.ESRG.Rep.exists_labelling_encircled`: its labelled ribbon graphs.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe w v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The vertical ribbons over the boundary without points form the empty figure. -/
theorem Boundary.cylinder_empty : (Boundary.empty : Boundary C).cylinder = ⊥ :=
  (Boundary.cylinder_eq_bot_iff _).2 Boundary.empty_pts

/-- The image of the empty figure under a map of space is empty. -/
theorem Figure.map_bot (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Figure.map h (⊥ : Figure C) = ⊥ :=
  (Figure.map_eq_bot_iff h _).2 rfl

end RibbonGraphB

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row `X` encircled by a closed ribbon, in elementary graphs: `cu` creates the rows `Y`
and `Y'` on the right of `X`; the row `X` crosses in front of `Y`, which crosses back in front
of it; then `tw` acts on `Y`, the row `Y` crosses in front of `Y'`, and `ca` closes the two
rows.  For a cup, a full twist and a cap of one colour, `Y` and `Y'` are the two strands of a
closed ribbon around `X`. -/
def encircled (X Y Y' : FreeMonoidalCategory (C × Bool))
    (cu : RibbonDiagramB C FreeMonoidalCategory.unit (Y.tensor Y')) (tw : RibbonDiagramB C Y Y)
    (ca : RibbonDiagramB C (Y'.tensor Y) FreeMonoidalCategory.unit) : RibbonDiagramB C X X :=
  (struct (ρ_ X).inv).comp
    (((id X).tensor cu).comp
      ((struct (α_ X Y Y').inv).comp
        ((((crossing X Y).comp (crossing Y X)).tensor (id Y')).comp
          ((struct (α_ X Y Y').hom).comp
            (((id X).tensor ((tw.tensor (id Y')).comp ((crossing Y Y').comp ca))).comp
              (struct (ρ_ X).hom))))))

/-- A strand coloured `V`, directed upwards, encircled by a closed ribbon coloured `W`: the
open Hopf link. -/
def encircledStrand (V W : C) :
    RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)) :=
  encircled (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true))
    (FreeMonoidalCategory.of (W, false)) (cup W) (twist _) (cap W)

/-- The strand of the open Hopf link alone, coloured `V`: the expression of the open Hopf link
with empty rows in the place of the closed ribbon. -/
def encircledAxis (V : C) :
    RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)) :=
  encircled (FreeMonoidalCategory.of (V, true)) FreeMonoidalCategory.unit
    FreeMonoidalCategory.unit (struct (λ_ FreeMonoidalCategory.unit).inv)
    (id FreeMonoidalCategory.unit) (struct (λ_ FreeMonoidalCategory.unit).hom)

/-- The closed ribbon of the open Hopf link alone, coloured `W`: the expression of the open
Hopf link with the empty row in the place of the strand. -/
def encirclingLoop (W : C) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  encircled FreeMonoidalCategory.unit (FreeMonoidalCategory.of (W, true))
    (FreeMonoidalCategory.of (W, false)) (cup W) (twist _) (cap W)

/-- The figure of the open Hopf link is the union of the figures of its strand and of its
closed ribbon. -/
theorem figure_encircledStrand (V W : C) :
    (encircledStrand V W).figure = (encircledAxis V).figure ⊔ (encirclingLoop W).figure := by
  simp only [encircledStrand, encircledAxis, encirclingLoop, encircled, figure, boundary,
    ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit, places, ends,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, iSup_false, iSup_bot,
    Boundary.braidFigure, Boundary.tubeFigure, Boundary.cylinder_empty, Figure.map_bot,
    bot_sup_eq, sup_bot_eq,
    Figure.map_sup]
  ac_rfl

/-- The figure of the closed ribbon of the open Hopf link, as a union of images of arcs and of
vertical ribbons. -/
theorem figure_encirclingLoop (W : C) :
    (encirclingLoop W).figure =
      Figure.map (squeeze true)
        (Figure.map (squeeze false)
            (Figure.map (Block.tube fun _ => Block.rHalf)
              (arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) W)) ⊔
          Figure.map (squeeze true)
            (Figure.map (squeeze false)
                ((point (W, true)).tubeFigure
                    ((Block.rHalf.comp (Block.lHalf.comp Block.one)).slide
                      (Block.lHalf.comp (Block.rHalf.comp Block.one))) ⊔
                  (point (W, false)).tubeFigure
                    ((Block.rHalf.comp (Block.rHalf.comp Block.one)).slide
                      (Block.rHalf.comp Block.one))) ⊔
              Figure.map (squeeze true)
                (Figure.map (squeeze false)
                    (Figure.map (Block.tube fun _ => Block.lHalf)
                        (Figure.map (squeeze false)
                            ((point (W, true)).tubeFigure
                              (Block.back.cross Block.rHalf Block.lHalf)) ⊔
                          Figure.map (squeeze true)
                            ((point (W, true)).tubeFigure
                              (Block.front.cross Block.lHalf Block.rHalf))) ⊔
                      Figure.map (Block.tube fun _ => Block.rHalf) (point (W, false)).cylinder) ⊔
                  Figure.map (squeeze true)
                    (Figure.map (squeeze false)
                        ((point (W, true)).tubeFigure
                            ((Block.lHalf.comp (Block.rHalf.comp Block.one)).slide
                              (Block.rHalf.comp (Block.lHalf.comp Block.one))) ⊔
                          (point (W, false)).tubeFigure
                            ((Block.rHalf.comp Block.one).slide
                              (Block.rHalf.comp (Block.rHalf.comp Block.one)))) ⊔
                      Figure.map (squeeze true)
                        (Figure.map (squeeze false)
                          (Figure.map (Block.tube fun _ => Block.rHalf)
                            (Figure.map (squeeze false)
                                (Figure.map (Block.tube fun _ => Block.lHalf)
                                    ((point (W, true)).tubeFigure Block.fullTurn) ⊔
                                  Figure.map (Block.tube fun _ => Block.rHalf)
                                    (point (W, false)).cylinder) ⊔
                              Figure.map (squeeze true)
                                (Figure.map (squeeze false)
                                    ((point (W, true)).tubeFigure
                                        (Block.front.cross Block.lHalf Block.rHalf) ⊔
                                      (point (W, false)).tubeFigure
                                        (Block.back.cross Block.rHalf Block.lHalf)) ⊔
                                  Figure.map (squeeze true)
                                    (arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward true)
                                      W))))))))) := by
  simp only [encirclingLoop, encircled, figure, boundary,
    ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit, places, ends,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, iSup_false, iSup_bot,
    Boundary.braidFigure, Boundary.cylinder_empty,
    (Boundary.tubeFigure_eq_bot_iff (Boundary.empty : Boundary C) _).2 Boundary.empty_pts,
    Figure.map_bot, bot_sup_eq, sup_bot_eq,
    arcsFigure_point]

/-- The closed ribbon of the open Hopf link has no coupon. -/
theorem figure_encirclingLoop_snd (W : C) : (encirclingLoop W).figure.2 = ∅ := by
  rw [figure_encirclingLoop]
  simp [Figure.map, Boundary.tubeFigure_snd, Boundary.cylinder, arcFigure]

/-- The closed ribbons of the open Hopf link for two colours differ only by the colour. -/
theorem paint_figure_encirclingLoop (U W : C) :
    (encirclingLoop U).figure = Figure.paint U (encirclingLoop W).figure := by
  rw [figure_encirclingLoop, figure_encirclingLoop]
  simp only [Figure.paint_sup, Figure.paint_map, Boundary.tubeFigure, paint_cylinder_point,
    paint_arcFigure]

/-- The figure of the closed ribbon of the open Hopf link has a point: the lowest point of the
cup. -/
theorem figure_encirclingLoop_fst_nonempty (W : C) : (encirclingLoop W).figure.1.Nonempty := by
  rw [figure_encirclingLoop]
  have h : (arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) W).1.Nonempty :=
    ⟨_, ⟨1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩⟩
  exact (((h.image _).image _).mono subset_union_left).image _

/-- The points of the strand of the open Hopf link have the colour of the strand. -/
theorem paint_figure_encircledAxis (V : C) :
    Figure.paint V (encircledAxis V).figure = (encircledAxis V).figure := by
  simp only [encircledAxis, encircled, figure, boundary,
    ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit, places, ends,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false, iSup_iSup_eq_left, iSup_false, iSup_bot,
    Boundary.braidFigure, Boundary.tubeFigure, Boundary.cylinder_empty, Figure.map_bot,
    bot_sup_eq, sup_bot_eq,
    Figure.paint_sup, Figure.paint_map, paint_cylinder_point]

/-- The only points of the closed ribbon of the open Hopf link with a horizontal tangent are
the lowest point of its cup and the highest point of its cap. -/
theorem horizontal_figure_encirclingLoop (W : C) :
    Figure.horizontal (encirclingLoop W).figure ⊆
      {squeeze true (squeeze false (Block.tube (fun _ => Block.rHalf)
          (arc true 0 (1 / 2, 1 / 2) (1 / 2)))),
        squeeze true (squeeze true (squeeze true (squeeze true (squeeze true (squeeze false
          (Block.tube (fun _ => Block.rHalf) (squeeze true (squeeze true
            (arc false 0 (1 / 2, 1 / 2) (1 / 2)))))))))) } := by
  rw [figure_encirclingLoop]
  simp only [Figure.horizontal_sup, Figure.horizontal_map_squeeze,
    Figure.horizontal_map_tube_const, Boundary.horizontal_cylinder,
    Boundary.horizontal_tubeFigure _ Block.contDiff_fullTurn,
    Boundary.horizontal_tubeFigure _ (contDiff_cross _ _ _),
    Boundary.horizontal_tubeFigure _ (Block.contDiff_slide _ _), image_empty, union_empty,
    empty_union]
  have ho : -outward true ≠ 0 := by simp [outward]
  rintro p ⟨x, hx | hx, rfl⟩
  · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hx
    rw [horizontal_arcFigure _ _ _ _ ho _ hq]
    exact Or.inl rfl
  · obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ :=
      hx
    rw [horizontal_arcFigure _ _ _ _ ho _ hq]
    exact Or.inr rfl

/-- A ribbon diagram of the cube with the figure of the closed ribbon of the open Hopf link has
at most one ribbon. -/
theorem subsingleton_ribbons_of_figure_eq_encirclingLoop (W : C)
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hΛ : Λ.figure = (encirclingLoop W).figure) : Subsingleton (Fin Λ.graph.ribbons) :=
  Λ.subsingleton_ribbons_of_horizontal (by rw [hΛ]; exact figure_encirclingLoop_snd W) _ _
    (by rw [hΛ]; exact horizontal_figure_encirclingLoop W)

/-- A ribbon diagram of the cube with the figure of the closed ribbon of the open Hopf link has
a ribbon. -/
theorem nonempty_ribbons_of_figure_eq_encirclingLoop {A B : Boundary C} (W : C)
    (Λ : Diagram A B) (hΛ : Λ.figure = (encirclingLoop W).figure) :
    Nonempty (Fin Λ.graph.ribbons) := by
  obtain ⟨z, hz⟩ := figure_encirclingLoop_fst_nonempty W
  rw [← hΛ] at hz
  obtain ⟨ρ, -⟩ := hz
  exact ⟨ρ⟩

/-- The strand of the open Hopf link has no coupon. -/
theorem figure_encircledAxis_snd (V : C) : (encircledAxis V).figure.2 = ∅ := by
  simp only [encircledAxis, encircled, figure, boundary,
    ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit, places, ends,
    List.map_cons, List.map_nil, List.append_nil,
    List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false, iSup_iSup_eq_left, iSup_false, iSup_bot,
    Boundary.braidFigure, Boundary.cylinder_empty,
    (Boundary.tubeFigure_eq_bot_iff (Boundary.empty : Boundary C) _).2 Boundary.empty_pts,
    Figure.map_bot, bot_sup_eq, sup_bot_eq]
  simp [Figure.map, Boundary.tubeFigure_snd, Boundary.cylinder]

/-- The open Hopf link is drawn by a ribbon diagram of the cube. -/
theorem isDrawn_encircledStrand (V W : C) : (encircledStrand V W).IsDrawn :=
  isDrawn_of_couponsDrawn _ (by simp only [encircledStrand, encircled, CouponsDrawn, and_self])

/-- The Hopf link coloured `V` and `W` is drawn by a closed ribbon diagram of the cube, with a
ribbon of each of the two colours. -/
theorem exists_ribbons_closure_encircledStrand (V W : C) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin 2 → Fin Λ.graph.ribbons), Λ.figure = (encircledStrand V W).closure.figure ∧
        Λ.colouring.ribbon (κ 0) = V ∧ Λ.colouring.ribbon (κ 1) = W := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      Λ.figure = (encircledStrand V W).closure.figure := (isDrawn_encircledStrand V W).closure
  have h : ∀ U ∈ strandColours (encircledStrand V W).closure,
      ∃ ρ, Λ.colouring.ribbon ρ = U := fun U hU => by
    have hm : U ∈ range Λ.colouring.ribbon := by
      rw [Λ.range_colouring_ribbon, hΛ]
      exact strandColours_subset_colours_figure _ hU
    exact hm
  obtain ⟨ρ, hρ⟩ := h V (mem_strandColours_closure _)
  obtain ⟨σ, hσ⟩ := h W (by
    simp only [closure, encircledStrand, encircled, strandColours, mem_union, mem_singleton_iff,
      true_or, or_true])
  exact ⟨Λ, ![ρ, σ], hΛ, hρ, hσ⟩

/-- The strand of the open Hopf link is drawn by a ribbon diagram of the cube. -/
theorem isDrawn_encircledAxis (V : C) : (encircledAxis V).IsDrawn :=
  isDrawn_of_couponsDrawn _ (by simp only [encircledAxis, encircled, CouponsDrawn, and_self])

/-- The closed ribbon of the open Hopf link is drawn by a ribbon diagram of the cube. -/
theorem isDrawn_encirclingLoop (W : C) : (encirclingLoop W).IsDrawn :=
  isDrawn_of_couponsDrawn _ (by simp only [encirclingLoop, encircled, CouponsDrawn, and_self])

variable [BraidedCategory C]

/-- The image of the open Hopf link under the functor of Reshetikhin and Turaev is the right
partial trace over `W` of the double braiding of `V` and `W`. -/
theorem eval_encircledStrand (θ : 𝟭 C ≅ 𝟭 C) (V W : C) :
    eval θ (encircledStrand V W) =
      ModifiedTrace.rightPartialTrace θ W ((β_ V W).hom ≫ (β_ W V).hom) := by
  simp only [encircledStrand, encircled, eval_comp, eval_tensor, eval_struct, eval_id, eval_cup,
    eval_cap, eval_crossing, eval_twist, ModifiedTrace.rightPartialTrace,
    ModifiedTrace.twistedEvaluation, project_map_associator_hom, project_map_associator_inv,
    project_map_rightUnitor_hom, project_map_rightUnitor_inv, id_tensorHom, tensorHom_id]
  erw [id_tensorHom]
  rfl

end RibbonDiagramB

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {P L : Set C}

open RibbonDiagramB

/-- A diagram whose figure is the figure of another diagram, recoloured, has the same points. -/
theorem Diagram.support_eq_of_figure_eq_paint {A B A' B' : Boundary C} (D : Diagram A B)
    (D' : Diagram A' B') (U : C) (h : D'.figure = Figure.paint U D.figure) :
    D'.support = D.support := by
  rw [D'.support_eq_image_figure, D.support_eq_image_figure, h]
  congr 1
  ext p
  constructor
  · rintro ⟨z, ⟨X, hX, -⟩, rfl⟩
    exact ⟨_, hX, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z.1, z.2.1, z.2.2.1, U), ⟨z.2.2.2, hz, rfl⟩, rfl⟩

namespace ESRG.Rep

/-- The strand and the closed ribbon of the open Hopf link do not meet: a ribbon diagram with
the figure of the strand, coloured `V`, and a ribbon diagram with the figure of the closed
ribbon, of another colour `W`, have no point in common. -/
theorem disjoint_support_encircled {V W : C} (hVW : W ≠ V)
    (G : Diagram (boundary (FreeMonoidalCategory.of (V, true)))
      (boundary (FreeMonoidalCategory.of (V, true))))
    (hG : G.figure = (encircledAxis V).figure)
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hΛ : Λ.figure = (encirclingLoop W).figure) : Disjoint G.support Λ.support := by
  obtain ⟨E, hE⟩ := isDrawn_encircledStrand V W
  rw [figure_encircledStrand] at hE
  have hG2 : G.figure.2 = ∅ := by rw [hG]; exact figure_encircledAxis_snd V
  have hΛ2 : Λ.figure.2 = ∅ := by rw [hΛ]; exact figure_encirclingLoop_snd W
  refine disjoint_left.2 fun p hp hp' => ?_
  rw [G.support_eq_image_figure, hG2] at hp
  rw [Λ.support_eq_image_figure, hΛ2] at hp'
  simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty] at hp hp'
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨z', hz', e⟩ := hp'
  have c1 : z.2.2.2 = V := by
    rw [hG, ← paint_figure_encircledAxis] at hz
    obtain ⟨X, -, h⟩ := hz
    exact h
  have c2 : z'.2.2.2 = W := by
    rw [hΛ, paint_figure_encirclingLoop W W] at hz'
    obtain ⟨X, -, h⟩ := hz'
    exact h
  have m1 : z ∈ E.figure.1 := by
    rw [hE, ← hG]
    exact Or.inl hz
  have m2 : z' ∈ E.figure.1 := by
    rw [hE, ← hΛ]
    exact Or.inr hz'
  obtain ⟨r, s, hs, e1, k1⟩ := E.exists_strand_colour_of_mem_figure m1
  obtain ⟨r', s', hs', e2, k2⟩ := E.exists_strand_colour_of_mem_figure m2
  have e' : z'.1 = z.1 := e
  have hr := (E.strand_injective r r' s s' hs hs' (by rw [← e1, ← e2, e'])).1
  exact hVW (by rw [← c2, k2, ← hr, ← k1, c1])

/-- A strand encircled by a surgery ribbon. For two different colours `V` and `W` there are a
ribbon diagram `Λ` with the figure of the closed ribbon of the open Hopf link, coloured `W`,
and a ribbon diagram with surgery ribbons whose graph is the strand of the open Hopf link,
coloured `V`, and whose surgery ribbon is the ribbon of `Λ`, stripped of its colour and
direction. -/
theorem exists_encircled {V W : C} (hVW : W ≠ V) {P : Set C} (hV : V ∈ P) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (R : ESRG.Rep P (boundary (FreeMonoidalCategory.of (V, true)))
        (boundary (FreeMonoidalCategory.of (V, true)))),
      Λ.figure = (encirclingLoop W).figure ∧ R.graph.figure = (encircledAxis V).figure ∧
      R.ribbons = Λ.figure.bands ∧ R.graph.IsSurgeryLink R.ribbons Λ := by
  obtain ⟨G, hG⟩ := isDrawn_encircledAxis V
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      Λ.figure = (encirclingLoop W).figure := isDrawn_encirclingLoop W
  have hlink : G.IsSurgeryLink Λ.figure.bands Λ :=
    ⟨Λ.coupons_eq_zero_of_figure_snd (by rw [hΛ]; exact figure_encirclingLoop_snd W),
      disjoint_support_encircled hVW G hG Λ hΛ, rfl⟩
  refine ⟨Λ, ⟨(G, Λ.figure.bands), fun r => ?_, Λ, hlink⟩, hΛ, hG, rfl, hlink⟩
  have hm : G.colouring.ribbon r ∈ range G.colouring.ribbon := mem_range_self r
  rw [G.range_colouring_ribbon, hG, ← paint_figure_encircledAxis] at hm
  obtain ⟨w, ⟨X, -, hw⟩, e⟩ := hm
  have e' : w.2.2.2 = G.colouring.ribbon r := e
  rw [← e', hw]
  exact hV

/-- A strand encircled by a surgery ribbon, with labels. Let the graph of `R` be the strand of
the open Hopf link, coloured `V`, and let the closed ribbon `Λ`, with the figure of the closed
ribbon of the open Hopf link for a colour `W₀`, put a direction on the surgery ribbon of `R`.
Then for every family `c` of labels on the ribbons of `Λ` there are a labelling of `R` whose
closed ribbon is the ribbon of `Λ` with its label, and a ribbon diagram with the figure of the
open Hopf link of the colours `V` and `c r₀` in the class of the labelled ribbon graph, where
`r₀` is the ribbon of `Λ`. -/
theorem exists_labelling_encircled {V W₀ : C}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (encirclingLoop W₀).figure)
    (R : ESRG.Rep P (boundary (FreeMonoidalCategory.of (V, true)))
      (boundary (FreeMonoidalCategory.of (V, true))))
    (hg : R.graph.figure = (encircledAxis V).figure) (hΛR : R.graph.IsSurgeryLink R.ribbons Λ)
    (c : Fin Λ.graph.ribbons → C) (hc : ∀ r, c r ∈ L) :
    ∃ (r₀ : Fin Λ.graph.ribbons) (l : R.Labelling L)
      (E : Diagram (boundary (FreeMonoidalCategory.of (V, true)))
        (boundary (FreeMonoidalCategory.of (V, true)))),
      l.link.figure.1 = {z | ∃ (Y : C) (r : Fin Λ.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
        (z.1, z.2.1, z.2.2.1, Y) ∈ Λ.figure.1 ∧ z.1 = Λ.strand r s ∧ z.2.2.2 = c r} ∧
      E.figure = (encircledStrand V (c r₀)).figure ∧ R.labelled l = Quot.mk _ E := by
  have := subsingleton_ribbons_of_figure_eq_encirclingLoop W₀ Λ hΛ
  obtain ⟨r₀⟩ := nonempty_ribbons_of_figure_eq_encirclingLoop W₀ Λ hΛ
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      Λ'.figure = (encirclingLoop (c r₀)).figure := isDrawn_encirclingLoop (c r₀)
  have hp : Λ'.figure = Figure.paint (c r₀) Λ.figure := by
    rw [hΛ', hΛ]
    exact paint_figure_encirclingLoop _ _
  have hlink : R.graph.IsSurgeryLink R.ribbons Λ' := by
    refine ⟨Λ'.coupons_eq_zero_of_figure_snd ?_, ?_, ?_⟩
    · rw [hΛ']
      exact figure_encirclingLoop_snd _
    · rw [Diagram.support_eq_of_figure_eq_paint Λ Λ' _ hp]
      exact hΛR.2.1
    · rw [hp, Figure.bands_paint]
      exact hΛR.2.2
  have hcol : ∀ r, Λ'.colouring.ribbon r ∈ L := by
    intro r
    have hm : Λ'.colouring.ribbon r ∈ range Λ'.colouring.ribbon := mem_range_self r
    rw [Λ'.range_colouring_ribbon, hp] at hm
    obtain ⟨w, ⟨X, -, hw⟩, e⟩ := hm
    have e' : w.2.2.2 = Λ'.colouring.ribbon r := e
    rw [← e', hw]
    exact hc r₀
  let l : R.Labelling L := ⟨Λ', hlink, hcol⟩
  obtain ⟨E, hE⟩ := isDrawn_encircledStrand V (c r₀)
  refine ⟨r₀, l, E, ?_, hE, labelled_eq_mk R l E ?_⟩
  · change Λ'.figure.1 = _
    rw [hp]
    exact Λ.paint_figure_fst_eq c r₀
  · change E.figure = R.graph.figure ⊔ Λ'.figure
    rw [hE, figure_encircledStrand, hg, hΛ']

end ESRG.Rep

end RibbonGraphB
