/-
Expressions in elementary graphs that draw the empty figure.
-/
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.Pivotal.Ribbon
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Expressions that draw the empty figure

An expression in elementary graphs whose figure is empty has no cup, no cap and no coupon, and
all its rows are without entries: it is built from rebracketings, crossings and twists of rows
without entries.  Its image under the functor of Reshetikhin and Turaev is a rebracketing of
tensor products of unit objects, when the twist of the unit object is the identity.  Between
empty rows it is the identity.

## Main results

* `RibbonGraphB.Figure.map_eq_bot_iff`, `RibbonGraphB.Boundary.cylinder_eq_bot_iff`,
  `RibbonGraphB.Boundary.tubeFigure_eq_bot_iff`: empty figures.
* `RibbonGraphB.Diagram.Isomorphic.figure_eq_bot_iff`: a diagram isomorphic to a diagram with
  the empty figure has the empty figure.
* `RibbonDiagramB.exists_hom_of_figure_eq_bot`: the image of an expression with the empty
  figure is the image of a rebracketing.
* `RibbonDiagramB.eval_eq_id_of_figure_eq_bot`: the image of an expression with the empty
  figure between empty rows is the identity of the unit object.
-/

universe v u

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The image of a figure under a map of space is empty exactly when the figure is. -/
theorem Figure.map_eq_bot_iff (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    T.map h = ⊥ ↔ T = ⊥ := by
  constructor
  · intro e
    exact Prod.ext (image_eq_empty.1 (congrArg Prod.fst e))
      (image_eq_empty.1 (congrArg Prod.snd e))
  · rintro rfl
    exact Prod.ext (image_empty _) (image_empty _)

/-- The figure of vertical ribbons over a boundary is empty exactly when the boundary has no
point. -/
theorem Boundary.cylinder_eq_bot_iff (A : Boundary C) : A.cylinder = ⊥ ↔ A.pts = ∅ := by
  constructor
  · intro e
    by_contra hne
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hne
    have hm : ((a.1.1, a.1.2, (0 : ℝ)), ((0 : ℝ), (0 : ℝ), 1 * outward a.2.2.2),
        (1 * a.2.1.1, 1 * a.2.1.2, (0 : ℝ)), a.2.2.1) ∈ A.cylinder.1 :=
      ⟨a, ha, 0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [e] at hm
    exact hm
  · intro e
    refine Prod.ext ?_ rfl
    ext z
    simp only [Boundary.cylinder, e, mem_empty_iff_false, false_and, exists_false,
      mem_ofPred_eq]
    exact Iff.rfl

/-- The figure swept by a boundary along a path of blocks is empty exactly when the boundary has
no point. -/
theorem Boundary.tubeFigure_eq_bot_iff (A : Boundary C) (P : ℝ → Block) :
    A.tubeFigure P = ⊥ ↔ A.pts = ∅ := by
  rw [Boundary.tubeFigure, Figure.map_eq_bot_iff, Boundary.cylinder_eq_bot_iff]

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- The figure of a diagram is empty exactly when the diagram has neither a ribbon nor a coupon. -/
theorem Diagram.figure_eq_bot_iff (D : Diagram A B) :
    D.figure = ⊥ ↔ IsEmpty (Fin D.graph.ribbons) ∧ IsEmpty (Fin D.graph.coupons) := by
  constructor
  · intro h
    refine ⟨⟨fun r => ?_⟩, range_eq_empty_iff.1 (congrArg Prod.snd h)⟩
    have hr : D.colouring.ribbon r ∈ D.figure.colours :=
      D.colours_figure_eq_range ▸ mem_range_self r
    obtain ⟨z, hz, -⟩ := hr
    rw [h] at hz
    exact hz
  · rintro ⟨hr, hc⟩
    exact Prod.ext (eq_empty_of_forall_notMem fun _ h => hr.elim h.choose) (range_eq_empty _)

/-- A diagram isomorphic to a diagram with the empty figure has the empty figure. -/
theorem Diagram.Isomorphic.figure_eq_bot_iff {D D' : Diagram A B} (h : D.Isomorphic D') :
    D.figure = ⊥ ↔ D'.figure = ⊥ := by
  induction h with
  | rel D D' h =>
    obtain ⟨H, -, -, -, -, h1⟩ | ⟨E, E', h1, h2, h3⟩ := h
    · rw [← forgetParameters_eq_bot_iff (T := D'.figure), h1, forgetParameters_eq_bot_iff,
        Figure.map_eq_bot_iff]
    · rw [← h1, ← h3, E.figure_eq_bot_iff, E'.figure_eq_bot_iff]
      obtain ⟨F, rfl, rfl⟩ := h2.exists_family
      rfl
  | refl D => exact Iff.rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

end RibbonGraphB

namespace RibbonDiagramB

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A row whose boundary has no point has no entry. -/
theorem ends_eq_nil_of_boundary_pts :
    ∀ X : FreeMonoidalCategory (C × Bool), (boundary X).pts = ∅ → ends X = []
  | FreeMonoidalCategory.of a, h => by
    have hm : (((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)), a.1, a.2) ∈
        (boundary (FreeMonoidalCategory.of a)).pts := rfl
    rw [h] at hm
    exact hm.elim
  | FreeMonoidalCategory.unit, _ => rfl
  | FreeMonoidalCategory.tensor X Y, h => by
    have h' : Boundary.movePt Block.lHalf '' (boundary X).pts ∪
        Boundary.movePt Block.rHalf '' (boundary Y).pts = ∅ := h
    rw [union_empty_iff, image_eq_empty, image_eq_empty] at h'
    show ends X ++ ends Y = []
    rw [ends_eq_nil_of_boundary_pts X h'.1, ends_eq_nil_of_boundary_pts Y h'.2]
    rfl

/-- The rebracketing of a row without entries to the empty row. -/
def toUnit : ∀ X : FreeMonoidalCategory (C × Bool), ends X = [] →
    (X ⟶ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
  | FreeMonoidalCategory.of _, h => absurd h (List.cons_ne_nil _ _)
  | FreeMonoidalCategory.unit, _ => 𝟙 _
  | FreeMonoidalCategory.tensor X Y, h =>
    (toUnit X (List.append_eq_nil_iff.1 h).1 ⊗ₘ toUnit Y (List.append_eq_nil_iff.1 h).2) ≫
      (λ_ (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom

variable [BraidedCategory C]

omit [RightRigidCategory C] in
/-- The braiding of the unit object with itself is the identity. -/
theorem braiding_unit_unit : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

omit [RightRigidCategory C] in
/-- The braiding of two objects isomorphic to the unit object is the morphism `g` that
exchanges the two isomorphisms. -/
theorem braiding_hom_eq_of_isIso {X Y : C} (a : X ⟶ 𝟙_ C) (b : Y ⟶ 𝟙_ C) (ha : IsIso a)
    (hb : IsIso b) (g : X ⊗ Y ⟶ Y ⊗ X) (hg : g ≫ (b ⊗ₘ a) = a ⊗ₘ b) : (β_ X Y).hom = g := by
  refine (cancel_mono (b ⊗ₘ a)).1 ?_
  rw [hg, ← BraidedCategory.braiding_naturality, braiding_unit_unit, Category.comp_id]

omit [RightRigidCategory C] in
/-- The inverse braiding of two objects isomorphic to the unit object is the morphism `g` that
exchanges the two isomorphisms. -/
theorem braiding_inv_eq_of_isIso {X Y : C} (a : X ⟶ 𝟙_ C) (b : Y ⟶ 𝟙_ C) (ha : IsIso a)
    (hb : IsIso b) (g : Y ⊗ X ⟶ X ⊗ Y) (hg : g ≫ (a ⊗ₘ b) = b ⊗ₘ a) : (β_ X Y).inv = g := by
  refine (cancel_mono (a ⊗ₘ b)).1 ?_
  rw [hg, Iso.inv_comp_eq, ← BraidedCategory.braiding_naturality, braiding_unit_unit,
    Category.comp_id]

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- An automorphism of the identity functor that is the identity on an object `U` is the
identity on every object isomorphic to `U`. -/
theorem app_eq_id_of_isIso (θ : 𝟭 C ≅ 𝟭 C) {U : C} (hθ : θ.hom.app U = 𝟙 U) {X : C}
    (a : X ⟶ U) (ha : IsIso a) : θ.hom.app X = 𝟙 X := by
  have h : a ≫ θ.hom.app U = θ.hom.app X ≫ a := θ.hom.naturality a
  rw [hθ, Category.comp_id] at h
  exact (cancel_mono a).1 (h.symm.trans (Category.id_comp a).symm)

/-- The image under the functor of Reshetikhin and Turaev of an expression in elementary
graphs with the empty figure, for `θ` the identity on the unit object: the rows of the
expression have no entry, and the image is the image of a rebracketing. -/
theorem exists_hom_of_figure_eq_bot (θ : 𝟭 C ≅ 𝟭 C) (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    {S T : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C S T) (h : D.figure = ⊥) :
    ends S = [] ∧ ∃ s : S ⟶ T, eval θ D = (FreeMonoidalCategory.project signedObj).map s := by
  induction D with
  | id X =>
    exact ⟨ends_eq_nil_of_boundary_pts X ((Boundary.cylinder_eq_bot_iff _).1 h), 𝟙 X,
      ((FreeMonoidalCategory.project signedObj).map_id X).symm⟩
  | comp f g ihf ihg =>
    have h' : f.figure.map (squeeze false) ⊔ g.figure.map (squeeze true) = ⊥ := h
    rw [sup_eq_bot_iff, Figure.map_eq_bot_iff, Figure.map_eq_bot_iff] at h'
    obtain ⟨hS, s₁, e₁⟩ := ihf h'.1
    obtain ⟨-, s₂, e₂⟩ := ihg h'.2
    refine ⟨hS, s₁ ≫ s₂, ?_⟩
    rw [eval_comp, e₁, e₂]
    exact (Functor.map_comp _ _ _).symm
  | tensor f g ihf ihg =>
    have h' : f.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        g.figure.map (Block.tube fun _ => Block.rHalf) = ⊥ := h
    rw [sup_eq_bot_iff, Figure.map_eq_bot_iff, Figure.map_eq_bot_iff] at h'
    obtain ⟨hS₁, s₁, e₁⟩ := ihf h'.1
    obtain ⟨hS₂, s₂, e₂⟩ := ihg h'.2
    refine ⟨?_, s₁ ⊗ₘ s₂, ?_⟩
    · show ends _ ++ ends _ = []
      rw [hS₁, hS₂]
      rfl
    · rw [eval_tensor, e₁, e₂]
      exact (project_map_tensorHom _ _).symm
  | @struct X Y s =>
    refine ⟨?_, s, rfl⟩
    by_contra hne
    have hl : 0 < (((places X).zip (places Y)).zip (ends X)).length := by
      rw [List.length_zip, List.length_zip, length_places, length_places, ← ends_eq_of_hom s,
        min_self, min_self]
      exact List.length_pos_iff.2 hne
    have hmem := List.getElem_mem hl
    have hle := le_iSup₂ (f := fun (z : (Block × Block) × C × Bool)
      (_ : z ∈ ((places X).zip (places Y)).zip (ends X)) =>
        (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) _ hmem
    have h' : (⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
        (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) = ⊥ := h
    rw [h', le_bot_iff, Boundary.tubeFigure_eq_bot_iff] at hle
    exact singleton_ne_empty _ hle
  | crossing X Y =>
    have h' : (boundary X).tubeFigure (Block.cross Block.front Block.lHalf Block.rHalf) ⊔
        (boundary Y).tubeFigure (Block.cross Block.back Block.rHalf Block.lHalf) = ⊥ := h
    rw [sup_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff] at h'
    have hX := ends_eq_nil_of_boundary_pts X h'.1
    have hY := ends_eq_nil_of_boundary_pts Y h'.2
    refine ⟨?_, (toUnit X hX ⊗ₘ toUnit Y hY) ≫ inv (toUnit Y hY ⊗ₘ toUnit X hX), ?_⟩
    · show ends X ++ ends Y = []
      rw [hX, hY]
      rfl
    · have e : (FreeMonoidalCategory.project signedObj).map
            ((toUnit X hX ⊗ₘ toUnit Y hY) ≫ inv (toUnit Y hY ⊗ₘ toUnit X hX)) ≫
          (FreeMonoidalCategory.project signedObj).map (toUnit Y hY ⊗ₘ toUnit X hX) =
          (FreeMonoidalCategory.project signedObj).map (toUnit X hX ⊗ₘ toUnit Y hY) :=
        ((Functor.map_comp _ _ _).symm.trans (congrArg _ (Subsingleton.elim _ _)))
      rw [project_map_tensorHom, project_map_tensorHom] at e
      have ia : IsIso ((FreeMonoidalCategory.project signedObj).map (toUnit X hX)) :=
        inferInstance
      have ib : IsIso ((FreeMonoidalCategory.project signedObj).map (toUnit Y hY)) :=
        inferInstance
      exact braiding_hom_eq_of_isIso _ _ ia ib _ e
  | crossingInv X Y =>
    have h' : (boundary Y).tubeFigure (Block.cross Block.back Block.lHalf Block.rHalf) ⊔
        (boundary X).tubeFigure (Block.cross Block.front Block.rHalf Block.lHalf) = ⊥ := h
    rw [sup_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff] at h'
    have hX := ends_eq_nil_of_boundary_pts X h'.2
    have hY := ends_eq_nil_of_boundary_pts Y h'.1
    refine ⟨?_, (toUnit Y hY ⊗ₘ toUnit X hX) ≫ inv (toUnit X hX ⊗ₘ toUnit Y hY), ?_⟩
    · show ends Y ++ ends X = []
      rw [hX, hY]
      rfl
    · have e : (FreeMonoidalCategory.project signedObj).map
            ((toUnit Y hY ⊗ₘ toUnit X hX) ≫ inv (toUnit X hX ⊗ₘ toUnit Y hY)) ≫
          (FreeMonoidalCategory.project signedObj).map (toUnit X hX ⊗ₘ toUnit Y hY) =
          (FreeMonoidalCategory.project signedObj).map (toUnit Y hY ⊗ₘ toUnit X hX) :=
        ((Functor.map_comp _ _ _).symm.trans (congrArg _ (Subsingleton.elim _ _)))
      rw [project_map_tensorHom, project_map_tensorHom] at e
      have ia : IsIso ((FreeMonoidalCategory.project signedObj).map (toUnit X hX)) :=
        inferInstance
      have ib : IsIso ((FreeMonoidalCategory.project signedObj).map (toUnit Y hY)) :=
        inferInstance
      exact braiding_inv_eq_of_isIso _ _ ia ib _ e
  | twist X =>
    have hX := ends_eq_nil_of_boundary_pts X ((Boundary.tubeFigure_eq_bot_iff _ _).1 h)
    have ia : IsIso ((FreeMonoidalCategory.project signedObj).map (toUnit X hX)) :=
      inferInstance
    exact ⟨hX, 𝟙 X, (app_eq_id_of_isIso θ hθ _ ia).trans
      ((FreeMonoidalCategory.project signedObj).map_id X).symm⟩
  | twistInv X =>
    have hX := ends_eq_nil_of_boundary_pts X ((Boundary.tubeFigure_eq_bot_iff _ _).1 h)
    have ia : IsIso ((FreeMonoidalCategory.project signedObj).map (toUnit X hX)) :=
      inferInstance
    have e : θ.hom.app (obj X) = 𝟙 (obj X) := app_eq_id_of_isIso θ hθ _ ia
    have e' : θ.inv.app (obj X) ≫ θ.hom.app (obj X) = 𝟙 (obj X) := θ.inv_hom_id_app (obj X)
    rw [e] at e'
    exact ⟨hX, 𝟙 X, ((Category.comp_id _).symm.trans e').trans
      ((FreeMonoidalCategory.project signedObj).map_id X).symm⟩
  | cup V =>
    exfalso
    have h' : arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) V = ⊥ :=
      (arcsFigure_point true (V, true)).symm.trans h
    have hm : (arc true 0 (1 / 2, 1 / 2) (1 / 2),
        ((1 : ℝ) * -outward true) • deriv (arc true 0 (1 / 2, 1 / 2)) (1 / 2),
        (1 : ℝ) • arcFraming (1, 0) (1 / 2) + (0 : ℝ) • deriv (arc true 0 (1 / 2, 1 / 2)) (1 / 2),
        V) ∈ (arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) V).1 :=
      ⟨1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [h'] at hm
    exact hm
  | cap V =>
    exfalso
    have h' : arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward true) V = ⊥ :=
      (arcsFigure_point false (V, true)).symm.trans h
    have hm : (arc false 0 (1 / 2, 1 / 2) (1 / 2),
        ((1 : ℝ) * -outward true) • deriv (arc false 0 (1 / 2, 1 / 2)) (1 / 2),
        (1 : ℝ) • arcFraming (1, 0) (1 / 2) + (0 : ℝ) • deriv (arc false 0 (1 / 2, 1 / 2)) (1 / 2),
        V) ∈ (arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward true) V).1 :=
      ⟨1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [h'] at hm
    exact hm
  | coupon X Y f =>
    exfalso
    have h2 := congrArg Prod.snd h
    have hm : (unitSquare.domRestrict square,
        Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) ∈
        (RibbonDiagramB.coupon X Y f).figure.2 := Or.inr rfl
    rw [h2] at hm
    exact hm

/-- The image under the functor of Reshetikhin and Turaev of an expression between empty rows
with the empty figure is the identity of the unit object, for `θ` the identity on the unit
object. -/
theorem eval_eq_id_of_figure_eq_bot (θ : 𝟭 C ≅ 𝟭 C) (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (h : D.figure = ⊥) : eval θ D = 𝟙 (𝟙_ C) := by
  obtain ⟨-, s, e⟩ := exists_hom_of_figure_eq_bot θ hθ D h
  rw [e, Subsingleton.elim s (𝟙 _)]
  exact (FreeMonoidalCategory.project signedObj).map_id _

end RibbonDiagramB
