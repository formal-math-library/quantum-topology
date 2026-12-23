/-
The colours of the ribbons of a figure in the cube and of an expression in elementary graphs.
-/
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.DeformationFamily

/-!
# The colours of the ribbons of a diagram

The set of the colours of the ribbons is the same for isomorphic ribbon diagrams of the cube
and for isotopic expressions in elementary graphs, and every colour of an expression is a
colour of its drawing.  So a ribbon diagram of the cube that is presented by the closure of an
expression with ends of colour `V` has a ribbon of colour `V`.

## Main definitions

* `RibbonGraphB.Figure.colours T`: the colours of the points of the ribbons of the figure `T`.
* `RibbonDiagramB.endColours X`: the colours of the entries of the row `X`.
* `RibbonDiagramB.strandColours T`: the colours of the strands of the expression `T`.

## Main results

* `RibbonGraphB.Diagram.Isomorphic.colours_eq`: isomorphic ribbon diagrams have the same colours.
* `RibbonDiagramB.IsotopicB.strandColours_eq`: isotopic expressions have the same colours.
* `RibbonDiagramB.strandColours_subset_colours_figure`: the colours of an expression are colours of
  its drawing.
* `RibbonDiagramB.mem_colours_figure_of_isotopic_closure`: a ribbon diagram presented by an
  expression isotopic to the closure of `T`, whose ends have the colour `V`, has the colour `V`.
* `RibbonDiagramB.colours_figure_closure_id_subset`: the closure of a strand of colour `U` has
  no other colour.
-/

universe v u

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The colours of the points of the ribbons of a figure. -/
def Figure.colours (T : Figure C) : Set C :=
  {V | ∃ z ∈ T.1, z.2.2.2 = V}

/-- Moving a figure by a map of space keeps its colours. -/
theorem Figure.colours_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    (T.map h).colours = T.colours := by
  ext V
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

/-- The colours of a union of two figures. -/
theorem Figure.colours_sup (T U : Figure C) : (T ⊔ U).colours = T.colours ∪ U.colours := by
  ext V
  constructor
  · rintro ⟨z, hz | hz, rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, Or.inl hz, rfl⟩
    · exact ⟨z, Or.inr hz, rfl⟩

/-- A figure contained in another has fewer colours. -/
theorem Figure.colours_mono {T U : Figure C} (h : T ≤ U) : T.colours ⊆ U.colours := by
  rintro V ⟨z, hz, rfl⟩
  exact ⟨z, h.1 hz, rfl⟩

/-- The colour of a point of an object is a colour of the vertical ribbons over the object. -/
theorem Boundary.mem_colours_cylinder {A : Boundary C} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ A.pts) : a.2.2.1 ∈ A.cylinder.colours :=
  ⟨((a.1.1, a.1.2, 0), (0, 0, 1 * outward a.2.2.2), (1 * a.2.1.1, 1 * a.2.1.2, 0), a.2.2.1),
    ⟨a, ha, 0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The colour of a point of an object is a colour of the tube of the object along a path of
blocks. -/
theorem Boundary.mem_colours_tubeFigure {A : Boundary C} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ A.pts) (P : ℝ → Block) : a.2.2.1 ∈ (A.tubeFigure P).colours := by
  rw [Boundary.tubeFigure, Figure.colours_map]
  exact Boundary.mem_colours_cylinder ha

/-- The colour of a point of an object is a colour of the arcs over the object. -/
theorem Boundary.mem_colours_arcsFigure {A : Boundary C} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ A.pts) (top : Bool) (c : ℝ) : a.2.2.1 ∈ (A.arcsFigure top c).colours := by
  refine Figure.colours_mono (le_iSup₂ (f := fun b (_ : b ∈ A.pts) =>
    arcFigure top c b.1 b.2.1 (-outward b.2.2.2) b.2.2.1) a ha) ?_
  exact ⟨(arc top c a.1 0, ((1 : ℝ) * -outward a.2.2.2) • deriv (arc top c a.1) 0,
    (1 : ℝ) • arcFraming a.2.1 0 + (0 : ℝ) • deriv (arc top c a.1) 0, a.2.2.1),
    ⟨0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

namespace Diagram

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- The colours of the figure of a diagram are the colours of its ribbons. -/
theorem colours_figure_eq_range (D : Diagram A B) :
    D.figure.colours = range D.colouring.ribbon := by
  ext X
  constructor
  · rintro ⟨z, ⟨r, s, -, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨_, ⟨r, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The ends of a deformation through ribbon diagrams have the same colours. -/
theorem IsDeformationStep.colours_eq {D D' : Diagram A B} (h : D.IsDeformationStep D') :
    D'.figure.colours = D.figure.colours := by
  obtain ⟨F, rfl, rfl⟩ := h.exists_family
  rw [colours_figure_eq_range, colours_figure_eq_range]
  rfl

/-- An isotopy of ribbon diagrams keeps the colours. -/
theorem IsotopicB.colours_eq {D D' : Diagram A B} (h : D.IsotopicB D') :
    D'.figure.colours = D.figure.colours := by
  obtain ⟨H, -, -, -, -, h1⟩ | ⟨E, E', h1, h2, h3⟩ := h
  · exact (congrArg Figure.colours h1 :).trans (Figure.colours_map _ _)
  · rw [← h1, ← h3, h2.colours_eq]

/-- Isomorphic ribbon diagrams have the same colours. -/
theorem Isomorphic.colours_eq {D D' : Diagram A B} (h : D.Isomorphic D') :
    D.figure.colours = D'.figure.colours := by
  induction h with
  | rel _ _ h => exact h.colours_eq.symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Diagram

end RibbonGraphB

namespace RibbonDiagramB

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours of the entries of a bracketed row of signed colours. -/
def endColours (X : FreeMonoidalCategory (C × Bool)) : Set C :=
  {V | ∃ a ∈ ends X, a.1 = V}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem endColours_tensor (X Y : FreeMonoidalCategory (C × Bool)) :
    endColours (X.tensor Y) = endColours X ∪ endColours Y := by
  ext V
  simp only [endColours, ends, List.mem_append, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem endColours_unit :
    endColours (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) = ∅ := by
  ext V
  simp [endColours, ends]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem endColours_of (a : C × Bool) : endColours (FreeMonoidalCategory.of a) = {a.1} := by
  ext V
  simp [endColours, ends, eq_comm]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Rows that differ by a rebracketing have the same colours. -/
theorem endColours_eq_of_hom {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    endColours Y = endColours X := by
  rw [endColours, endColours, ends_eq_of_hom s]

/-- The colours of the strands of an expression in elementary graphs: the colours of the rows
of its elementary graphs. -/
def strandColours : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → Set C
  | X, _, RibbonDiagramB.id _ => endColours X
  | _, _, RibbonDiagramB.comp f g => strandColours f ∪ strandColours g
  | _, _, RibbonDiagramB.tensor f g => strandColours f ∪ strandColours g
  | X, _, RibbonDiagramB.struct _ => endColours X
  | _, _, RibbonDiagramB.crossing X Y => endColours X ∪ endColours Y
  | _, _, RibbonDiagramB.crossingInv X Y => endColours X ∪ endColours Y
  | X, _, RibbonDiagramB.twist _ => endColours X
  | X, _, RibbonDiagramB.twistInv _ => endColours X
  | _, _, RibbonDiagramB.cup V => {V}
  | _, _, RibbonDiagramB.cap V => {V}
  | X, Y, RibbonDiagramB.coupon _ _ _ => endColours X ∪ endColours Y

/-- The colours of the source row and of the target row of an expression are colours of the
expression. -/
theorem endColours_subset_strandColours {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) :
    endColours X ⊆ strandColours f ∧ endColours Y ⊆ strandColours f := by
  induction f with
  | id X => exact ⟨subset_rfl, subset_rfl⟩
  | comp f g ihf ihg =>
    exact ⟨ihf.1.trans subset_union_left, ihg.2.trans subset_union_right⟩
  | tensor f g ihf ihg =>
    simp only [endColours_tensor, strandColours]
    exact ⟨union_subset_union ihf.1 ihg.1, union_subset_union ihf.2 ihg.2⟩
  | struct s => exact ⟨subset_rfl, (endColours_eq_of_hom s).subset⟩
  | crossing X Y =>
    simp only [endColours_tensor, strandColours]
    exact ⟨subset_rfl, (union_comm _ _).subset⟩
  | crossingInv X Y =>
    simp only [endColours_tensor, strandColours]
    exact ⟨(union_comm _ _).subset, subset_rfl⟩
  | twist X => exact ⟨subset_rfl, subset_rfl⟩
  | twistInv X => exact ⟨subset_rfl, subset_rfl⟩
  | cup V =>
    simp only [endColours_tensor, endColours_unit, endColours_of, strandColours, union_self]
    exact ⟨empty_subset _, subset_rfl⟩
  | cap V =>
    simp only [endColours_tensor, endColours_unit, endColours_of, strandColours, union_self]
    exact ⟨subset_rfl, empty_subset _⟩
  | coupon X Y f => exact ⟨subset_union_left, subset_union_right⟩

theorem strandColours_source {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    {V : C} (h : V ∈ endColours X) : V ∈ strandColours f :=
  (endColours_subset_strandColours f).1 h

theorem strandColours_target {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    {V : C} (h : V ∈ endColours Y) : V ∈ strandColours f :=
  (endColours_subset_strandColours f).2 h

/-- A rebracketing on top of an expression adds no colour. -/
theorem strandColours_comp_struct {X Y Z : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) (s : Y ⟶ Z) :
    strandColours (f.comp (RibbonDiagramB.struct s)) = strandColours f :=
  union_eq_left.2 (endColours_subset_strandColours f).2

/-- A rebracketing below an expression adds no colour. -/
theorem strandColours_struct_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    (g : RibbonDiagramB C Y Z) : strandColours ((RibbonDiagramB.struct s).comp g) = strandColours g :=
  union_eq_right.2
    ((endColours_eq_of_hom s).symm.subset.trans (endColours_subset_strandColours g).1)

/-- Isotopic expressions in elementary graphs have the same colours. -/
theorem IsotopicB.strandColours_eq {X Y : FreeMonoidalCategory (C × Bool)}
    {f g : RibbonDiagramB C X Y} (h : IsotopicB f g) : strandColours f = strandColours g := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => simp only [strandColours, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => simp only [strandColours, ih₁, ih₂]
  | id_comp f => exact union_eq_right.2 (endColours_subset_strandColours f).1
  | comp_id f => exact union_eq_left.2 (endColours_subset_strandColours f).2
  | assoc f g h => simp only [strandColours, union_assoc]
  | tensor_id X Y => simp only [strandColours, endColours_tensor]
  | tensor_comp f₁ g₁ f₂ g₂ =>
    simp only [strandColours]
    exact union_union_union_comm _ _ _ _
  | struct_id X => rfl
  | struct_comp s s' => simp only [strandColours, endColours_eq_of_hom s, union_self]
  | struct_tensor s s' =>
    simp only [strandColours]
    exact endColours_tensor _ _
  | alpha_naturality f g h =>
    rw [strandColours_comp_struct, strandColours_struct_comp]
    simp only [strandColours, union_assoc]
  | lambda_naturality f =>
    rw [strandColours_comp_struct, strandColours_struct_comp]
    simp only [strandColours, endColours_unit, empty_union]
  | rho_naturality f =>
    rw [strandColours_comp_struct, strandColours_struct_comp]
    simp only [strandColours, endColours_unit, union_empty]
  | coupon_struct s f s' =>
    rw [strandColours_struct_comp, strandColours_comp_struct]
    simp only [strandColours, endColours_eq_of_hom s, endColours_eq_of_hom s']
  | crossing_crossingInv X Y => simp only [strandColours, endColours_tensor, union_self]
  | crossingInv_crossing X Y =>
    simp only [strandColours, endColours_tensor, union_self]
    exact union_comm _ _
  | crossing_naturality f g =>
    have h1 : strandColours ((f.tensor g).comp (RibbonDiagramB.crossing _ _)) =
        strandColours (f.tensor g) :=
      union_eq_left.2 ((endColours_tensor _ _).symm.subset.trans
        (endColours_subset_strandColours (f.tensor g)).2)
    have h2 : strandColours ((RibbonDiagramB.crossing _ _).comp (g.tensor f)) =
        strandColours (g.tensor f) :=
      union_eq_right.2 (((union_comm _ _).trans (endColours_tensor _ _).symm).subset.trans
        (endColours_subset_strandColours (g.tensor f)).1)
    rw [h1, h2]
    exact union_comm _ _
  | hexagon_forward X Y Z =>
    rw [strandColours_struct_comp, strandColours_comp_struct]
    ext V
    simp only [strandColours, endColours_tensor, mem_union]
    tauto
  | hexagon_reverse X Y Z =>
    rw [strandColours_struct_comp, strandColours_comp_struct]
    ext V
    simp only [strandColours, endColours_tensor, mem_union]
    tauto
  | twist_twistInv X => simp only [strandColours, union_self]
  | twistInv_twist X => simp only [strandColours, union_self]
  | twist_naturality f =>
    exact (union_eq_left.2 (endColours_subset_strandColours f).2).trans
      (union_eq_right.2 (endColours_subset_strandColours f).1).symm
  | twist_tensor X Y =>
    ext V
    simp only [strandColours, endColours_tensor, mem_union]
    tauto
  | cup_cap V =>
    ext W
    simp only [strandColours, endColours_tensor, endColours_unit, endColours_of, mem_union,
      mem_empty_iff_false, mem_singleton_iff]
    tauto
  | cap_cup V =>
    ext W
    simp only [strandColours, endColours_tensor, endColours_unit, endColours_of, mem_union,
      mem_empty_iff_false, mem_singleton_iff]
    tauto
  | twist_cup V =>
    ext W
    simp only [strandColours, endColours_of, mem_union, mem_singleton_iff]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Each entry of a row is the second member of a pair of the row zipped with a list that is at
least as long. -/
theorem exists_mem_zip_of_mem_ends {α β : Type*} {l₁ : List α} {l₂ : List β}
    (h : l₂.length ≤ l₁.length) {b : β} (hb : b ∈ l₂) : ∃ a, (a, b) ∈ l₁.zip l₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi1 : i < l₁.length := lt_of_lt_of_le hi h
  have hz : i < (l₁.zip l₂).length := by
    rw [List.length_zip]
    exact lt_min hi1 hi
  refine ⟨l₁[i], ?_⟩
  have h2 := List.getElem_mem hz
  rwa [List.getElem_zip] at h2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Each entry of a row gives a point of the boundary of the row with the colour of the
entry. -/
theorem exists_mem_boundary_pts {X : FreeMonoidalCategory (C × Bool)} {a : C × Bool}
    (ha : a ∈ ends X) : ∃ p ∈ (boundary X).pts, p.2.2.1 = a.1 := by
  induction X with
  | of b =>
    rw [ends, List.mem_singleton] at ha
    subst ha
    exact ⟨((1 / 2, 1 / 2), (1, 0), a.1, a.2), rfl, rfl⟩
  | unit => simp [ends] at ha
  | tensor X Y ihX ihY =>
    rw [ends, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨p, hp, e⟩ := ihX ha
      exact ⟨Boundary.movePt Block.lHalf p, Or.inl ⟨p, hp, rfl⟩, e⟩
    · obtain ⟨p, hp, e⟩ := ihY ha
      exact ⟨Boundary.movePt Block.rHalf p, Or.inr ⟨p, hp, rfl⟩, e⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The colours of a row are colours of the vertical ribbons over its points. -/
theorem endColours_subset_colours_cylinder (X : FreeMonoidalCategory (C × Bool)) :
    endColours X ⊆ (boundary X).cylinder.colours := by
  rintro V ⟨a, ha, rfl⟩
  obtain ⟨p, hp, e⟩ := exists_mem_boundary_pts ha
  exact e ▸ Boundary.mem_colours_cylinder hp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The colours of a row are colours of the tube of its points along a path of blocks. -/
theorem endColours_subset_colours_tubeFigure (X : FreeMonoidalCategory (C × Bool))
    (P : ℝ → Block) : endColours X ⊆ ((boundary X).tubeFigure P).colours := by
  rw [Boundary.tubeFigure, Figure.colours_map]
  exact endColours_subset_colours_cylinder X

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The colour of a leg of a coupon. -/
theorem mem_colours_legFigure (top : Bool) (m : Block) (a : C × Bool) :
    a.1 ∈ (legFigure top m a).colours :=
  ⟨(leg top (m.app (1 / 2, 1 / 2)).2 0,
    ((1 : ℝ) * outward a.2) • deriv (leg top (m.app (1 / 2, 1 / 2)).2) 0,
    (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (0 : ℝ) • deriv (leg top (m.app (1 / 2, 1 / 2)).2) 0,
    a.1), ⟨0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The colours of an expression in elementary graphs are colours of its drawing. -/
theorem strandColours_subset_colours_figure {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) : strandColours f ⊆ f.figure.colours := by
  induction f with
  | id X => exact endColours_subset_colours_cylinder X
  | comp f g ihf ihg =>
    simp only [strandColours, figure, Figure.colours_sup, Figure.colours_map]
    exact union_subset_union ihf ihg
  | tensor f g ihf ihg =>
    simp only [strandColours, figure, Figure.colours_sup, Figure.colours_map]
    exact union_subset_union ihf ihg
  | @struct X Y s =>
    rintro V ⟨a, ha, rfl⟩
    have hlen : (ends X).length ≤ ((places X).zip (places Y)).length := by
      rw [List.length_zip, length_places, length_places, ends_eq_of_hom s, min_self]
    obtain ⟨m, hm⟩ := exists_mem_zip_of_mem_ends hlen ha
    refine Figure.colours_mono (le_iSup₂ (f := fun z
      (_ : z ∈ ((places X).zip (places Y)).zip (ends X)) =>
        (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) (m, a) hm) ?_
    exact Boundary.mem_colours_tubeFigure (A := point a) rfl _
  | crossing X Y =>
    simp only [strandColours, figure, Boundary.braidFigure, Figure.colours_sup]
    exact union_subset_union (endColours_subset_colours_tubeFigure X _)
      (endColours_subset_colours_tubeFigure Y _)
  | crossingInv X Y =>
    simp only [strandColours, figure, Figure.colours_sup]
    rw [union_comm]
    exact union_subset_union (endColours_subset_colours_tubeFigure Y _)
      (endColours_subset_colours_tubeFigure X _)
  | twist X => exact endColours_subset_colours_tubeFigure X _
  | twistInv X => exact endColours_subset_colours_tubeFigure X _
  | cup V =>
    intro W hW
    rw [show W = V from hW]
    exact Boundary.mem_colours_arcsFigure (A := point (V, true))
      (a := ((1 / 2, 1 / 2), (1, 0), V, true)) rfl true 0
  | cap V =>
    intro W hW
    rw [show W = V from hW]
    exact Boundary.mem_colours_arcsFigure (A := point (V, true))
      (a := ((1 / 2, 1 / 2), (1, 0), V, true)) rfl false 0
  | coupon X Y f =>
    rintro V (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain ⟨m, hm⟩ := exists_mem_zip_of_mem_ends (length_places X).ge ha
      exact Figure.colours_mono (le_sup_of_le_left (le_sup_of_le_left (le_iSup₂ (f := fun z
        (_ : z ∈ (places X).zip (ends X)) => legFigure false z.1 z.2) (m, a) hm)))
        (mem_colours_legFigure false m a)
    · obtain ⟨m, hm⟩ := exists_mem_zip_of_mem_ends (length_places Y).ge ha
      exact Figure.colours_mono (le_sup_of_le_left (le_sup_of_le_right (le_iSup₂ (f := fun z
        (_ : z ∈ (places Y).zip (ends Y)) => legFigure true z.1 z.2) (m, a) hm)))
        (mem_colours_legFigure true m a)

/-- The colour of the ends of an expression is a colour of its closure. -/
theorem mem_strandColours_closure {V : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))) :
    V ∈ strandColours T.closure := by
  simp only [closure, strandColours]
  exact Or.inl rfl

/-- A ribbon diagram of the cube that is isomorphic to a diagram drawn by an expression isotopic
to the closure of `T`, whose ends have the colour `V`, has a ribbon of colour `V`. -/
theorem mem_colours_figure_of_isotopic_closure {V : C}
    {T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : IsotopicB T.closure E)
    {D Λ : RibbonGraphB.Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.figure = E.figure) (hiso : D.Isomorphic Λ) : V ∈ Λ.figure.colours := by
  rw [← hiso.colours_eq, hD]
  exact strandColours_subset_colours_figure E (h.strandColours_eq ▸ mem_strandColours_closure T)

/-- All the ribbons of the closure of a strand of colour `U` have the colour `U`. -/
theorem colours_figure_closure_id_subset (U : C) :
    (RibbonDiagramB.id (FreeMonoidalCategory.of (U, true)) :
      RibbonDiagramB C _ _).closure.figure.colours ⊆ {U} := by
  rintro V ⟨z, hz, rfl⟩
  rw [paint_figure_closure _ _ (paint_figure_id U U true)] at hz
  obtain ⟨-, -, h⟩ := hz
  exact h

end RibbonDiagramB
