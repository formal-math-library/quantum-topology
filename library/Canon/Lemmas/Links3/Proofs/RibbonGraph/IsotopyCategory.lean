/-
Two categories of isotopy classes of ribbon graphs.
-/
import Canon.Lemmas.Links3.Proofs.Category.LinearExtensionSubcategory
import Canon.Lemmas.Links3.Proofs.RibbonGraph.ClosedClasses
import Canon.Lemmas.Links3.Proofs.RibbonGraph.DiagramClasses
import Canon.Lemmas.Links3.Proofs.RibbonGraph.RibbonGraphCategory
import Canon.Lemmas.Links3.RibbonGraph.SquareClasses
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StackedClass

/-!
# Two categories of isotopy classes of ribbon graphs

The morphisms of `Canon.RibbonIsotopyCategory` are the isotopy classes of coloured ribbon graphs
over a surface, those of the official category `Published3.RibbonIsotopyCat` likewise over an open
subset of an oriented surface.  The two are compared for the plane and the open square, for colours
in a ribbon category, on the sets of points that form a row.  A ribbon graph between rows is
projected to a sliced diagram, and this is drawn over the square.  So isotopic graphs go to isotopic
graphs and stacks to stacks, and every ribbon graph over the square between rows is attained up to
isotopy.  Closed ribbon graphs are isotopic in the one sense exactly when they are in the other.

## Main results

* `Published3.Links.IsotopyCategory.exists_full_functor`
* `Published3.Links.IsotopyCategory.exists_full_linear_functor`: linear combinations.
-/

noncomputable section

open CategoryTheory RibbonGraphB RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon (CouponColour RibbonCategory RibbonDiagramCategory RibbonIsotopyCategory SkeinDiagram
  SkeinObject TangleEnd)
open Canon.RibbonGraphCategory (IsClassOf IsRow rowEnds)
open Canon.Skein.RibbonLevel (eq_of_isClassOf existsUnique_isClassOf exists_isClassOf_diagram
  isClassOf_stack)
open Canon.SlicedTangle (DiagramCategory)
open Published3.RibbonIsotopyCat (mk of)
open scoped Manifold

universe w v u

namespace Published3.Links.IsotopyCategory

/-- Morphisms that a relation assigns to the morphisms of a category, with composites assigned to
composites and every morphism assigned, form a functor. -/
def relationFunctor {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (o : 𝒞 → 𝒟)
    (R : ∀ {X Y : 𝒞}, (X ⟶ Y) → (o X ⟶ o Y) → Prop)
    (h : ∀ {X Y : 𝒞} (f : X ⟶ Y), ∃! g, R f g) (hs : ∀ {X Y : 𝒞} (g : o X ⟶ o Y), ∃ f, R f g)
    (hc : ∀ {X Y Z : 𝒞} {f : X ⟶ Y} {f' : Y ⟶ Z} {g g'}, R f g → R f' g' → R (f ≫ f') (g ≫ g')) :
    𝒞 ⥤ 𝒟 where
  obj := o
  map f := (h f).choose
  map_id X := by
    obtain ⟨f, hf⟩ := hs (𝟙 (o X))
    simpa using (h f).unique (by simpa using hc (h (𝟙 X)).choose_spec.1 hf) hf
  map_comp f g := ((h (f ≫ g)).choose_spec.2 _ (hc (h f).choose_spec.1 (h g).choose_spec.1)).symm

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] {s t r : List (TangleEnd V)}

/-! ### Drawings of sliced diagrams -/

/-- The ribbon graph `D` over the square is a drawing of the class `c` of sliced diagrams: of one of
the expressions in elementary ribbon graphs that give this class. -/
def Draws (c : (⟨s⟩ : DiagramCategory V (CouponColour V)) ⟶ ⟨t⟩)
    (D : Diagram (boundary (nest s)) (boundary (nest t))) : Prop :=
  ∃ E : RibbonDiagramB V (nest s) (nest t),
    sliced E = eqToHom (line_nest s) ≫ c ≫ eqToHom (line_nest t).symm ∧ D.figure = E.figure

/-- Sliced diagrams have drawings. -/
theorem exists_draws (c : (⟨s⟩ : DiagramCategory V (CouponColour V)) ⟶ ⟨t⟩) :
    ∃ D, Draws c D := by
  obtain ⟨E, hE⟩ := RibbonGraphCategory.sliced_surjective s t
    (eqToHom (line_nest s) ≫ c ≫ eqToHom (line_nest t).symm)
  exact (isDrawn E).imp fun D hD => ⟨E, hE, hD⟩

/-- Drawings can be deformed into each other exactly when they draw one class. -/
theorem Draws.isDeformableTo_iff {c c' : (⟨s⟩ : DiagramCategory V (CouponColour V)) ⟶ ⟨t⟩}
    {D D' : Diagram (boundary (nest s)) (boundary (nest t))} (h : Draws c D) (h' : Draws c' D') :
    D.IsDeformableTo D' ↔ c = c' := by
  obtain ⟨E, hE, hD⟩ := h
  obtain ⟨E', hE', hD'⟩ := h'
  rw [← FurtherNotions.RibbonPresentation.isotopicB_iff_isDeformableTo hD hD',
    ← SharedLemmasB.sliced_eq_iff, hE, hE', cancel_epi, cancel_mono]

/-- Every ribbon graph between rows can be deformed into a drawing. -/
theorem exists_draws_isDeformableTo (D : Diagram (boundary (nest s)) (boundary (nest t))) :
    ∃ (c : (⟨s⟩ : DiagramCategory V (CouponColour V)) ⟶ ⟨t⟩) (D' : Diagram _ _),
      Draws c D' ∧ D'.IsDeformableTo D := by
  obtain ⟨E, D', hD', h⟩ := D.exists_isDeformableTo_drawn
  exact ⟨eqToHom (line_nest s).symm ≫ sliced E ≫ eqToHom (line_nest t), D', ⟨E, by simp, hD'⟩,
    h.symm⟩

/-- Stacks of drawings draw composites. -/
theorem Draws.stack {c : (⟨s⟩ : DiagramCategory V (CouponColour V)) ⟶ ⟨t⟩}
    {c' : (⟨t⟩ : DiagramCategory V (CouponColour V)) ⟶ ⟨r⟩} {D D' D''} (h : Draws c D)
    (h' : Draws c' D') (hs : D.IsStack D' D'') : Draws (c ≫ c') D'' := by
  obtain ⟨E, hE, hD⟩ := h
  obtain ⟨E', hE', hD'⟩ := h'
  refine ⟨E.comp E', ?_, ?_⟩
  · show sliced E ≫ sliced E' = _
    simp [hE, hE']
  · have e : D''.figure = D.figure.map (squeeze false) ⊔ D'.figure.map (squeeze true) :=
      Prod.ext hs.1 hs.2
    rw [e, hD, hD']
    rfl

/-! ### Ribbon graphs between rows of points -/

variable {X Y Z : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}

/-- The ribbon graph `D` over the square shows the ribbon graph `T` over the plane: a ribbon graph
isotopic to `T` is projected to a sliced diagram that `D` is a drawing of. -/
def Shows (T : SkeinDiagram X Y)
    (D : Diagram (boundary (nest (rowEnds X))) (boundary (nest (rowEnds Y)))) : Prop :=
  ∃ c, IsClassOf c T ∧ Draws c D

/-- Ribbon graphs that show isotopic ribbon graphs can be deformed into each other. -/
theorem Shows.isDeformableTo (hX : IsRow X) (hY : IsRow Y) {T T' : SkeinDiagram X Y} {D D'}
    (h : Shows T D) (h' : Shows T' D') (hT : T.IsIsotopic T') : D.IsDeformableTo D' := by
  obtain ⟨c, ⟨U, d, hU, hd, hc⟩, hD⟩ := h
  obtain ⟨c', hc', hD'⟩ := h'
  exact (hD.isDeformableTo_iff hD').2
    (eq_of_isClassOf hX hY ⟨U, d, (hT.symm).trans _ _ _ hU, hd, hc⟩ hc')

/-- The rows of points of the plane as a full subcategory. -/
abbrev Rows (V : Type u) [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] : Type _ :=
  ObjectProperty.FullSubcategory fun X : RibbonIsotopyCategory V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) =>
    IsRow (V := V) X.as

/-- The morphism `g` is that of a ribbon graph over the square that shows one with the class `f`. -/
def Corresponds {X Y : Rows V} (f : X ⟶ Y)
    (g : of (boundary (nest (rowEnds (V := V) X.obj.as))).toSurface ⟶
      of (boundary (nest (rowEnds (V := V) Y.obj.as))).toSurface) : Prop :=
  ∃ (T : SkeinDiagram (V := V) X.obj.as Y.obj.as) (D : Diagram _ _),
    Shows T D ∧ RibbonIsotopyCategory.mk T = f.hom ∧ mk D.toSurface = g

/-- Every class of ribbon graphs between rows is shown by one class over the square. -/
theorem existsUnique_corresponds {X Y : Rows V} (f : X ⟶ Y) : ∃! g, Corresponds f g := by
  obtain ⟨T, hT⟩ := RibbonIsotopyCategory.exists_mk_eq f.hom
  obtain ⟨c, hc, -⟩ := existsUnique_isClassOf X.property Y.property T
  obtain ⟨D, hD⟩ := exists_draws c
  refine ⟨mk D.toSurface, ⟨T, D, ⟨c, hc, hD⟩, hT, rfl⟩, ?_⟩
  rintro _ ⟨T', D', hD', hT', rfl⟩
  exact SquareClasses.mk_eq_mk_iff.2 (hD'.isDeformableTo X.property Y.property ⟨c, hc, hD⟩
    (DiagramClasses.mk_eq_mk_iff.1 (hT'.trans hT.symm)))

/-- Every class over the square between rows shows a class over the plane. -/
theorem exists_corresponds {X Y : Rows V}
    (g : of (boundary (nest (rowEnds (V := V) X.obj.as))).toSurface ⟶
      of (boundary (nest (rowEnds (V := V) Y.obj.as))).toSurface) :
    ∃ f : X ⟶ Y, Corresponds f g := by
  obtain ⟨D, rfl⟩ := SquareClasses.exists_mk_eq g
  obtain ⟨c, D', h, hD⟩ := exists_draws_isDeformableTo D
  obtain ⟨T, hT⟩ := exists_isClassOf_diagram X.property Y.property c
  exact ⟨ObjectProperty.homMk (RibbonIsotopyCategory.mk T), T, D', ⟨c, hT, h⟩, rfl,
    SquareClasses.mk_eq_mk_iff.2 hD⟩

variable (V) in
/-- The functor that sends the class of a ribbon graph over the plane between rows of points to that
of each ribbon graph over the square that shows it. -/
def functor : Rows V ⥤ RibbonIsotopyCat openSquareOpens V :=
  relationFunctor (fun X => of (boundary (nest (rowEnds (V := V) X.obj.as))).toSurface)
    (fun f g => Corresponds f g) existsUnique_corresponds exists_corresponds (by
      rintro X Y Z f f' _ _ ⟨T, D, ⟨c, hc, h⟩, hT, rfl⟩ ⟨T', D', ⟨c', hc', h'⟩, hT', rfl⟩
      obtain ⟨U, hU⟩ := T.exists_isStack T'
      obtain ⟨D'', hD⟩ := D.exists_isStack D'
      exact ⟨U, D'', ⟨c ≫ c', isClassOf_stack X.property Y.property hU hc hc', h.stack h' hD⟩,
        (RibbonIsotopyCategory.mk_comp_mk hU).symm.trans (congrArg₂ _ hT hT'),
        (SquareClasses.mk_comp_mk hD).symm⟩)

/-- The functor is given by the ribbon graphs that show each other. -/
theorem functor_map_eq_iff {X Y : Rows V} {f : X ⟶ Y} {g} :
    (functor V).map f = g ↔ Corresponds f g := by
  refine ⟨?_, fun h => ((existsUnique_corresponds f).choose_spec.2 g h).symm⟩
  rintro rfl
  exact (existsUnique_corresponds f).choose_spec.1

/-- The functor is full. -/
instance full_functor : (functor V).Full where
  map_surjective g := (exists_corresponds g).imp fun _ h => functor_map_eq_iff.2 h

variable (V) in
/-- The row without points. -/
def emptyRow : Rows V :=
  ⟨RibbonIsotopyCategory.obj (SkeinObject.noPoints V), fun i => i.elim0, fun i => i.elim0⟩

/-- Isotopy classes of closed ribbon graphs over the plane are those over the square. -/
theorem bijective_functor_map_emptyRow :
    Function.Bijective ((functor V).map : (emptyRow V ⟶ emptyRow V) → _) := by
  refine ⟨fun f g h => ?_, (functor V).map_surjective⟩
  obtain ⟨T, D, ⟨c, hc, hD⟩, hT, hDf⟩ := functor_map_eq_iff.1 h
  obtain ⟨T', D', ⟨c', hc', hD'⟩, hT', hDg⟩ := functor_map_eq_iff.1 (rfl : (functor V).map g = _)
  obtain rfl := (hD.isDeformableTo_iff hD').1 (SquareClasses.mk_eq_mk_iff.1 (hDf.trans hDg.symm))
  refine ObjectProperty.hom_ext _ (hT.symm.trans (Eq.trans ?_ hT'))
  exact DiagramClasses.mk_eq_mk_iff.2 (ClosedClasses.isIsotopic_of_isClassOf hc hc')

/-- **Two categories of isotopy classes of ribbon graphs.**  On the rows of points of the plane
there is a full functor from the one category to the other, for the open square.  It sends the class
of a ribbon graph to that of each ribbon graph over the square that shows it.  On the classes of
closed ribbon graphs it is bijective. -/
theorem exists_full_functor : ∃ F : ObjectProperty.FullSubcategory
      (fun X : RibbonIsotopyCategory V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) => IsRow (V := V) X.as) ⥤
        RibbonIsotopyCat openSquareOpens V,
    F.Full ∧ Function.Bijective (F.map : (emptyRow V ⟶ emptyRow V) → _) ∧
      ∀ (X Y : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (hX : IsRow X) (hY : IsRow Y)
        (T : SkeinDiagram X Y) (D : Diagram _ _), Shows T D →
          HEq (F.map (ObjectProperty.homMk (X := ⟨.obj X, hX⟩) (Y := ⟨.obj Y, hY⟩)
            (RibbonIsotopyCategory.mk T))) (mk D.toSurface) :=
  ⟨functor V, full_functor, bijective_functor_map_emptyRow, fun _ _ _ _ T D h =>
    heq_of_eq (functor_map_eq_iff.2 ⟨T, D, h, rfl, rfl⟩)⟩

/-- **Two categories of linear combinations of ribbon graphs.**  On the rows of points of the plane
there is a full functor from the category of linear combinations of isotopy classes to that for the
open square, given by the ribbon graphs that show each other. -/
theorem exists_full_linear_functor (k : Type w) [CommRing k] : ∃ F : ObjectProperty.FullSubcategory
      (fun X : RibbonDiagramCategory k V (𝓡 2) (EuclideanSpace ℝ (Fin 2)) =>
        IsRow (V := V) X.obj.as) ⥤ Free k (RibbonIsotopyCat openSquareOpens V),
    F.Full ∧ ∀ (X Y : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (hX : IsRow X) (hY : IsRow Y)
      (T : SkeinDiagram X Y) (D : Diagram _ _), Shows T D →
        HEq (F.map (ObjectProperty.homMk (X := ⟨RibbonDiagramCategory.obj k X, hX⟩)
          (Y := ⟨RibbonDiagramCategory.obj k Y, hY⟩) (RibbonDiagramCategory.mk k T)))
            ((Free.embedding k _).map (mk D.toSurface)) :=
  ⟨LinearExtension.liftSubcategory k (functor V),
    LinearExtension.full_liftSubcategory k (functor V), fun _ _ _ _ T D h =>
      heq_of_eq ((LinearExtension.mapCombination_ofHom (functor V) _).trans
        (congrArg (Free.embedding k _).map (functor_map_eq_iff.2 ⟨T, D, h, rfl, rfl⟩)))⟩

end Published3.Links.IsotopyCategory
