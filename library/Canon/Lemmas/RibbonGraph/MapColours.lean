import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Skein.Module.RibbonCoefficients

/-!
# Colours carried along a functor

A functor that carries the tensor product, the unit and the right duals to those of its target
on objects, as the embedding of a braided category into its centre does, carries figures and
colourings of one category to those of the other.

## Main definitions

* `LatticeConjectures.Skein.IsStrictOnObjects`: the condition on the functor.
* `LatticeConjectures.Skein.mapFigure`, `LatticeConjectures.Skein.mapSpaceFigure`: figures with
  the colours carried along.
* `LatticeConjectures.Skein.mapColouring`, `LatticeConjectures.Skein.mapColours`: colourings and
  diagrams with the colours carried along.

## Main results

* `LatticeConjectures.Skein.figure_mapColours`: the figure of a carried diagram.
* `LatticeConjectures.Skein.mapFigure_image`: the image in a manifold commutes with carrying the
  colours along.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

universe v u v' u'

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A functor that carries tensor products, the unit and right duals to those of its target, as
equalities of objects. -/
structure IsStrictOnObjects (F : C ⥤ V) : Prop where
  obj_unit : F.obj (𝟙_ C) = 𝟙_ V
  obj_tensor : ∀ X Y : C, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y
  obj_dual : ∀ X : C, F.obj (Xᘁ) = (F.obj X)ᘁ

variable (F : C ⥤ V)

/-- A figure of a manifold with the colours carried along the functor. -/
def mapFigure (T : ManifoldFigure C I M) : ManifoldFigure V I M :=
  ((fun z => ⟨z.1, z.2.1, z.2.2.1, F.obj z.2.2.2⟩) '' T.1,
    (fun w => (w.1, F.mapArrow.obj w.2)) '' T.2)

/-- A figure of space with the colours carried along the functor. -/
def mapSpaceFigure (T : Figure C) : Figure V :=
  ((fun z => (z.1, z.2.1, z.2.2.1, F.obj z.2.2.2)) '' T.1,
    (fun w => (w.1, F.mapArrow.obj w.2)) '' T.2)

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- Carrying the colours along commutes with the image in a manifold. -/
theorem mapFigure_image (ψ : ℝ × ℝ × ℝ → M) (T : Figure C) :
    mapFigure F (Figure.image I ψ T) = Figure.image I ψ (mapSpaceFigure F T) := by
  refine Prod.ext ?_ ?_
  · simp only [mapFigure, mapSpaceFigure, Figure.image, image_image]
  · ext w
    constructor
    · rintro ⟨⟨w₁, a⟩, ⟨w₀, hw₀, rfl, hs⟩, rfl⟩
      exact ⟨_, mem_image_of_mem _ hw₀, rfl, hs⟩
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, h, hs⟩
      obtain ⟨w₁, a⟩ := w
      obtain rfl : a = F.mapArrow.obj w₀.2 := h
      exact ⟨(w₁, w₀.2), ⟨w₀, hw₀, rfl, hs⟩, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- Carrying the colours along commutes with maps of space. -/
theorem mapSpaceFigure_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    mapSpaceFigure F (T.map h) = (mapSpaceFigure F T).map h := by
  simp only [mapSpaceFigure, Figure.map, image_image]

/-- A framed coloured point of the square with the colour carried along. -/
def mapPt (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool :=
  (a.1, a.2.1, F.obj a.2.2.1, a.2.2.2)

variable {F} (hF : IsStrictOnObjects F)

include hF in
/-- The functor carries products of lists to products of lists. -/
theorem IsStrictOnObjects.obj_tensorList :
    ∀ L : List C, F.obj (tensorList L) = tensorList (L.map F.obj)
  | [] => hF.obj_unit
  | [_] => rfl
  | X :: Y :: L => by
    rw [tensorList, hF.obj_tensor, IsStrictOnObjects.obj_tensorList (Y :: L)]
    rfl

include hF in
/-- The functor carries the objects at the bases of coupons to those of the carried colours. -/
theorem IsStrictOnObjects.obj_baseColour (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C)
    (c : Fin Γ.coupons) (top : Bool) :
    F.obj (Γ.baseColour col c top) = Γ.baseColour (F.obj ∘ col) c top := by
  rw [baseColour, baseColour, hF.obj_tensorList, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, legColour]
  split
  · rfl
  · exact hF.obj_dual _

/-- A colouring with the colours carried along the functor. -/
def mapColouring {Γ : RibbonGraphB} (K : Γ.Colouring C) : Γ.Colouring V where
  ribbon := F.obj ∘ K.ribbon
  coupon c := eqToHom (hF.obj_baseColour Γ K.ribbon c false).symm ≫ F.map (K.coupon c) ≫
    eqToHom (hF.obj_baseColour Γ K.ribbon c true)

/-- The colour of a coupon of a carried colouring is the carried colour, as an arrow. -/
theorem mapColouring_arrow {Γ : RibbonGraphB} (K : Γ.Colouring C) (c : Fin Γ.coupons) :
    Arrow.mk ((mapColouring hF K).coupon c) = F.mapArrow.obj (Arrow.mk (K.coupon c)) :=
  arrow_mk_eqToHom_comp _ _ _

/-- A coloured ribbon diagram with its colours carried along a functor. -/
def mapColours (hF : IsStrictOnObjects F) {A B : Boundary C} {A' B' : Boundary V}
    (hA : A'.pts = mapPt F '' A.pts) (hB : B'.pts = mapPt F '' B.pts) (T : Diagram A B) :
    Diagram A' B' where
  graph := T.graph
  colouring := mapColouring hF T.colouring
  strand := T.strand
  framing := T.framing
  plaque := T.plaque
  boundary_covered top a ha := by
    obtain ⟨a, ha', rfl⟩ : a ∈ mapPt F '' (if top then B else A).pts := by
      cases top
      · exact hA.le ha
      · exact hB.le ha
    exact T.boundary_covered top a ha'
  plaque_upward := T.plaque_upward
  strand_contDiff := T.strand_contDiff
  framing_contDiff := T.framing_contDiff
  plaque_contDiff := T.plaque_contDiff
  framing_independent := T.framing_independent
  plaque_immersion := T.plaque_immersion
  annular_periodic := T.annular_periodic
  strand_injective := T.strand_injective
  plaque_injective := T.plaque_injective
  strand_plaque := T.strand_plaque
  legs_attached := T.legs_attached
  strand_mem_openCube := T.strand_mem_openCube
  plaque_mem_openCube := T.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := T.free_end b hb
    refine ⟨top, mapPt F a, ?_, congrArg F.obj h1, h2, h3⟩
    cases top
    · exact hA.ge (mem_image_of_mem _ ha)
    · exact hB.ge (mem_image_of_mem _ ha)

variable (hF : IsStrictOnObjects F) {A B : Boundary C} {A' B' : Boundary V}
  (hA : A'.pts = mapPt F '' A.pts) (hB : B'.pts = mapPt F '' B.pts)

/-- The carried diagram has the same ribbons and coupons with carried colours. -/
theorem figure_mapColours (T : Diagram A B) :
    (mapColours hF hA hB T).figure = mapSpaceFigure F T.figure := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · ext w
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨c, rfl⟩, Prod.ext rfl (mapColouring_arrow hF T.colouring c).symm⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, Prod.ext rfl (mapColouring_arrow hF T.colouring c)⟩

end LatticeConjectures.Skein
