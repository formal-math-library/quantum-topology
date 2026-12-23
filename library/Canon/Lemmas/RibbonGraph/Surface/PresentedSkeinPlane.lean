/-
The skein category of a presented ribbon category: its objects and its diagrams over every
surface and over the plane, the functor that enlarges the set of generating colours, and
morphisms that are not zero.
-/
import Canon.Lemmas.RibbonGraph.Surface.PresentedSkein
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane
import Canon.Lemmas.RibbonGraph.Surface.SkeinWeight
import Canon.Lemmas.RibbonGraph.Surface.Verticals
import Canon.Lemmas.RibbonGraph.Surface.Empty
import Canon.Lemmas.RibbonDiagram.ClosureFigure

/-!
# Objects, diagrams and values of the skein category of a presentation

## Main definitions

* `RibbonGraphB.PresentedSkeinCat.ofSubset`: the functor of skein categories for a larger set of
  generating colours.

## Main statements

* `RibbonGraphB.SurfaceBoundary.isUpwardIn_single_iff`,
  `RibbonGraphB.SurfaceDiagram.isColouredIn_vertical_iff`: a single framed point is an object,
  and the vertical ribbon over it a diagram, exactly when its colour is a generating colour,
  the point being directed upwards.
* `RibbonGraphB.PresentedSkeinCat.proj_map_eq_zero_iff`: the morphisms set to zero are the
  combinations of composites of relators.
* `RibbonGraphB.PresentedSkeinCat.homMk_ne_zero_of_coupons`,
  `RibbonGraphB.PresentedSkeinCat.id_ne_zero_of_lines`: with coefficients in graded lines the
  diagrams without coupons and the identities are not zero.
* `RibbonGraphB.PresentedSkeinCat.homMk_twist_eq_smul_id`: over the plane the twisted ribbon of a
  generating colour on which the twist is a multiple of the identity is that multiple of the
  identity.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-! ### Objects -/

section Objects

variable {G G' : Set C} {U : Opens M}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The boundary with a single framed point is coloured by `G` and directed upwards exactly when
the colour of the point lies in `G` and its direction is `+`. -/
theorem SurfaceBoundary.isUpwardIn_single_iff (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)
    (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0) (V : C) (d : Bool) :
    (SurfaceBoundary.single U ξ hξ hv V d).IsUpwardIn G ↔ V ∈ G ∧ d = true := by
  constructor
  · intro h
    exact h (ξ, V, d) rfl
  · rintro h a rfl
    exact h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The boundary with no point is coloured by every set of colours and directed upwards. -/
theorem SurfaceBoundary.isUpwardIn_empty (U : Opens M) (G : Set C) :
    (SurfaceBoundary.empty U C).IsUpwardIn G :=
  fun _ h => absurd h (notMem_empty _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A boundary coloured by the empty set of colours has no point. -/
theorem SurfaceBoundary.isUpwardIn_empty_set_iff (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    X.IsUpwardIn (∅ : Set C) ↔ X.pts = ∅ := by
  constructor
  · intro h
    exact eq_empty_of_forall_notMem fun a ha => (h a ha).1
  · intro h a ha
    rw [h] at ha
    exact absurd ha (notMem_empty _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A boundary coloured by `G` and directed upwards is coloured by every larger set. -/
theorem SurfaceBoundary.IsUpwardIn.mono (h : G ⊆ G') {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hX : X.IsUpwardIn G) : X.IsUpwardIn G' :=
  fun a ha => ⟨h (hX a ha).1, (hX a ha).2⟩

end Objects

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Over an open subset of the plane that contains the open square, the point at the centre of
the square, with a colour of `G` and the direction `+`, is a boundary coloured by `G` and
directed upwards. -/
theorem isUpwardIn_boundary_of {U : Opens (ℝ × ℝ)} {G : Set C} (hle : openSquareOpens ≤ U)
    {V : C} (hV : V ∈ G) :
    ((RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))).toSurface.inclusion
      hle).IsUpwardIn G := by
  rintro _ ⟨a, rfl, rfl⟩
  exact ⟨hV, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Over an open subset of the plane that contains the open square, the two points of the row
of two signed colours, with colours of `G` and the direction `+`, form a boundary coloured by
`G` and directed upwards. -/
theorem isUpwardIn_boundary_tensor {U : Opens (ℝ × ℝ)} {G : Set C} (hle : openSquareOpens ≤ U)
    {V W : C} (hV : V ∈ G) (hW : W ∈ G) :
    ((RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true) ⊗
      FreeMonoidalCategory.of (W, true))).toSurface.inclusion hle).IsUpwardIn G := by
  rintro _ ⟨a, (⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩), rfl⟩
  · exact ⟨hV, rfl⟩
  · exact ⟨hW, rfl⟩

/-- The figure of the crossing of two ribbons of the colour `V` is the figure of the crossing
of two ribbons of another colour, painted with `V`. -/
theorem _root_.RibbonDiagramB.paint_figure_crossing (V X : C) (d d' : Bool) :
    (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, d))
      (FreeMonoidalCategory.of (V, d')) : RibbonDiagramB C _ _).figure =
      Figure.paint V (RibbonDiagramB.crossing (FreeMonoidalCategory.of (X, d))
        (FreeMonoidalCategory.of (X, d')) : RibbonDiagramB C _ _).figure := by
  simp only [RibbonDiagramB.figure, RibbonDiagramB.boundary, Boundary.braidFigure,
    Boundary.tubeFigure, Figure.paint_sup, Figure.paint_map, RibbonDiagramB.paint_cylinder_point]

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-! ### Diagrams -/

section Diagrams

variable {G G' : Set C} {U : Opens M}

/-- The diagram of one vertical ribbon is coloured by `G` exactly when the colour of the ribbon
lies in `G`. -/
theorem SurfaceDiagram.isColouredIn_vertical_iff (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)
    (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0) (V : C) (d : Bool) :
    (SurfaceDiagram.vertical U ξ hξ hv V d).IsColouredIn G ↔ V ∈ G :=
  ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The diagram with no ribbon and no coupon is coloured by every set of colours. -/
theorem SurfaceDiagram.isColouredIn_empty (U : Opens M) (G : Set C) :
    (SurfaceDiagram.empty (C := C) U).IsColouredIn G :=
  fun r => r.elim0

/-- A diagram coloured by `G` is coloured by every larger set. -/
theorem SurfaceDiagram.IsColouredIn.mono (h : G ⊆ G') {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {T : SurfaceDiagram U X Y} (hT : T.IsColouredIn G) : T.IsColouredIn G' :=
  fun r => h (hT r)

namespace PresentedQuiver

/-- Every boundary coloured by `G` and directed upwards has a diagram of vertical ribbons that
is coloured by `G`. -/
theorem exists_isVertical (X : PresentedQuiver U G) : ∃ E : X ⟶ X, E.1.IsVertical := by
  obtain ⟨E, hE⟩ := SurfaceDiagram.exists_isVertical X.1
  exact ⟨⟨E, hE.isColouredIn fun a ha => (X.2 a ha).1⟩, hE⟩

/-- A boundary coloured by `G` and directed upwards, as a boundary coloured by a larger set
`G'`. -/
def ofSubset (h : G ⊆ G') (X : PresentedQuiver U G) : PresentedQuiver U G' :=
  ⟨X.1, X.2.mono h⟩

/-- A diagram coloured by `G`, as a diagram coloured by a larger set `G'`. -/
def homOfSubset (h : G ⊆ G') {X Y : PresentedQuiver U G} (T : X ⟶ Y) :
    ofSubset h X ⟶ ofSubset h Y :=
  ⟨T.1, T.2.mono h⟩

end PresentedQuiver

end Diagrams

namespace PresentedSkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-! ### The morphisms set to zero -/

section Ideal

variable {U : Opens M} {G : Set C}

/-- A morphism of the category of the diagrams coloured by `G` is zero in the skein category of
the presentation exactly when it is a linear combination of composites of relators with
arbitrary morphisms. -/
theorem proj_map_eq_zero_iff {P Q : PresentedRibbonCat k U G} (f : P ⟶ Q) :
    (proj k hθ U G).map f = 0 ↔
      f ∈ relatorIdeal k (PresentedRibbonCat.of k) (presentedSkeinRelators k θ U G) P Q := by
  have h0 : (proj k hθ U G).map (0 : P ⟶ Q) = 0 := Functor.map_zero _ _ _
  rw [← h0]
  refine (CategoryTheory.Quotient.functor_map_eq_iff
    (relatorRel k (PresentedRibbonCat.of k) (presentedSkeinRelators k θ U G)) f 0).trans ?_
  unfold relatorRel
  rw [sub_zero]

end Ideal

/-! ### A larger set of generating colours -/

section Subset

variable {U : Opens M} {G G' : Set C}

/-- The functor of skein categories for a larger set `G'` of generating colours: a boundary
coloured by `G` goes to the same boundary, and the morphism of a diagram coloured by `G` to the
morphism of the same diagram. -/
def ofSubset (h : G ⊆ G') : PresentedSkeinCat k hθ U G ⥤ PresentedSkeinCat k hθ U G' :=
  lift k hθ (fun X => obj k hθ (X.ofSubset h))
    (fun T => homMk k hθ (PresentedQuiver.homOfSubset h T))
    (fun hh => homMk_eq_of_isomorphic k hθ hh) (fun hh => homMk_comp_homMk k hθ hh)
    (fun hh => homMk_eq_id k hθ hh)
    (fun a T hh => sum_smul_homMk_eq_zero k hθ a (fun i => PresentedQuiver.homOfSubset h (T i)) hh)

/-- The functor for a larger set of generating colours keeps the boundaries. -/
theorem ofSubset_obj (h : G ⊆ G') (X : PresentedQuiver U G) :
    (ofSubset k hθ h).obj (obj k hθ X) = obj k hθ (X.ofSubset h) :=
  rfl

/-- The functor for a larger set of generating colours sends the morphism of a diagram to the
morphism of the same diagram. -/
theorem ofSubset_map_homMk (h : G ⊆ G') {X Y : PresentedQuiver U G} (T : X ⟶ Y) :
    (ofSubset k hθ h).map (homMk k hθ T) = homMk k hθ (PresentedQuiver.homOfSubset h T) :=
  lift_map_homMk k hθ (fun X => obj k hθ (X.ofSubset h))
    (fun T => homMk k hθ (PresentedQuiver.homOfSubset h T))
    (fun hh => homMk_eq_of_isomorphic k hθ hh) (fun hh => homMk_comp_homMk k hθ hh)
    (fun hh => homMk_eq_id k hθ hh)
    (fun a T hh => sum_smul_homMk_eq_zero k hθ a (fun i => PresentedQuiver.homOfSubset h (T i)) hh)
    T

/-- The functor for a larger set of generating colours is additive. -/
theorem ofSubset_additive (h : G ⊆ G') : (ofSubset k hθ (U := U) h).Additive :=
  lift_additive k hθ (fun X => obj k hθ (X.ofSubset h))
    (fun T => homMk k hθ (PresentedQuiver.homOfSubset h T))
    (fun hh => homMk_eq_of_isomorphic k hθ hh) (fun hh => homMk_comp_homMk k hθ hh)
    (fun hh => homMk_eq_id k hθ hh)
    (fun a T hh => sum_smul_homMk_eq_zero k hθ a (fun i => PresentedQuiver.homOfSubset h (T i)) hh)

/-- The functor for a larger set of generating colours is linear. -/
theorem ofSubset_linear (h : G ⊆ G') :
    haveI := ofSubset_additive k hθ (U := U) h
    (ofSubset k hθ (U := U) h).Linear k :=
  lift_linear k hθ (fun X => obj k hθ (X.ofSubset h))
    (fun T => homMk k hθ (PresentedQuiver.homOfSubset h T))
    (fun hh => homMk_eq_of_isomorphic k hθ hh) (fun hh => homMk_comp_homMk k hθ hh)
    (fun hh => homMk_eq_id k hθ hh)
    (fun a T hh => sum_smul_homMk_eq_zero k hθ a (fun i => PresentedQuiver.homOfSubset h (T i)) hh)

end Subset

/-! ### Morphisms that are not zero -/

section NeZero

variable {U : Opens M} {G : Set C}

/-- A diagram coloured by `G` whose morphism in the skein category of all colours is not zero
gives a morphism of the skein category of the presentation that is not zero. -/
theorem homMk_ne_zero_of_skein {X Y : PresentedQuiver U G} (T : X ⟶ Y)
    (h : SkeinCat.homMk k θ T.1 ≠ 0) : homMk k hθ T ≠ 0 := by
  intro e
  apply h
  have := toSkein_additive k hθ U G
  rw [← toSkein_map_homMk k hθ T, e]
  exact Functor.map_zero _ _ _

/-- An object of the skein category of the presentation whose identity in the skein category of
all colours is not zero has an identity that is not zero. -/
theorem id_ne_zero_of_skein (P : PresentedSkeinCat k hθ U G)
    (h : 𝟙 ((toSkein k hθ U G).obj P) ≠ 0) : 𝟙 P ≠ 0 := by
  intro e
  apply h
  have := toSkein_additive k hθ U G
  rw [← (toSkein k hθ U G).map_id, e]
  exact Functor.map_zero _ _ _

/-- Over a non-zero ring of coefficients, the identities of the skein category of the empty
surface, for any set of generating colours, are not zero. -/
theorem id_ne_zero_of_bot [Nontrivial k] (P : PresentedSkeinCat k hθ (⊥ : Opens M) G) :
    𝟙 P ≠ 0 :=
  id_ne_zero_of_skein k hθ P (SkeinCat.id_ne_zero_of_bot k θ _)

/-- The diagram with no ribbon and no coupon gives the identity of the object with no point,
for every set of generating colours. -/
theorem homMk_empty_eq_id (hX : (SurfaceBoundary.empty U C).IsUpwardIn G)
    (hc : (SurfaceDiagram.empty (C := C) U).IsColouredIn G) :
    homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩) ⟨SurfaceDiagram.empty U, hc⟩ =
      𝟙 (obj k hθ ⟨_, hX⟩) := by
  refine homMk_eq_id k hθ (X := ⟨_, hX⟩) (E := ⟨_, hc⟩) ?_
  change (SurfaceDiagram.empty (C := C) U).IsVertical
  unfold SurfaceDiagram.IsVertical
  rw [SurfaceDiagram.figure_empty]
  refine Prod.ext ?_ rfl
  ext z
  simp [SurfaceBoundary.cylinder, SurfaceBoundary.empty]

end NeZero

/-! ### Coefficients in graded lines -/

section Lines

open CategoryTheory.SphericalStructureSanity

variable {Γ : Type} [CommGroup Γ] {ϑ : 𝟭 (Ln (ZMod 2) Γ) ≅ 𝟭 (Ln (ZMod 2) Γ)}
  (hϑ : TensorCat.IsRibbon ϑ) {W : Opens M}
  {G : Set (Ln (ZMod 2) Γ)}

/-- With coefficients in graded lines over the field with two elements, the identities of the
skein category of a presentation are not zero, over every surface. -/
theorem id_ne_zero_of_lines (P : PresentedSkeinCat (ZMod 2) hϑ W G) : 𝟙 P ≠ 0 :=
  id_ne_zero_of_skein (ZMod 2) hϑ P (SkeinCat.id_ne_zero_of_lines ϑ _)

/-- With coefficients in graded lines over the field with two elements, the morphism of a
diagram without coupons is not zero in the skein category of a presentation. -/
theorem homMk_ne_zero_of_coupons {X Y : PresentedQuiver W G} (T : X ⟶ Y)
    (hT : T.1.graph.coupons = 0) : homMk (ZMod 2) hϑ T ≠ 0 :=
  homMk_ne_zero_of_skein (ZMod 2) hϑ T
    (SkeinCat.homMk_ne_zero_of_weight ϑ T.1 (T.1.weight_eq_one_of_coupons hT))

omit [BraidedCategory C] [Preadditive C] in
/-- The weight of a diagram over a surface is zero exactly when one of its coupons is coloured
by a zero morphism. -/
theorem _root_.RibbonGraphB.SurfaceDiagram.weight_eq_zero_iff {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] {U : Opens M}
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y) :
    T.weight = 0 ↔ ∃ c, T.colouring.coupon c = 0 := by
  classical
  unfold SurfaceDiagram.weight colourWeight
  constructor
  · intro h
    by_contra hc
    rw [if_pos] at h
    · exact one_ne_zero h
    · rintro φ ⟨_, ⟨c, rfl⟩, rfl⟩ h0
      exact hc ⟨c, h0⟩
  · rintro ⟨c, hc⟩
    rw [if_neg]
    exact fun h => h (Arrow.mk (T.colouring.coupon c)) ⟨_, ⟨c, rfl⟩, rfl⟩ hc

/-- With coefficients in graded lines over the field with two elements, two diagrams that give
the same morphism of the skein category of a presentation have the same weight. -/
theorem weight_eq_of_homMk_eq {X Y : PresentedQuiver W G} {T T' : X ⟶ Y}
    (h : homMk (ZMod 2) hϑ T = homMk (ZMod 2) hϑ T') : T.1.weight = T'.1.weight := by
  have e : SkeinCat.homMk (ZMod 2) ϑ T.1 = SkeinCat.homMk (ZMod 2) ϑ T'.1 := by
    rw [← toSkein_map_homMk (ZMod 2) hϑ T, ← toSkein_map_homMk (ZMod 2) hϑ T', h]
  have e2 := congrArg (SkeinCat.weightFunctor ϑ W).map e
  rw [SkeinCat.weightFunctor_map_homMk, SkeinCat.weightFunctor_map_homMk] at e2
  have e3 := congrArg
    (fun f : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ ModuleCat.of (ZMod 2) (ZMod 2) => f.hom 1) e2
  simpa using e3

/-- With coefficients in graded lines over the field with two elements, of two diagrams that
give the same morphism of the skein category of a presentation, either both have a coupon
coloured by a zero morphism or neither has. -/
theorem exists_coupon_eq_zero_iff_of_homMk_eq {X Y : PresentedQuiver W G} {T T' : X ⟶ Y}
    (h : homMk (ZMod 2) hϑ T = homMk (ZMod 2) hϑ T') :
    (∃ c, T.1.colouring.coupon c = 0) ↔ ∃ c, T'.1.colouring.coupon c = 0 := by
  rw [← SurfaceDiagram.weight_eq_zero_iff, ← SurfaceDiagram.weight_eq_zero_iff,
    weight_eq_of_homMk_eq hϑ h]

end Lines

/-! ### Values over the plane -/

section Plane

variable {U : Opens (ℝ × ℝ)} {G : Set C}

omit [BraidedCategory C] [Preadditive C] in
/-- A diagram over the square whose figure has all the points of its ribbons painted with a
colour of `G` is coloured by `G`, read over an open subset of the plane. -/
theorem isColouredIn_of_figure_eq_paint (hle : openSquareOpens ≤ U) {A B : Boundary C}
    (E : Diagram A B) {V : C} (hV : V ∈ G) {F : Figure C} (h : E.figure = Figure.paint V F) :
    (E.toSurface.inclusion hle).IsColouredIn G := by
  have h1 : E.toSurface.IsColouredIn G := by
    rw [SurfaceDiagram.isColouredIn_iff_figure, Diagram.figure_toSurface, h]
    rintro _ ⟨z, ⟨X, -, hz⟩, rfl⟩
    rw [← hz] at hV
    exact hV
  exact h1

/-- Over an open subset of the plane that contains the closed unit square, the relations of the
category of coefficients hold between the drawings coloured by `G`: a linear combination of
the morphisms of diagrams over the square that are coloured by `G` is zero if the diagrams are
the drawings of expressions in elementary graphs whose values under the functor of Reshetikhin
and Turaev cancel with the same coefficients. -/
theorem sum_smul_homMk_toSurface_eq_zero
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U) {X Y : Boundary C}
    {A B : FreeMonoidalCategory (C × Bool)} {n : ℕ} (c : Fin n → k)
    (D : Fin n → RibbonDiagramB C A B) (E : Fin n → Diagram X Y)
    (hE : ∀ i, (E i).figure = RibbonDiagramB.figure (D i))
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0)
    (hX : (X.toSurface.inclusion hle).IsUpwardIn G)
    (hY : (Y.toSurface.inclusion hle).IsUpwardIn G)
    (hc : ∀ i, ((E i).toSurface.inclusion hle).IsColouredIn G) :
    ∑ i, c i • homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hY⟩)
      ⟨(E i).toSurface.inclusion hle, hc i⟩ = 0 :=
  sum_smul_homMk_eq_zero k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hY⟩) c
    (fun i => ⟨(E i).toSurface.inclusion hle, hc i⟩)
    (Diagram.isCubeRelation_toSurface k θ hθ hU hle c D E hE h)

/-- The twist relation over the plane, for a colour `V` on which the twist `θ` is the multiple
`t` of the identity: the morphism of every diagram coloured by `G` that draws the ribbon of
colour `V` with one full twist is `t` times the identity. -/
theorem homMk_twist_eq_smul_id (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) (V : C) (t : k) (ht : θ.hom.app V = t • 𝟙 V)
    (E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true)))
      (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))))
    (hE : E.figure = RibbonDiagramB.figure
      (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))))
    (hX : ((RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))).toSurface.inclusion
      hle).IsUpwardIn G)
    (hc : (E.toSurface.inclusion hle).IsColouredIn G) :
    homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩) ⟨E.toSurface.inclusion hle, hc⟩ =
      t • 𝟙 (obj k hθ ⟨_, hX⟩) := by
  obtain ⟨I, hI⟩ := RibbonDiagramB.isDrawn_id (C := C) (FreeMonoidalCategory.of (V, true))
  have hvert : (I.toSurface.inclusion hle).IsVertical :=
    SurfaceDiagram.IsVertical.inclusion hle ((Diagram.isVertical_toSurface_iff I).2 hI)
  have hcI : (I.toSurface.inclusion hle).IsColouredIn G :=
    hvert.isColouredIn fun a ha => (hX a ha).1
  have hrel := sum_smul_homMk_toSurface_eq_zero k hθ hU hle ![1, -t]
    ![RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)),
      RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))]
    ![E, I] (fun i => by fin_cases i <;> [exact hE; exact hI])
    (by
      have key : ∀ f g : V ⟶ V, f = t • g → (1 : k) • f + (-t) • g = 0 := by
        intro f g h
        rw [h, one_smul, neg_smul, add_neg_cancel]
      rw [Fin.sum_univ_two]
      exact key (θ.hom.app V) (𝟙 V) ht)
    hX hX (fun i => by fin_cases i <;> [exact hc; exact hcI])
  rw [Fin.sum_univ_two] at hrel
  have hrel' : (1 : k) • homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩)
      ⟨E.toSurface.inclusion hle, hc⟩ +
      (-t) • homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩) ⟨I.toSurface.inclusion hle, hcI⟩ = 0 :=
    hrel
  rw [homMk_eq_id k hθ (X := ⟨_, hX⟩) (E := ⟨I.toSurface.inclusion hle, hcI⟩) hvert, one_smul,
    neg_smul, add_neg_eq_zero] at hrel'
  exact hrel'

/-- The crossing relation over the plane, for a colour `V` whose braiding with itself is the
multiple `q` of the identity: the morphism of every diagram coloured by `G` that draws the
crossing of two ribbons of colour `V` is `q` times the identity. -/
theorem homMk_crossing_eq_smul_id (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) (V : C) (q : k) (hq : (β_ V V).hom = q • 𝟙 (V ⊗ V))
    (E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true) ⊗
          FreeMonoidalCategory.of (V, true)))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true) ⊗
          FreeMonoidalCategory.of (V, true))))
    (hE : E.figure = RibbonDiagramB.figure (RibbonDiagramB.crossing
      (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))))
    (hX : ((RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true) ⊗
      FreeMonoidalCategory.of (V, true))).toSurface.inclusion hle).IsUpwardIn G)
    (hc : (E.toSurface.inclusion hle).IsColouredIn G) :
    homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩) ⟨E.toSurface.inclusion hle, hc⟩ =
      q • 𝟙 (obj k hθ ⟨_, hX⟩) := by
  obtain ⟨I, hI⟩ := RibbonDiagramB.isDrawn_id (C := C)
    (FreeMonoidalCategory.of (V, true) ⊗ FreeMonoidalCategory.of (V, true))
  have hvert : (I.toSurface.inclusion hle).IsVertical :=
    SurfaceDiagram.IsVertical.inclusion hle ((Diagram.isVertical_toSurface_iff I).2 hI)
  have hcI : (I.toSurface.inclusion hle).IsColouredIn G :=
    hvert.isColouredIn fun a ha => (hX a ha).1
  have hrel := sum_smul_homMk_toSurface_eq_zero k hθ hU hle ![1, -q]
    ![RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true)),
      RibbonDiagramB.id (FreeMonoidalCategory.of (V, true) ⊗ FreeMonoidalCategory.of (V, true))]
    ![E, I] (fun i => by fin_cases i <;> [exact hE; exact hI])
    (by
      rw [Fin.sum_univ_two]
      change (1 : k) • (β_ V V).hom + (-q) • 𝟙 (V ⊗ V) = 0
      rw [hq, one_smul, neg_smul, add_neg_cancel])
    hX hX (fun i => by fin_cases i <;> [exact hc; exact hcI])
  rw [Fin.sum_univ_two] at hrel
  have hrel' : (1 : k) • homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩)
      ⟨E.toSurface.inclusion hle, hc⟩ +
      (-q) • homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩) ⟨I.toSurface.inclusion hle, hcI⟩ = 0 :=
    hrel
  rw [homMk_eq_id k hθ (X := ⟨_, hX⟩) (E := ⟨I.toSurface.inclusion hle, hcI⟩) hvert, one_smul,
    neg_smul, add_neg_eq_zero] at hrel'
  exact hrel'

end Plane

end PresentedSkeinCat

end RibbonGraphB

end
