/-
The functor of points and coupons from a ribbon category to the skein category of a part of the
plane: existence, uniqueness, linearity, and its images under translated embeddings.
-/
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane
import Canon.Lemmas.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.Collar
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# The functor of points and coupons

Over an open subset of the plane that contains the closed unit square, the morphism of the
skein category given by a drawing of an expression in elementary graphs depends only on the
value of the expression under the functor of Reshetikhin and Turaev. Hence the coupons of the
morphisms of the coefficients compose as the morphisms do, and sending a colour to its point
and a morphism to its coupon is a functor from the coefficients to the skein category. It is
the only functor with these values, and it is linear.

## Main statements

* `RibbonGraphB.SkeinCat.homMk_toSurface_eq_of_eval_eq`: drawings of expressions with the same
  value give the same morphism.
* `RibbonGraphB.SkeinCat.exists_functor_point_coupon`: the functor of points and coupons exists.
* `RibbonGraphB.SkeinCat.functor_point_coupon_unique`: it is unique.
* `RibbonGraphB.SkeinCat.functor_point_coupon_map_smul_add`: it is linear.
* `RibbonGraphB.SkeinCat.induced_comp_add_const_obj_point`: the image of a point under the
  functor induced by a translated embedding of the plane.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {U : Opens (ℝ × ℝ)}

/-- Over an open subset of the plane that contains the closed unit square, two diagrams over
the square that draw expressions in elementary graphs with the same value under the functor of
Reshetikhin and Turaev give the same morphism of the skein category. -/
theorem homMk_toSurface_eq_of_eval_eq (hθ : TensorCat.IsRibbon θ)
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U) {X Y : Boundary C}
    {A B : FreeMonoidalCategory (C × Bool)} {D D' : RibbonDiagramB C A B} {E E' : Diagram X Y}
    (hE : E.figure = RibbonDiagramB.figure D) (hE' : E'.figure = RibbonDiagramB.figure D')
    (h : RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D') :
    homMk k θ (E.toSurface.inclusion hle) = homMk k θ (E'.toSurface.inclusion hle) := by
  have hrel := sum_smul_homMk_toSurface_eq_zero k θ hθ hU hle ![1, -1] ![D, D'] ![E, E']
    (fun i => by fin_cases i <;> [exact hE; exact hE'])
    (by
      rw [Fin.sum_univ_two]
      change (1 : k) • RibbonDiagramB.eval θ D + (-1 : k) • RibbonDiagramB.eval θ D' = 0
      rw [h, one_smul, neg_smul, one_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at hrel
  have hrel' : (1 : k) • homMk k θ (E.toSurface.inclusion hle) +
      (-1 : k) • homMk k θ (E'.toSurface.inclusion hle) = 0 := hrel
  rwa [one_smul, neg_smul, one_smul, add_neg_eq_zero] at hrel'

omit [BraidedCategory C] [Preadditive C] in
/-- A diagram over the square that draws the coupon of colour `f` with one leg of colour `V`
below and one leg of colour `W` above. -/
def couponDiagram {V W : C} (f : V ⟶ W) :
    Diagram (RibbonDiagramB.point (V, true)) (RibbonDiagramB.point (W, true)) :=
  (RibbonDiagramB.isDrawn_coupon (FreeMonoidalCategory.of (V, true))
    (FreeMonoidalCategory.of (W, true)) f).choose

omit [BraidedCategory C] [Preadditive C] in
/-- The figure of the diagram of a coupon is the figure of the coupon. -/
theorem couponDiagram_figure {V W : C} (f : V ⟶ W) :
    (couponDiagram f).figure = RibbonDiagramB.figure (RibbonDiagramB.coupon
      (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f) :=
  (RibbonDiagramB.isDrawn_coupon (FreeMonoidalCategory.of (V, true))
    (FreeMonoidalCategory.of (W, true)) f).choose_spec

/-- The functor of points and coupons, built from chosen drawings of the coupons. -/
def couponFunctorAux (hθ : TensorCat.IsRibbon θ) (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) : C ⥤ SkeinCat k θ U where
  obj V := obj k θ ((RibbonDiagramB.point (V, true)).toSurface.inclusion hle)
  map f := homMk k θ ((couponDiagram f).toSurface.inclusion hle)
  map_id V := by
    obtain ⟨I, hI⟩ : ∃ I : Diagram (RibbonDiagramB.point (V, true))
        (RibbonDiagramB.point (V, true)),
        I.figure = RibbonDiagramB.figure (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))) :=
      RibbonDiagramB.isDrawn_id (C := C) (FreeMonoidalCategory.of (V, true))
    have hvert : (I.toSurface.inclusion hle).IsVertical :=
      SurfaceDiagram.IsVertical.inclusion hle ((Diagram.isVertical_toSurface_iff I).2 hI)
    exact (homMk_toSurface_eq_of_eval_eq k θ hθ hU hle (couponDiagram_figure (𝟙 V)) hI rfl).trans
      (homMk_eq_id k θ hvert)
  map_comp {V W Z} f g := by
    obtain ⟨H, hH⟩ : ∃ H : Diagram (RibbonDiagramB.point (V, true))
        (RibbonDiagramB.point (Z, true)),
        H.figure = RibbonDiagramB.figure ((RibbonDiagramB.coupon
          (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f).comp
          (RibbonDiagramB.coupon (FreeMonoidalCategory.of (W, true))
            (FreeMonoidalCategory.of (Z, true)) g)) :=
      RibbonDiagramB.isDrawn ((RibbonDiagramB.coupon
        (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f).comp
        (RibbonDiagramB.coupon (FreeMonoidalCategory.of (W, true))
          (FreeMonoidalCategory.of (Z, true)) g))
    have hS : (couponDiagram f).IsStack (couponDiagram g) H := by
      refine ⟨?_, ?_⟩
      · rw [hH, couponDiagram_figure, couponDiagram_figure]
        rfl
      · rw [hH, couponDiagram_figure, couponDiagram_figure]
        rfl
    rw [homMk_comp_homMk k θ
      (SurfaceDiagram.IsStack.inclusion hle ((Diagram.isStack_toSurface_iff _ _ _).2 hS))]
    exact homMk_toSurface_eq_of_eval_eq k θ hθ hU hle (couponDiagram_figure (f ≫ g)) hH rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] in
/-- Two arrows of a category that are equal as arrows differ by the identifications of their
sources and of their targets. -/
theorem eq_eqToHom_comp_of_arrow_mk_eq {𝒟 : Type*} [Category 𝒟] {X Y X' Y' : 𝒟} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) (hX : X = X') (hY : Y = Y') :
    f = eqToHom hX ≫ g ≫ eqToHom hY.symm := by
  subst hX
  subst hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Arrow.mk_injective _ _ h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] in
/-- Equal morphisms between equal objects are equal as arrows. -/
theorem arrow_mk_eq_of_heq {𝒟 : Type*} [Category 𝒟] {X Y X' Y' : 𝒟} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (hX : X = X') (hY : Y = Y') (h : HEq f g) : Arrow.mk f = Arrow.mk g := by
  subst hX
  subst hY
  rw [eq_of_heq h]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] in
/-- Two functors that send every morphism to the same arrow are equal. -/
theorem functor_eq_of_arrow_mk_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {F G : 𝒞 ⥤ 𝒟}
    (h : ∀ {X Y : 𝒞} (f : X ⟶ Y), Arrow.mk (F.map f) = Arrow.mk (G.map f)) : F = G := by
  have hobj : ∀ X, F.obj X = G.obj X := fun X => congrArg Comma.left (h (𝟙 X))
  exact CategoryTheory.Functor.ext hobj fun X Y f =>
    eq_eqToHom_comp_of_arrow_mk_eq (h f) (hobj X) (hobj Y)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] in
/-- An open subset of the plane that contains the closed unit square contains the open unit
square. -/
theorem openSquareOpens_le_of_Icc_subset (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) : openSquareOpens ≤ U :=
  fun _ hp => hU ⟨⟨(Set.mem_prod.1 hp).1.1.le, (Set.mem_prod.1 hp).2.1.le⟩,
    ⟨(Set.mem_prod.1 hp).1.2.le, (Set.mem_prod.1 hp).2.2.le⟩⟩

section Single

variable {hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U} {hv : ((1, 0) : ℝ × ℝ) ≠ 0}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] in
/-- The boundary over the square with one point at the centre, read over an open subset of the
plane that contains the open unit square, is the boundary with the single point `(1 / 2, 1 / 2)`
framed by the first coordinate direction. -/
theorem point_toSurface_inclusion (hle : openSquareOpens ≤ U)
    (hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U) (hv : ((1, 0) : ℝ × ℝ) ≠ 0) (V : C) (ε : Bool) :
    (RibbonDiagramB.point (V, ε)).toSurface.inclusion hle =
      SurfaceBoundary.single U (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        hc hv V ε :=
  SurfaceBoundary.ext_pts (image_singleton
    (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool =>
      ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)))

/-- Two diagrams with the same figure, between equal boundaries of an open subset of a
Hausdorff surface, give the same arrow of the skein category. -/
theorem arrow_mk_homMk_eq_of_figure_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M]
    {U : Opens M} {X Y X' Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hX : X = X') (hY : Y = Y')
    {T : SurfaceDiagram U X Y} {T' : SurfaceDiagram U X' Y'} (h : T'.figure = T.figure) :
    Arrow.mk (homMk k θ T) = Arrow.mk (homMk k θ T') := by
  subst hX
  subst hY
  exact congrArg Arrow.mk (homMk_eq_of_figure_eq k θ h)

/-- A diagram over an open subset of the plane, between the single points at the centre of the
unit square, whose figure is the figure of a diagram over the square, gives the same arrow of
the skein category as the diagram over the square. -/
theorem arrow_mk_homMk_single (hle : openSquareOpens ≤ U) {V W : C}
    {T : SurfaceDiagram U
      (SurfaceBoundary.single U (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        hc hv V true)
      (SurfaceBoundary.single U (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        hc hv W true)}
    {E : Diagram (RibbonDiagramB.point (V, true)) (RibbonDiagramB.point (W, true))}
    (h : T.figure = E.figure.toSurface) :
    Arrow.mk (homMk k θ T) = Arrow.mk (homMk k θ (E.toSurface.inclusion hle)) :=
  arrow_mk_homMk_eq_of_figure_eq k θ (point_toSurface_inclusion hle hc hv V true).symm
    (point_toSurface_inclusion hle hc hv W true).symm
    ((Diagram.figure_toSurface E).trans h.symm)

omit [BraidedCategory C] [Preadditive C] in
/-- Every diagram over the square between points at the centre has the figure of a diagram over
an open subset of the plane that contains the open unit square, between the single points at
the centre of the unit square. -/
theorem exists_surfaceDiagram_single (hle : openSquareOpens ≤ U)
    (hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U) (hv : ((1, 0) : ℝ × ℝ) ≠ 0) {V W : C}
    (E : Diagram (RibbonDiagramB.point (V, true)) (RibbonDiagramB.point (W, true))) :
    ∃ T : SurfaceDiagram U
      (SurfaceBoundary.single U (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        hc hv V true)
      (SurfaceBoundary.single U (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        hc hv W true), T.figure = E.figure.toSurface := by
  have h : ∃ T : SurfaceDiagram U ((RibbonDiagramB.point (V, true)).toSurface.inclusion hle)
      ((RibbonDiagramB.point (W, true)).toSurface.inclusion hle),
      T.figure = E.figure.toSurface :=
    ⟨E.toSurface.inclusion hle, Diagram.figure_toSurface E⟩
  rwa [point_toSurface_inclusion hle hc hv V true,
    point_toSurface_inclusion hle hc hv W true] at h

/-- **The functor of points and coupons exists.** Over an open subset of the plane that
contains the closed unit square, for a ribbon structure `θ`, some functor from the coefficients
to the skein category sends every colour to its point at the centre of the unit square and
every morphism to the morphism of every diagram, between these points, that has the figure of
its coupon. -/
theorem exists_functor_point_coupon (hθ : TensorCat.IsRibbon θ) (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) (hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U)
    (hv : ((1, 0) : ℝ × ℝ) ≠ 0) :
    ∃ F : C ⥤ SkeinCat k θ U,
      (∀ V : C, F.obj V = obj k θ (SurfaceBoundary.single U
        (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv V true)) ∧
      ∀ (V W : C) (f : V ⟶ W)
        (T : SurfaceDiagram U
          (SurfaceBoundary.single U
            (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv V true)
          (SurfaceBoundary.single U
            (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv W true)),
        T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon
          (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f)).toSurface →
        Arrow.mk (F.map f) = Arrow.mk (homMk k θ T) :=
  ⟨couponFunctorAux k θ hθ hU hle,
    fun V => congrArg (obj k θ) (point_toSurface_inclusion hle hc hv V true),
    fun _ _ f T hT => (arrow_mk_homMk_single k θ hle (E := couponDiagram f)
      (by rw [couponDiagram_figure]; exact hT)).symm⟩

variable {F G : C ⥤ SkeinCat k θ U}

/-- **The functor of points and coupons is unique.** Two functors from the coefficients to the
skein category that send every morphism to the morphism of the diagrams with the figure of its
coupon are equal. -/
theorem functor_point_coupon_unique (hle : openSquareOpens ≤ U)
    (hF : ∀ (V W : C) (f : V ⟶ W)
      (T : SurfaceDiagram U
        (SurfaceBoundary.single U
          (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv V true)
        (SurfaceBoundary.single U
          (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv W true)),
      T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon
        (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f)).toSurface →
      Arrow.mk (F.map f) = Arrow.mk (homMk k θ T))
    (hG : ∀ (V W : C) (f : V ⟶ W)
      (T : SurfaceDiagram U
        (SurfaceBoundary.single U
          (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv V true)
        (SurfaceBoundary.single U
          (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv W true)),
      T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon
        (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f)).toSurface →
      Arrow.mk (G.map f) = Arrow.mk (homMk k θ T)) : F = G :=
  functor_eq_of_arrow_mk_eq fun {V W} f => by
    obtain ⟨T, hT⟩ := exists_surfaceDiagram_single hle hc hv (couponDiagram f)
    rw [couponDiagram_figure] at hT
    exact (hF V W f T hT).trans (hG V W f T hT).symm

/-- The functor of points and coupons sends a morphism `f` to the morphism of every diagram,
between the points at the centre, that has the figure of an expression in elementary graphs
whose value under the functor of Reshetikhin and Turaev is `f`. -/
theorem functor_point_coupon_map_of_eval (hθ : TensorCat.IsRibbon θ)
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U)
    (hF : ∀ (V W : C) (f : V ⟶ W)
      (T : SurfaceDiagram U
        (SurfaceBoundary.single U
          (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv V true)
        (SurfaceBoundary.single U
          (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv W true)),
      T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon
        (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f)).toSurface →
      Arrow.mk (F.map f) = Arrow.mk (homMk k θ T))
    {V W : C} (f : V ⟶ W)
    (D : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)))
    (hD : RibbonDiagramB.eval θ D = f)
    (T : SurfaceDiagram U
      (SurfaceBoundary.single U
        (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv V true)
      (SurfaceBoundary.single U
        (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv W true))
    (hT : T.figure = (RibbonDiagramB.figure D).toSurface) :
    Arrow.mk (F.map f) = Arrow.mk (homMk k θ T) := by
  obtain ⟨E, hE⟩ : ∃ E : Diagram (RibbonDiagramB.point (V, true))
      (RibbonDiagramB.point (W, true)), E.figure = RibbonDiagramB.figure D :=
    RibbonDiagramB.isDrawn D
  obtain ⟨T₀, hT₀⟩ := exists_surfaceDiagram_single hle hc hv (couponDiagram f)
  refine (hF V W f T₀ (by rw [hT₀, couponDiagram_figure])).trans ?_
  refine (arrow_mk_homMk_single k θ hle hT₀).trans ?_
  refine (congrArg Arrow.mk (homMk_toSurface_eq_of_eval_eq k θ hθ hU hle
    (couponDiagram_figure f) hE hD.symm)).trans ?_
  exact (arrow_mk_homMk_single k θ hle (by rw [hE]; exact hT)).symm

/-- The functor of points and coupons is linear: it sends `a • f + g` to the same combination
of the images. -/
theorem functor_point_coupon_map_smul_add (hθ : TensorCat.IsRibbon θ)
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U)
    (hF : ∀ (V W : C) (f : V ⟶ W)
      (T : SurfaceDiagram U
        (SurfaceBoundary.single U
          (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv V true)
        (SurfaceBoundary.single U
          (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv W true)),
      T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon
        (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f)).toSurface →
      Arrow.mk (F.map f) = Arrow.mk (homMk k θ T))
    {V W : C} (a : k) (f g : V ⟶ W) : F.map (a • f + g) = a • F.map f + F.map g := by
  have e : F = couponFunctorAux k θ hθ hU hle :=
    functor_point_coupon_unique k θ hle hF fun _ _ f T hT =>
      (arrow_mk_homMk_single k θ hle (E := couponDiagram f)
        (by rw [couponDiagram_figure]; exact hT)).symm
  subst e
  have hrel := sum_smul_homMk_toSurface_eq_zero k θ hθ hU hle ![1, -a, -1]
    ![RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) (a • f + g),
      RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) f,
      RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) g]
    ![couponDiagram (a • f + g), couponDiagram f, couponDiagram g]
    (fun i => by
      fin_cases i <;> [exact couponDiagram_figure _; exact couponDiagram_figure _;
        exact couponDiagram_figure _])
    (by
      rw [Fin.sum_univ_three]
      change (1 : k) • (a • f + g) + (-a) • f + (-1 : k) • g = 0
      rw [one_smul, neg_smul, neg_smul, one_smul]
      abel)
  rw [Fin.sum_univ_three] at hrel
  have hrel' : (1 : k) • homMk k θ ((couponDiagram (a • f + g)).toSurface.inclusion hle) +
      (-a) • homMk k θ ((couponDiagram f).toSurface.inclusion hle) +
      (-1 : k) • homMk k θ ((couponDiagram g).toSurface.inclusion hle) = 0 := hrel
  rw [one_smul, neg_smul, neg_smul, one_smul] at hrel'
  change homMk k θ ((couponDiagram (a • f + g)).toSurface.inclusion hle) =
    a • homMk k θ ((couponDiagram f).toSurface.inclusion hle) +
      homMk k θ ((couponDiagram g).toSurface.inclusion hle)
  rw [← sub_eq_zero, ← hrel']
  abel

end Single

section Image

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] [T2Space N]

/-- The functor induced by an embedding sends the morphism of a diagram to the morphism of its
image, as arrows. -/
theorem arrow_mk_induced_map_homMk (f : M → N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
    (hinj : Function.Injective f)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    {U : Opens M} {W : Opens N} (hW : ∀ p ∈ U, f p ∈ W)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y) :
    Arrow.mk ((induced k θ f hW hinj.injOn fun p _ => hdet p).map (homMk k θ T)) =
      Arrow.mk (homMk k θ (T.map f W hf hW hinj.injOn fun p _ => hdet p)) :=
  arrow_mk_eq_of_heq (induced_obj k θ f hf hinj hdet hW X) (induced_obj k θ f hf hinj hdet hW Y)
    (induced_map_homMk k θ f hf hinj hdet hW T)

/-- The functor induced by a translate of an orientation-preserving embedding `x` of the plane
sends the object with the point of colour `V` at the centre of the square, framed by the vector
`w`, to the object with the point of colour `V` at the image of the translated centre, framed
by the image of `w` under the differential of `x`. -/
theorem induced_comp_add_const_obj_point (x : ℝ × ℝ → N)
    (hx : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ x) (hinj : Function.Injective x)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (c p₀ : ℝ × ℝ) (hcp : ((1 / 2, 1 / 2) : ℝ × ℝ) + c = p₀) {W : Opens N}
    (hW : ∀ p ∈ U, x (p + c) ∈ W) (hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U) (w : ℝ × ℝ)
    (hw : w ≠ 0) (V : C) (ε : Bool) (hmem : x p₀ ∈ W)
    (hv : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x p₀ : ℝ × ℝ →L[ℝ] ℝ × ℝ) w ≠ 0) :
    (induced k θ (fun p : ℝ × ℝ => x (p + c)) hW (injective_comp_add_const hinj c).injOn
        fun p _ => det_mfderiv_comp_add_const_pos hx hdet c p).obj
        (obj k θ (SurfaceBoundary.single U
          (⟨(1 / 2, 1 / 2), w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hw V ε)) =
      obj k θ (SurfaceBoundary.single W
        (⟨x p₀, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x p₀ : ℝ × ℝ →L[ℝ] ℝ × ℝ) w⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) N) hmem hv V ε) := by
  subst hcp
  rw [induced_obj k θ (fun p : ℝ × ℝ => x (p + c)) (contMDiff_comp_add_const hx c)
    (injective_comp_add_const hinj c) (det_mfderiv_comp_add_const_pos hx hdet c) hW]
  refine congrArg (obj k θ) (SurfaceBoundary.ext_pts ?_)
  change (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool =>
      (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => x (p + c)) a.1, a.2)) ''
    {((⟨(1 / 2, 1 / 2), w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), V, ε)} = {(_, V, ε)}
  rw [image_singleton]
  have e := mfderiv_comp_add_const hx c (1 / 2, 1 / 2)
  have e' : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => x (p + c))
      (⟨(1 / 2, 1 / 2), w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      (⟨x ((1 / 2, 1 / 2) + c),
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x ((1 / 2, 1 / 2) + c) : ℝ × ℝ →L[ℝ] ℝ × ℝ) w⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) N) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ =>
      (⟨x ((1 / 2, 1 / 2) + c), L w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) N)) e
  rw [e']

end Image

end SkeinCat

end RibbonGraphB

end
