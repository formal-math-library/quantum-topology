/-
The category of coloured ribbon diagrams over an arbitrary oriented surface, after Cooke,
Excision of skein categories and factorisation homology, Definitions 1.4 and 1.5: the general
form, of which the category of ribbon diagrams over the square is a case.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.SurfaceParameters
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Square
import Canon.Lemmas.RibbonGraph.Surface.Presented
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# The category of ribbon diagrams over a surface

The diagrams over an open subset `U` of an oriented surface `M` are
`RibbonGraphB.SurfaceDiagram`, and `Canon.RibbonGraph.Skein` gives the relations from which the
category of ribbon diagrams is made: isotopy of diagrams (`RibbonGraphB.SurfaceDiagram.Isomorphic`),
the stack of two diagrams (`RibbonGraphB.SurfaceDiagram.IsStack`), and the diagrams of vertical
ribbons (`RibbonGraphB.SurfaceDiagram.IsVertical`), and the category
`RibbonGraphB.SurfaceRibbonCat` that they present, with linear combinations as morphisms. This
file compares it with the category of ribbon diagrams over the square.

At the open square of the plane the three relations are those of the diagrams over the square,
`RibbonGraphB.Diagram.Isomorphic`, `RibbonGraphB.Diagram.IsStack` and
`RibbonGraphB.Diagram.IsVertical`. So every morphism over the open square gives one over the square.

## Main definitions

* `RibbonGraphB.surfaceSystem`: the diagrams over a surface with their three relations, as a
  stack system; the category that it presents is the one of which
  `RibbonGraphB.SurfaceRibbonCat` takes the linear combinations of morphisms.
* `RibbonGraphB.isotopySystem`: the same with the smooth families of diagrams named as a second
  relation between diagrams, although chains of isotopies contain them already.
* `RibbonGraphB.squareEquiv`, `RibbonGraphB.RibbonCat.surfaceFunctor`: the correspondence between
  the diagrams over the square and over the open square of the plane, and the functor from
  `RibbonGraphB.RibbonCat` that it gives.
* `RibbonGraphB.RibbonCat.ofSurface`: the morphisms over the square from those over the open square
  of the plane.
* `RibbonGraphB.SurfaceBoundary.inclusion`, `RibbonGraphB.SurfaceDiagram.inclusion`: a boundary
  and a diagram over an open subset, read over a larger open subset of the same surface.
* `RibbonGraphB.SurfaceRibbonCat.inclusion`: the linear functor between the categories of ribbon
  diagrams that the inclusion of an open subset into a larger one induces.

## Main statements

* `RibbonGraphB.Diagram.isotopic_toSurface_iff`, `RibbonGraphB.Diagram.isomorphic_toSurface_iff`,
  `RibbonGraphB.Diagram.isStack_toSurface_iff`, `RibbonGraphB.Diagram.isVertical_toSurface_iff`:
  over the open square of the plane the relations are those of the diagrams over the square.
* `RibbonGraphB.SurfaceDiagram.isVertical_vertical`, `RibbonGraphB.homMk_vertical`: over every
  surface the diagram of one vertical ribbon consists of vertical ribbons, and its morphism is
  an identity.
* `RibbonGraphB.SurfaceDiagram.IsVertical.isStack`: over every surface a diagram of vertical
  ribbons is a stack of itself below itself.
* `RibbonGraphB.RibbonCat.surfaceFunctor_obj_bijective`,
  `RibbonGraphB.RibbonCat.surfaceFunctor_map_bijective`: the functor to the category over the
  open square of the plane is bijective on objects and on the morphisms between every two
  objects; it is linear and an equivalence.
* `RibbonGraphB.RibbonCat.ofSurface_comp`, `RibbonGraphB.RibbonCat.ofSurface_surjective`: the
  morphisms over the square are the images of those over the open square of the plane, composites
  going to composites.
* `RibbonGraphB.SurfaceDiagram.Isomorphic.inclusion`,
  `RibbonGraphB.SurfaceDiagram.IsStack.inclusion`,
  `RibbonGraphB.SurfaceDiagram.IsVertical.inclusion`: isomorphism, stacks and diagrams of vertical
  ribbons over an open subset remain so over a larger one.
* `RibbonGraphB.SurfaceRibbonCat.inclusion_map_homMk`: the functor of an inclusion sends the
  morphism of a diagram to the morphism of the same diagram over the larger open subset.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace FurtherNotions.CouponTurn
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open FurtherNotions.SurfaceDeformation (isDeformationStep_toSurface_iff)
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-! ### Vertical ribbons over every surface -/

/-- Over every oriented surface the diagram of one vertical ribbon over a framed point consists
of vertical ribbons over its boundary, the boundary with that single point. -/
theorem SurfaceDiagram.isVertical_vertical [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
    (U : Opens M) (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0) (X : C)
    (ε : Bool) : (SurfaceDiagram.vertical U ξ hξ hv X ε).IsVertical := by
  have e : ∀ s : ℝ, spaceDeriv (fun s : ℝ => ((ξ.proj, s) : M × ℝ)) s 1 = (0, 0, 1) := by
    intro s
    unfold spaceDeriv
    rw [mfderiv_const]
    exact Prod.ext rfl (Prod.ext rfl (by simp))
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceDiagram.figure, SurfaceDiagram.vertical, SurfaceBoundary.cylinder,
      SurfaceBoundary.single, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, e]
    constructor
    · rintro ⟨-, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨s, hs, a, ha, b, hb, c, ?_⟩
      simp
    · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨0, s, hs, a, ha, b, hb, c, ?_⟩
      simp
  · ext w
    simp only [SurfaceDiagram.figure, SurfaceBoundary.cylinder, mem_range, mem_empty_iff_false,
      iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

/-- The differential of the retraction to a half: vectors keep their part along the surface,
and their vertical part is halved. -/
theorem spaceMapDeriv_surfaceSqueeze (top : Bool) (q : M × ℝ) (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv (surfaceSqueeze top) q v = (v.1, v.2.1, v.2.2 / 2) := by
  have h1 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : M × ℝ => (surfaceSqueeze top y).1) q =
      ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
    (hasMFDerivAt_fst q).mfderiv
  have hg : HasDerivAt (fun t : ℝ => (level top + t) / 2) (1 / 2) q.2 :=
    ((hasDerivAt_id q.2).const_add (level top)).div_const 2
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      ((fun t : ℝ => (level top + t) / 2) ∘ (Prod.snd : M × ℝ → ℝ)) q _ :=
    HasMFDerivAt.comp q hg.hasFDerivAt.hasMFDerivAt (hasMFDerivAt_snd q)
  have h2' : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun y : M × ℝ => (surfaceSqueeze top y).2) q = _ := h2.mfderiv
  unfold spaceMapDeriv
  rw [h1, h2']
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change v.2.2 • (1 / 2 : ℝ) = v.2.2 / 2
  rw [smul_eq_mul]
  ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of vertical ribbons over a boundary is the union of its two retractions to the
halves of `M × [0, 1]`. -/
theorem SurfaceBoundary.cylinder_eq_union {U : Opens M} (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    A.cylinder.1 = (A.cylinder.mapSpace (surfaceSqueeze false)).1 ∪
        (A.cylinder.mapSpace (surfaceSqueeze true)).1 ∧
      A.cylinder.2 = (A.cylinder.mapSpace (surfaceSqueeze false)).2 ∪
        (A.cylinder.mapSpace (surfaceSqueeze true)).2 := by
  refine ⟨?_, by simp [SurfaceBoundary.cylinder, SurfaceFigure.mapSpace]⟩
  ext z
  simp only [SurfaceBoundary.cylinder, SurfaceFigure.mapSpace, mem_union, mem_image,
    mem_ofPred_eq, spaceMapDeriv_surfaceSqueeze]
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    rcases le_total t (1 / 2) with h | h
    · refine Or.inl ⟨_, ⟨a, ha, 2 * t, ⟨by linarith [ht.1], by linarith⟩, 2 * x, by positivity,
        y, hy, 2 * w, rfl⟩, ?_⟩
      simp only [surfaceSqueeze, level, Bool.false_eq_true, if_false]
      refine Prod.ext (Prod.ext rfl (by ring)) (Prod.ext (Prod.ext rfl (Prod.ext rfl (by ring)))
        (Prod.ext (Prod.ext rfl (Prod.ext rfl (by ring))) rfl))
    · refine Or.inr ⟨_, ⟨a, ha, 2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, 2 * x,
        by positivity, y, hy, 2 * w, rfl⟩, ?_⟩
      simp only [surfaceSqueeze, level, if_true]
      refine Prod.ext (Prod.ext rfl (by ring)) (Prod.ext (Prod.ext rfl (Prod.ext rfl (by ring)))
        (Prod.ext (Prod.ext rfl (Prod.ext rfl (by ring))) rfl))
  · rintro (⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩ |
      ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩)
    · refine ⟨a, ha, t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x / 2, by positivity, y,
        hy, w / 2, ?_⟩
      simp only [surfaceSqueeze, level, Bool.false_eq_true, if_false]
      refine Prod.ext (Prod.ext rfl (by ring)) (Prod.ext (Prod.ext rfl (Prod.ext rfl (by ring)))
        (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) rfl))
    · refine ⟨a, ha, (1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x / 2,
        by positivity, y, hy, w / 2, ?_⟩
      simp only [surfaceSqueeze, level, if_true]
      refine Prod.ext (Prod.ext rfl rfl) (Prod.ext (Prod.ext rfl (Prod.ext rfl (by ring)))
        (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) rfl))

/-- Over every surface a diagram of vertical ribbons is a stack of itself below itself. -/
theorem SurfaceDiagram.IsVertical.isStack [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
    {U : Opens M} {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U A A}
    (h : E.IsVertical) : E.IsStack E E := by
  unfold SurfaceDiagram.IsStack
  rw [h]
  exact A.cylinder_eq_union

/-! ### The category over a surface -/

section Category

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The stack system of the ribbon diagrams over the surface `U`, an open subset of the oriented
surface `M`: the objects are the boundaries over `U`, the diagrams are the coloured ribbon
diagrams over `U`, with isomorphism, stacking and the diagrams of vertical ribbons as units.
The category that it presents is the category of which `RibbonGraphB.SurfaceRibbonCat` takes
the linear combinations of morphisms. -/
abbrev surfaceSystem (U : Opens M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : StackSystem where
  Obj := SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C
  Dia := fun A B => SurfaceDiagram U A B
  Iso := SurfaceDiagram.Isomorphic
  IsStack := SurfaceDiagram.IsStack
  IsUnit := SurfaceDiagram.IsVertical

/-- The stack system of the isotopy classes of ribbon diagrams over the surface `U`: as
`RibbonGraphB.surfaceSystem`, with the smooth families of diagrams named beside the isotopies, which
contain them. The category that it presents is `Published3.RibbonIsotopyCat`. -/
abbrev isotopySystem (U : Opens M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : StackSystem where
  Obj := SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C
  Dia := fun A B => SurfaceDiagram U A B
  Iso := fun F G => F.Isomorphic G ∨ IsDeformationStep F G
  IsStack := SurfaceDiagram.IsStack
  IsUnit := SurfaceDiagram.IsVertical

/-- The relations of the stack system of the ribbon diagrams over a surface are the relations
of the category of ribbon diagrams. -/
theorem surfaceSystem_rel (U : Opens M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : (surfaceSystem U C).Rel = ribbonRel U C :=
  rfl

/-- The category of ribbon diagrams over a surface is the category of linear combinations of
morphisms of the category presented by the stack system of the ribbon diagrams. -/
theorem surfaceRibbonCat_eq (k : Type w) [CommRing k] (U : Opens M) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    SurfaceRibbonCat k U C = Free k (surfaceSystem U C).Presented :=
  rfl

/-- Over every oriented surface, the morphism of the diagram of one vertical ribbon over a
framed point is the identity of the object with that single point. -/
theorem homMk_vertical (U : Opens M) (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (X : C) (ε : Bool) :
    (surfaceSystem U C).homMk (SurfaceDiagram.vertical U ξ hξ hv X ε) =
      𝟙 ((surfaceSystem U C).obj (SurfaceBoundary.single U ξ hξ hv X ε)) :=
  StackSystem.homMk_eq_id (S := surfaceSystem U C)
    (SurfaceDiagram.isVertical_vertical U ξ hξ hv X ε)

end Category

/-! ### The square -/

/-- The point `(x, y, t)` of space as the pair of the point `(x, y)` of the plane and the
height `t`. -/
def surfacePt (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.1, p.2.1), p.2.2)

/-- The pair of a point `(x, y)` of the plane and a height `t` as the point `(x, y, t)` of
space. -/
def spacePt (q : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  (q.1.1, q.1.2, q.2)

theorem surfacePt_spacePt (q : (ℝ × ℝ) × ℝ) : surfacePt (spacePt q) = q := rfl

theorem spacePt_surfacePt (p : ℝ × ℝ × ℝ) : spacePt (surfacePt p) = p := rfl

/-- Re-bracketing the coordinates of space is a homeomorphism. -/
def surfacePtHomeomorph : ℝ × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
  (Homeomorph.prodAssoc ℝ ℝ ℝ).symm

theorem coe_surfacePtHomeomorph : ⇑surfacePtHomeomorph = surfacePt := rfl

theorem coe_surfacePtHomeomorph_symm : ⇑surfacePtHomeomorph.symm = spacePt := rfl

theorem contDiff_surfacePt : ContDiff ℝ ∞ surfacePt :=
  (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd

theorem contDiff_spacePt : ContDiff ℝ ∞ spacePt :=
  contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)

/-- For maps from the plane times the line into a vector space, the differential between
manifolds is the derivative. -/
theorem mfderiv_plane_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (ℝ × ℝ) × ℝ → F) (q : (ℝ × ℝ) × ℝ) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) f q = fderiv ℝ f q := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_eq_fderiv

theorem hasFDerivAt_spacePt (q : (ℝ × ℝ) × ℝ) :
    HasFDerivAt spacePt
      ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) q :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).hasFDerivAt

/-- The differential of a map of the plane times the line into itself, as in
`RibbonGraphB.spaceMapDeriv`, is the derivative of the map read in space. -/
theorem spaceMapDeriv_plane {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G x) (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv (M := ℝ × ℝ) (fun q => surfacePt (G (spacePt q))) (surfacePt x) v =
      fderiv ℝ G x v := by
  have h : HasFDerivAt (fun q => G (spacePt q))
      ((fderiv ℝ G x).comp
        (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ))
      (surfacePt x) :=
    HasFDerivAt.comp (surfacePt x) (f := spacePt) (g := G) hG.hasFDerivAt
      (hasFDerivAt_spacePt _)
  have h1 := (h.fst.prodMk h.snd.fst).fderiv
  have h2 := h.snd.snd.fderiv
  unfold spaceMapDeriv
  rw [mfderiv_plane_prod, mfderiv_plane_prod]
  have e1 : (fun y : (ℝ × ℝ) × ℝ => (surfacePt (G (spacePt y))).1) =
      fun y => ((G (spacePt y)).1, (G (spacePt y)).2.1) := rfl
  have e2 : (fun y : (ℝ × ℝ) × ℝ => (surfacePt (G (spacePt y))).2) =
      fun y => (G (spacePt y)).2.2 := rfl
  rw [e1, e2, h1, h2]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem Figure.toSurface_injective : Function.Injective (Figure.toSurface (C := C)) := by
  have h1 : Function.Injective
      fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (surfacePt z.1, z.2) := by
    intro z z' h
    have h' : (surfacePt z.1, z.2) = (surfacePt z'.1, z'.2) := h
    exact Prod.ext (surfacePtHomeomorph.injective (Prod.mk.inj h').1) (Prod.mk.inj h').2
  have h2 : Function.Injective
      fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (surfacePt ∘ w.1, w.2) := by
    intro w w' h
    have h' : (surfacePt ∘ w.1, w.2) = (surfacePt ∘ w'.1, w'.2) := h
    refine Prod.ext (funext fun q => ?_) (Prod.mk.inj h').2
    exact surfacePtHomeomorph.injective (congrFun (Prod.mk.inj h').1 q)
  intro T T' h
  exact Prod.ext (h1.image_injective (congrArg Prod.fst h))
    (h2.image_injective (congrArg Prod.snd h))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure in space under a map that is differentiable at the points of the
figure, read in the plane times the line, is the image of the figure read there under the map
read there. -/
theorem Figure.toSurface_map {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T : Figure C}
    (hG : ∀ z ∈ T.1, DifferentiableAt ℝ G z.1) :
    (T.map G).toSurface = T.toSurface.mapSpace fun q => surfacePt (G (spacePt q)) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [Figure.toSurface, Figure.map, SurfaceFigure.mapSpace, mem_image]
    constructor
    · rintro ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩
      refine ⟨_, ⟨z₀, hz₀, rfl⟩, ?_⟩
      exact Prod.ext rfl (Prod.ext (spaceMapDeriv_plane (hG z₀ hz₀) z₀.2.1)
        (Prod.ext (spaceMapDeriv_plane (hG z₀ hz₀) z₀.2.2.1) rfl))
    · rintro ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩
      refine ⟨_, ⟨z₀, hz₀, rfl⟩, ?_⟩
      exact Prod.ext rfl (Prod.ext (spaceMapDeriv_plane (hG z₀ hz₀) z₀.2.1).symm
        (Prod.ext (spaceMapDeriv_plane (hG z₀ hz₀) z₀.2.2.1).symm rfl))
  · ext w
    simp only [Figure.toSurface, Figure.map, SurfaceFigure.mapSpace, mem_image]
    constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩
      exact ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩
      exact ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩

/-- A deformation of the plane times the line is smooth between manifolds exactly when it is
smooth between vector spaces. -/
theorem contMDiff_plane_deformation_iff {H : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × (ℝ × ℝ) × ℝ => H z.1 z.2) ↔
      ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) × ℝ => H z.1 z.2) := by
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have e : (prodChartedSpace ℝ ℝ ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) :
      ChartedSpace (ModelProd ℝ ((ℝ × ℝ) × ℝ)) (ℝ × (ℝ × ℝ) × ℝ)) =
      chartedSpaceSelf (ℝ × (ℝ × ℝ) × ℝ) := chartedSpaceSelf_prod
  erw [e]
  exact contMDiff_iff_contDiff

/-- The closure of the open square, with the heights in `[0, 1]`, is the closed cube. -/
theorem surfacePt_mem_closure_prod_iff (p : ℝ × ℝ × ℝ) :
    surfacePt p ∈ closure (openSquareOpens : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 ↔
      p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have e : closure (openSquareOpens : Set (ℝ × ℝ)) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    change closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = _
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
  rw [e]
  simp only [surfacePt, mem_prod, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero,
    Prod.fst_one, Prod.snd_one]
  tauto

variable {A B D : Boundary C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The parameters of the coupons of a figure in space can be forgotten before or after reading it
in the plane times the line. -/
theorem Figure.forgetParameters_toSurface (T : Figure C) :
    forgetParameters T.toSurface = Figure.toSurface (forgetParameters T) :=
  forgetParameters_image _ surfacePt

/-- An isotopy between diagrams over the square, read in the plane times the line, is an
isotopy between the diagrams over the open square of the plane that they are. -/
theorem Diagram.IsIsotopy.toSurface {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F F' : Diagram A B}
    (h : F.IsIsotopy H F') :
    F.toSurface.IsIsotopy (fun t q => surfacePt (H t (spacePt q))) F'.toSurface := by
  obtain ⟨hsm, h0, ⟨K, ⟨eK⟩, hKsub, hfix⟩, hmid, hend⟩ := h
  have hd : ∀ t, Differentiable ℝ (H t) := fun t =>
    (hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hmap : ∀ t, (F.figure.map (H t)).toSurface =
      F.toSurface.figure.mapSpace fun q => surfacePt (H t (spacePt q)) := fun t => by
    rw [Figure.toSurface_map fun z _ => hd t z.1, F.figure_toSurface]
  refine ⟨?_, ?_, ⟨surfacePt '' K, ⟨?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · have hc : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) × ℝ => surfacePt (H z.1 (spacePt z.2)) :=
      contDiff_surfacePt.comp
        (hsm.comp (contDiff_fst.prodMk (contDiff_spacePt.comp contDiff_snd)))
    exact (contMDiff_plane_deformation_iff
      (H := fun t q => surfacePt (H t (spacePt q)))).2 hc
  · intro q
    change surfacePt (H 0 (spacePt q)) = q
    rw [h0]
    rfl
  · exact (surfacePtHomeomorph.image K).symm.trans eK
  · rintro _ ⟨p, hp, rfl⟩
    exact (surfacePt_mem_closure_prod_iff p).2 (hKsub hp)
  · intro t q hq
    have hq' : spacePt q ∉ interior K := fun hmem => hq (by
      rw [← coe_surfacePtHomeomorph, ← surfacePtHomeomorph.image_interior]
      exact ⟨spacePt q, hmem, rfl⟩)
    change surfacePt (H t (spacePt q)) = q
    rw [hfix t _ hq']
    rfl
  · intro t ht
    obtain ⟨hinj, E, hE⟩ := hmid t ht
    refine ⟨?_, E.toSurface, ?_⟩
    · rw [F.support_toSurface]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ e
      have e' : H t p = H t p' := surfacePtHomeomorph.injective e
      rw [hinj hp hp' e']
    · rw [E.figure_toSurface, hE, hmap]
  · rw [F'.figure_toSurface, ← hmap, Figure.forgetParameters_toSurface, hend,
      Figure.forgetParameters_toSurface]

/-- An isotopy between the diagrams over the open square of the plane that two diagrams over
the square are, read in space, is an isotopy between the two diagrams. -/
theorem SurfaceDiagram.IsIsotopy.ofSurface {H : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    {F F' : Diagram A B}
    (h : F.toSurface.IsIsotopy H F'.toSurface) :
    F.IsIsotopy (fun t p => spacePt (H t (surfacePt p))) F' := by
  obtain ⟨hsm, h0, ⟨K, ⟨eK⟩, hKsub, hfix⟩, hmid, hend⟩ := h
  have hsm' : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => spacePt (H z.1 (surfacePt z.2)) :=
    contDiff_spacePt.comp ((contMDiff_plane_deformation_iff.1 hsm).comp
      (contDiff_fst.prodMk (contDiff_surfacePt.comp contDiff_snd)))
  have hd : ∀ t, Differentiable ℝ fun p => spacePt (H t (surfacePt p)) := fun t =>
    (hsm'.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hmap : ∀ t, (F.figure.map fun p => spacePt (H t (surfacePt p))).toSurface =
      F.toSurface.figure.mapSpace (H t) := fun t => by
    rw [Figure.toSurface_map fun z _ => hd t z.1, F.figure_toSurface]
    rfl
  refine ⟨hsm', ?_, ⟨spacePt '' K, ⟨?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    change spacePt (H 0 (surfacePt p)) = p
    rw [h0]
    rfl
  · exact (surfacePtHomeomorph.symm.image K).symm.trans eK
  · rintro _ ⟨q, hq, rfl⟩
    exact (surfacePt_mem_closure_prod_iff (spacePt q)).1 (hKsub hq)
  · intro t p hp
    have hp' : surfacePt p ∉ interior K := fun hmem => hp (by
      rw [← coe_surfacePtHomeomorph_symm, ← surfacePtHomeomorph.symm.image_interior]
      exact ⟨surfacePt p, hmem, rfl⟩)
    change spacePt (H t (surfacePt p)) = p
    rw [hfix t _ hp']
    rfl
  · intro t ht
    obtain ⟨hinj, E, hE⟩ := hmid t ht
    refine ⟨?_, E.ofSurface, ?_⟩
    · intro p hp p' hp' e
      have e' : H t (surfacePt p) = H t (surfacePt p') := surfacePtHomeomorph.symm.injective e
      rw [F.support_toSurface] at hinj
      exact surfacePtHomeomorph.injective (hinj ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩ e')
    · apply Figure.toSurface_injective
      rw [hmap, ← hE, ← E.ofSurface.figure_toSurface]
      exact congrArg SurfaceDiagram.figure (Diagram.surfaceEquiv.right_inv E)
  · apply Figure.toSurface_injective
    rw [← Figure.forgetParameters_toSurface, ← Figure.forgetParameters_toSurface, hmap, ← hend,
      F'.figure_toSurface]

/-- Over the open square of the plane, two diagrams are isotopic exactly when a motion of space is
an isotopy between the diagrams over the square. -/
theorem Diagram.isotopic_toSurface_iff (F F' : Diagram A B) :
    F.toSurface.IsotopicB F'.toSurface ↔ ∃ H, F.IsIsotopy H F' :=
  ⟨fun h => h.elim fun _ hH => ⟨_, SurfaceDiagram.IsIsotopy.ofSurface hH⟩,
    fun h => h.elim fun _ hH => ⟨_, Diagram.IsIsotopy.toSurface hH⟩⟩

/-- Over the open square of the plane, finitely many motions of space join two diagrams exactly when
finitely many motions of space lead from the one diagram over the square to the other. -/
theorem Diagram.isomorphic_toSurface_iff_eqvGen (F F' : Diagram A B) :
    Relation.EqvGen SurfaceDiagram.IsotopicB F.toSurface F'.toSurface ↔
      Relation.EqvGen (fun G G' : Diagram A B => ∃ H, G.IsIsotopy H G') F F' := by
  constructor
  · intro h
    have key (S S' : SurfaceDiagram openSquareOpens A.toSurface B.toSurface)
        (hS : Relation.EqvGen SurfaceDiagram.IsotopicB S S') :
        Relation.EqvGen (fun G G' : Diagram A B => ∃ H, G.IsIsotopy H G')
          (Diagram.surfaceEquiv.symm S) (Diagram.surfaceEquiv.symm S') := by
      induction hS with
      | rel S S' h =>
        obtain ⟨G, rfl⟩ := Diagram.surfaceEquiv.surjective S
        obtain ⟨G', rfl⟩ := Diagram.surfaceEquiv.surjective S'
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact .rel _ _ ((Diagram.isotopic_toSurface_iff G G').1 h)
      | refl S => exact .refl _
      | symm S S' _ ih => exact .symm _ _ ih
      | trans S S' S'' _ _ ih ih' => exact .trans _ _ _ ih ih'
    exact key _ _ h
  · intro h
    induction h with
    | rel G G' h => exact .rel _ _ ((Diagram.isotopic_toSurface_iff G G').2 h)
    | refl G => exact .refl _
    | symm G G' _ ih => exact .symm _ _ ih
    | trans G G' G'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Chains of isotopies over the open square of the plane are chains of isotopies over the
square. -/
theorem Diagram.isomorphic_of_eqvGen {S S' : SurfaceDiagram openSquareOpens A.toSurface B.toSurface}
    (h : Relation.EqvGen (isotopySystem openSquareOpens C).Iso S S') :
    S.ofSurface.Isomorphic S'.ofSurface := by
  have e (S : SurfaceDiagram openSquareOpens A.toSurface B.toSurface) :
      S.ofSurface.toSurface = S := Diagram.surfaceEquiv.right_inv S
  have step {S S' : SurfaceDiagram openSquareOpens A.toSurface B.toSurface}
      (h : FurtherNotions.RibbonGraphB.SurfaceDiagram.IsDeformationStep S S') :
      S.ofSurface.Isomorphic S'.ofSurface :=
    .rel _ _ (.inr ⟨_, _, rfl, isDeformationStep_toSurface_iff.1 (by rwa [e, e]), rfl⟩)
  induction h with
  | rel S S' h =>
    obtain h | h := h
    · induction h with
      | rel S S' h =>
        obtain h | h := h
        · exact .rel _ _ (.inl ((Diagram.isotopic_toSurface_iff _ _).1 (by rwa [e, e])))
        · exact step h
      | refl S => exact .refl _
      | symm S S' _ ih => exact .symm _ _ ih
      | trans S S' S'' _ _ ih ih' => exact .trans _ _ _ ih ih'
    · exact step h
  | refl S => exact .refl _
  | symm S S' _ ih => exact .symm _ _ ih
  | trans S S' S'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Over the open square of the plane, two diagrams are related by a chain of isotopies exactly when
the diagrams over the square are isomorphic. -/
theorem Diagram.isomorphic_toSurface_iff (F F' : Diagram A B) :
    Relation.EqvGen (isotopySystem openSquareOpens C).Iso F.toSurface F'.toSurface ↔
      F.Isomorphic F' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := Diagram.isomorphic_of_eqvGen h
    rwa [show F.toSurface.ofSurface = F from Diagram.surfaceEquiv.left_inv F,
      show F'.toSurface.ofSurface = F' from Diagram.surfaceEquiv.left_inv F'] at this
  · have key {F F' : Diagram A B} (h : F'.figure = F.figure) :
        Relation.EqvGen (isotopySystem openSquareOpens C).Iso F.toSurface F'.toSurface :=
      .rel _ _ (.inl (.rel _ _ (.inl ⟨_, (Diagram.isIsotopy_id h).toSurface⟩)))
    induction h with
    | rel F F' h =>
      obtain ⟨H, h⟩ | ⟨E, E', hE, h, hE'⟩ := h
      · exact .rel _ _ (.inl (.rel _ _ (.inl ⟨_, h.toSurface⟩)))
      · exact .trans _ _ _ (key hE) (.trans _ _ _
          (.rel _ _ (.inr (isDeformationStep_toSurface_iff.2 h))) (key hE'.symm))
    | refl F => exact .refl _
    | symm F F' _ ih => exact .symm _ _ ih
    | trans F F' F'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Diagrams over the square are isomorphic when a motion of space carries the one onto the other,
read over the open square of the plane. -/
theorem Diagram.isomorphic_of_toSurface {F F' : Diagram A B}
    (h : F.toSurface.Isomorphic F'.toSurface) : F.Isomorphic F' :=
  (Diagram.isomorphic_toSurface_iff F F').1 (.rel _ _ (.inl h))

/-- The retraction to a half of the cube, read in the plane times the line, is the retraction
over a surface. -/
theorem surfacePt_squeeze (top : Bool) (q : (ℝ × ℝ) × ℝ) :
    surfacePt (squeeze top (spacePt q)) = surfaceSqueeze top q :=
  rfl

theorem differentiable_squeeze (top : Bool) : Differentiable ℝ (squeeze top) := by
  unfold squeeze
  fun_prop

/-- The figure of a diagram over the square retracted to a half of the cube, read in the plane
times the line. -/
theorem Diagram.toSurface_figure_squeeze (F : Diagram A B) (top : Bool) :
    (F.figure.map (squeeze top)).toSurface = F.toSurface.figure.mapSpace (surfaceSqueeze top) := by
  rw [Figure.toSurface_map fun z _ => differentiable_squeeze top z.1, F.figure_toSurface]
  rfl

/-- Over the open square of the plane, a diagram is the stack of two diagrams exactly when the
diagrams over the square are so. -/
theorem Diagram.isStack_toSurface_iff (F : Diagram A B) (G : Diagram B D) (H : Diagram A D) :
    F.toSurface.IsStack G.toSurface H.toSurface ↔ F.IsStack G H := by
  have h1 : Function.Injective
      fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        ((((z.1.1, z.1.2.1), z.1.2.2), z.2) : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) := by
    intro z z' h
    exact Prod.ext (surfacePtHomeomorph.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have h2 : Function.Injective
      fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C =>
        (((fun q => (((w.1 q).1, (w.1 q).2.1), (w.1 q).2.2)), w.2) :
          (unitSquare → (ℝ × ℝ) × ℝ) × Arrow C) := by
    intro w w' h
    refine Prod.ext (funext fun q => ?_) (Prod.mk.inj h).2
    exact surfacePtHomeomorph.injective (congrFun (Prod.mk.inj h).1 q)
  unfold SurfaceDiagram.IsStack Diagram.IsStack
  rw [H.figure_toSurface, ← F.toSurface_figure_squeeze, ← G.toSurface_figure_squeeze]
  simp only [Figure.toSurface]
  rw [← image_union, ← image_union, h1.image_injective.eq_iff, h2.image_injective.eq_iff]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of vertical ribbons over a boundary of the square, read in the plane times the
line, is the figure of vertical ribbons over the boundary of the open square of the plane that
it is. -/
theorem Boundary.cylinder_toSurface (A : Boundary C) :
    A.toSurface.cylinder = A.cylinder.toSurface := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceBoundary.cylinder, Boundary.cylinder, Figure.toSurface, mem_ofPred_eq,
      mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩
      exact ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩
  · simp [SurfaceBoundary.cylinder, Boundary.cylinder, Figure.toSurface]

/-- Over the open square of the plane, a diagram consists of vertical ribbons exactly when the
diagram over the square does. -/
theorem Diagram.isVertical_toSurface_iff (E : Diagram A A) :
    E.toSurface.IsVertical ↔ E.IsVertical := by
  unfold SurfaceDiagram.IsVertical Diagram.IsVertical
  rw [E.figure_toSurface, A.cylinder_toSurface, Figure.toSurface_injective.eq_iff]

/-- The ribbon diagrams over the square are in one-to-one correspondence with the ribbon
diagrams over the open square of the plane, and isotopy, stacking and the diagrams of vertical
ribbons correspond. -/
def squareEquiv (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    (squareSystem C).Equiv (isotopySystem openSquareOpens C) where
  obj := Boundary.toSurface
  dia := Diagram.toSurface
  obj_bijective := Boundary.surfaceEquiv.bijective
  dia_bijective := fun _ _ => Diagram.surfaceEquiv.bijective
  eqvGen_iso_iff F F' := (Diagram.isomorphic_toSurface_iff F F').trans
    (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence _)).symm
  isStack_iff := Diagram.isStack_toSurface_iff
  isUnit_iff := Diagram.isVertical_toSurface_iff

namespace RibbonCat

variable (k : Type w) [CommRing k]

/-- The functor from the category of ribbon diagrams over the square to the linear combinations of
isotopy classes of ribbon diagrams over the open square of the plane: a boundary goes to the
boundary over the open square that it is, and the class of a diagram to the class of the diagram
over the open square that it is. It is linear, bijective on objects and bijective on the morphisms
between every two objects. -/
def surfaceFunctor (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    RibbonCat k C ⥤ Free k (isotopySystem openSquareOpens C).Presented :=
  toPresented (squareEquiv C) k

theorem surfaceFunctor_obj (A : Boundary C) :
    (surfaceFunctor k C).obj A =
      Free.of k ((isotopySystem openSquareOpens C).obj A.toSurface) :=
  rfl

/-- The functor sends the morphism of a diagram over the square to the morphism of the diagram
over the open square of the plane that it is. -/
theorem surfaceFunctor_map_toHom {A B : Boundary C} (F : Diagram A B) :
    (surfaceFunctor k C).map (X := A) (Y := B) (F.toHom k) =
      (Free.embedding k (isotopySystem openSquareOpens C).Presented).map
        ((isotopySystem openSquareOpens C).homMk F.toSurface) :=
  toPresented_map_toHom (squareEquiv C) k F

/-- The functor is bijective on objects. -/
theorem surfaceFunctor_obj_bijective : Function.Bijective (surfaceFunctor k C).obj :=
  toPresented_obj_bijective (squareEquiv C) k

/-- The functor is bijective on the morphisms between every two objects. -/
theorem surfaceFunctor_map_bijective (A B : Boundary C) :
    Function.Bijective ((surfaceFunctor k C).map (X := A) (Y := B)) :=
  toPresented_map_bijective (squareEquiv C) k A B

instance : (surfaceFunctor k C).Additive :=
  inferInstanceAs (toPresented (squareEquiv C) k).Additive

instance : (surfaceFunctor k C).Linear k :=
  inferInstanceAs ((toPresented (squareEquiv C) k).Linear k)

instance : (surfaceFunctor k C).Faithful where
  map_injective {A B} := (surfaceFunctor_map_bijective k A B).1

instance : (surfaceFunctor k C).Full where
  map_surjective {A B} := (surfaceFunctor_map_bijective k A B).2

instance : (surfaceFunctor k C).EssSurj where
  mem_essImage Y := by
    obtain ⟨A, rfl⟩ := (surfaceFunctor_obj_bijective k (C := C)).2 Y
    exact Functor.obj_mem_essImage _ A

/-- The category of ribbon diagrams over the square is equivalent to the category of ribbon
diagrams over the open square of the plane. -/
instance : (surfaceFunctor k C).IsEquivalence where

end RibbonCat

/-! ### Larger surfaces -/

section Inclusion

variable {U V : Opens M}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A boundary over the surface `U` as a boundary over a larger open subset `V` of the same
surface, with the same points: its image under the inclusion of `U` into `V`. -/
def SurfaceBoundary.inclusion (h : U ≤ V) (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C where
  pts := A.pts
  finite := A.finite
  mem_surface a ha := h (A.mem_surface a ha)
  framing_ne_zero := A.framing_ne_zero
  position_injective := A.position_injective

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

namespace SurfaceDiagram

variable {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- A diagram over the surface `U` as a diagram over a larger open subset `V` of the same
surface, with the same ribbons, coupons and framing: its image under the inclusion of `U` into
`V`, times the identity of the heights. -/
def inclusion (h : U ≤ V) (S : SurfaceDiagram U A B) :
    SurfaceDiagram V (A.inclusion h) (B.inclusion h) where
  graph := S.graph
  colouring := S.colouring
  strand := S.strand
  framing := S.framing
  plaque := S.plaque
  boundary_covered top a ha := S.boundary_covered top a (by cases top <;> exact ha)
  plaque_upward := S.plaque_upward
  strand_contMDiff := S.strand_contMDiff
  framing_contMDiff := S.framing_contMDiff
  plaque_contMDiff := S.plaque_contMDiff
  framing_independent := S.framing_independent
  plaque_immersion := S.plaque_immersion
  annular_periodic := S.annular_periodic
  strand_injective := S.strand_injective
  plaque_injective := S.plaque_injective
  strand_plaque := S.strand_plaque
  legs_attached := S.legs_attached
  strand_mem r s hs h' := ⟨h (S.strand_mem r s hs h').1, (S.strand_mem r s hs h').2⟩
  plaque_mem c q hq := ⟨h (S.plaque_mem c q hq).1, (S.plaque_mem c q hq).2⟩
  free_end b hb := by
    obtain ⟨top, a, ha, h'⟩ := S.free_end b hb
    exact ⟨top, a, by cases top <;> exact ha, h'⟩

/-- An isotopy between two diagrams over `U` is an isotopy between them over every larger open
subset `V`: the figures and the points of the diagrams are the same over `V`, and the 3-ball of
the isotopy lies over the closure of `U`, which the closure of `V` contains. -/
theorem IsIsotopy.inclusion (h : U ≤ V) {H : ℝ → M × ℝ → M × ℝ} {S S' : SurfaceDiagram U A B}
    (hH : IsIsotopy H S S') : IsIsotopy H (S.inclusion h) (S'.inclusion h) := by
  obtain ⟨h1, h2, ⟨K, hK, hKU, hKfix⟩, h4, h5⟩ := hH
  refine ⟨h1, h2, ⟨K, hK, hKU.trans (prod_mono (closure_mono h) Subset.rfl), hKfix⟩,
    fun t ht => ?_, h5⟩
  obtain ⟨hinj, E, hE⟩ := h4 t ht
  exact ⟨hinj, E.inclusion h, hE⟩

/-- A deformation through ribbon diagrams over `U` is one over every larger open subset. -/
theorem isDeformationStep_inclusion (h : U ≤ V) {S S' : SurfaceDiagram U A B}
    (hS : IsDeformationStep S S') : IsDeformationStep (S.inclusion h) (S'.inclusion h) := by
  obtain ⟨γ, ν, κ, hs, hD, h0, h1⟩ := hS
  exact ⟨γ, ν, κ, hs, fun t ht => ⟨(hD t ht).choose.inclusion h, (hD t ht).choose_spec⟩, h0, h1⟩

/-- Diagrams that are isomorphic over `U` are isomorphic over every larger open subset. -/
theorem Isomorphic.inclusion (h : U ≤ V) {S S' : SurfaceDiagram U A B} (hS : S.Isomorphic S') :
    (S.inclusion h).Isomorphic (S'.inclusion h) := by
  induction hS with
  | rel _ _ r =>
    exact Relation.EqvGen.rel _ _ (r.imp (fun ⟨H, hH⟩ => ⟨H, hH.inclusion h⟩)
      (isDeformationStep_inclusion h))
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A stack of two diagrams over `U` is a stack of them over every larger open subset. -/
theorem IsStack.inclusion (h : U ≤ V) {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D}
    {H : SurfaceDiagram U A D} (hS : F.IsStack G H) :
    (F.inclusion h).IsStack (G.inclusion h) (H.inclusion h) :=
  hS

/-- A diagram of vertical ribbons over `U` is one over every larger open subset. -/
theorem IsVertical.inclusion (h : U ≤ V) {E : SurfaceDiagram U A A} (hE : E.IsVertical) :
    (E.inclusion h).IsVertical :=
  hE

end SurfaceDiagram

/-- The functor from the category presented by the diagrams over `U` to the category presented
by the diagrams over a larger open subset `V` of the same surface that the inclusion of `U`
into `V` induces: a boundary goes to the same boundary over `V`, and the morphism of a diagram
to the morphism of the same diagram over `V`. -/
def presentedInclusion (h : U ≤ V) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : (surfaceSystem U C).Presented ⥤ (surfaceSystem V C).Presented :=
  StackSystem.lift (S := surfaceSystem U C)
    (fun A => (surfaceSystem V C).obj (A.inclusion h))
    (fun D => (surfaceSystem V C).homMk (D.inclusion h))
    (fun r => StackSystem.homMk_eq_of_iso (S := surfaceSystem V C) (r.inclusion h))
    (fun r => StackSystem.homMk_comp_homMk (S := surfaceSystem V C) (r.inclusion h))
    (fun r => StackSystem.homMk_eq_id (S := surfaceSystem V C) (r.inclusion h))

theorem presentedInclusion_map_homMk (h : U ≤ V) {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (S : SurfaceDiagram U A B) :
    (presentedInclusion h C).map ((surfaceSystem U C).homMk S) =
      (surfaceSystem V C).homMk (S.inclusion h) :=
  rfl

end Inclusion

/-! ### Linear combinations of the morphisms of two categories -/

section FreeFunctor

variable (k : Type w) [CommRing k] {𝒞 : Type*} [Category 𝒞] {𝒟 : Type*} [Category 𝒟]
  (F : 𝒞 ⥤ 𝒟)

/-- Sending a linear combination of morphisms of a category to the same linear combination of
their images under a functor is compatible with the composition of linear combinations. -/
theorem mapDomain_map_comp {X Y Z : 𝒞} (f : (X ⟶ Y) →₀ k) (g : (Y ⟶ Z) →₀ k) :
    Finsupp.mapDomain F.map
        (f.sum fun f' s => g.sum fun g' t => Finsupp.single (f' ≫ g') (s * t)) =
      (Finsupp.mapDomain F.map f).sum fun f' s =>
        (Finsupp.mapDomain F.map g).sum fun g' t => Finsupp.single (f' ≫ g') (s * t) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' =>
    rw [Finsupp.sum_add_index' (by simp) (by intro a b₁ b₂; simp [add_mul, Finsupp.sum_add]),
      Finsupp.mapDomain_add, hf, hf', Finsupp.mapDomain_add,
      Finsupp.sum_add_index' (by simp) (by intro a b₁ b₂; simp [add_mul, Finsupp.sum_add])]
  | single a x =>
    rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' =>
      rw [Finsupp.sum_add_index' (by simp) (by intro a b₁ b₂; simp [mul_add]),
        Finsupp.mapDomain_add, hg, hg', Finsupp.mapDomain_add,
        Finsupp.sum_add_index' (by simp) (by intro a b₁ b₂; simp [mul_add])]
    | single b y => simp [Finsupp.mapDomain_single]

/-- The image of the identity of an object, as a linear combination, is the identity of the
image of the object. -/
theorem mapDomain_map_id (X : 𝒞) :
    Finsupp.mapDomain F.map (Finsupp.single (𝟙 X) (1 : k)) = Finsupp.single (𝟙 (F.obj X)) 1 := by
  rw [Finsupp.mapDomain_single, F.map_id]

set_option backward.isDefEq.respectTransparency false in
/-- The linear functor between the categories of linear combinations of morphisms that a
functor induces: the same on objects, and a linear combination of morphisms goes to the same
linear combination of their images. -/
def freeFunctor : Free k 𝒞 ⥤ Free k 𝒟 where
  obj X := Free.of k (F.obj X)
  map f := Finsupp.mapDomain F.map f
  map_id X := mapDomain_map_id k F X
  map_comp f g := mapDomain_map_comp k F f g

set_option backward.isDefEq.respectTransparency false in
/-- The induced functor sends a morphism, as a linear combination, to its image. -/
theorem freeFunctor_map_embedding {X Y : 𝒞} (f : X ⟶ Y) :
    (freeFunctor k F).map (X := Free.of k X) (Y := Free.of k Y) ((Free.embedding k 𝒞).map f) =
      (Free.embedding k 𝒟).map (X := F.obj X) (Y := F.obj Y) (F.map f) :=
  Finsupp.mapDomain_single

set_option backward.isDefEq.respectTransparency false in
instance : (freeFunctor k F).Additive where
  map_add := Finsupp.mapDomain_add

set_option backward.isDefEq.respectTransparency false in
instance : (freeFunctor k F).Linear k where
  map_smul f r := Finsupp.mapDomain_smul (R := k) r f

end FreeFunctor

namespace SurfaceRibbonCat

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U V : Opens M} (k : Type w)
  [CommRing k]

/-- The functor from the category of ribbon diagrams over the surface `U` to the category of
ribbon diagrams over a larger open subset `V` of the same oriented surface that the inclusion
of `U` into `V` induces. A boundary goes to the same boundary over `V`, and a linear
combination of morphisms of diagrams to the same linear combination of the morphisms of the
same diagrams over `V`. It is linear. -/
def inclusion (h : U ≤ V) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :
    Free k (surfaceSystem U C).Presented ⥤ Free k (surfaceSystem V C).Presented :=
  freeFunctor k (presentedInclusion h C)

/-- The functor sends a boundary over `U` to the same boundary over `V`. -/
theorem inclusion_obj (h : U ≤ V) (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (inclusion k h C).obj (Free.of k ((surfaceSystem U C).obj A)) =
      Free.of k ((surfaceSystem V C).obj (A.inclusion h)) :=
  rfl

/-- The functor sends the morphism of a diagram over `U` to the morphism of the same diagram
over `V`. -/
theorem inclusion_map_homMk (h : U ≤ V) {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (S : SurfaceDiagram U A B) :
    (inclusion k h C).map
        ((Free.embedding k (surfaceSystem U C).Presented).map ((surfaceSystem U C).homMk S)) =
      (Free.embedding k (surfaceSystem V C).Presented).map
        ((surfaceSystem V C).homMk (S.inclusion h)) :=
  (freeFunctor_map_embedding k (presentedInclusion h C) _).trans
    (congrArg (Free.embedding k (surfaceSystem V C).Presented).map
      (presentedInclusion_map_homMk h S))

instance (h : U ≤ V) : (inclusion k h C).Additive :=
  inferInstanceAs (freeFunctor k (presentedInclusion h C)).Additive

instance (h : U ≤ V) : (inclusion k h C).Linear k :=
  inferInstanceAs ((freeFunctor k (presentedInclusion h C)).Linear k)

end SurfaceRibbonCat

/-! ### From the open square of the plane to the square -/

namespace RibbonCat

variable (k : Type w) [CommRing k]

/-- The functor that sends the morphism of a ribbon diagram over a surface to its isotopy class. -/
def isotopyClass [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] (U : Opens M) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    (surfaceSystem U C).Presented ⥤ (isotopySystem U C).Presented :=
  StackSystem.lift (S := surfaceSystem U C) (isotopySystem U C).obj (isotopySystem U C).homMk
    (fun r => StackSystem.homMk_eq_of_iso (S := isotopySystem U C) (Or.inl r))
    (fun r => StackSystem.homMk_comp_homMk (S := isotopySystem U C) r)
    (fun r => StackSystem.homMk_eq_id (S := isotopySystem U C) r)

/-- The morphisms over the square are those over the open square of the plane, up to isotopy. -/
def surfaceHom (A B : Boundary C) : RibbonCat.Hom k A B ≃ₗ[k]
    (Free.of k ((isotopySystem openSquareOpens C).obj A.toSurface) ⟶
      Free.of k ((isotopySystem openSquareOpens C).obj B.toSurface)) :=
  let φ : RibbonCat.Hom k A B →ₗ[k]
      (Free.of k ((isotopySystem openSquareOpens C).obj A.toSurface) ⟶
        Free.of k ((isotopySystem openSquareOpens C).obj B.toSurface)) :=
    (surfaceFunctor k C).mapLinearMap k (X := A) (Y := B)
  LinearEquiv.ofBijective φ (surfaceFunctor_map_bijective k A B)

/-- **The morphisms over the square from those over the open square of the plane**: a linear
combination of ribbon diagrams over the open square goes to the same linear combination of diagrams
over the square, up to isotopy. -/
def ofSurface (A B : Boundary C) :
    (Free.of k ((surfaceSystem openSquareOpens C).obj A.toSurface) ⟶
      Free.of k ((surfaceSystem openSquareOpens C).obj B.toSurface)) →ₗ[k] RibbonCat.Hom k A B :=
  (surfaceHom k A B).symm.toLinearMap ∘ₗ
    (freeFunctor k (isotopyClass openSquareOpens C)).mapLinearMap k

/-- The morphism of a diagram over the open square of the plane goes to the morphism of the diagram
over the square. -/
theorem ofSurface_homMk {A B : Boundary C} (F : Diagram A B) :
    ofSurface k A B ((Free.embedding k (surfaceSystem openSquareOpens C).Presented).map
      ((surfaceSystem openSquareOpens C).homMk F.toSurface)) = F.toHom k := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine (freeFunctor_map_embedding k (isotopyClass openSquareOpens C) _).trans ?_
  exact (surfaceFunctor_map_toHom k F).symm

/-- The composite of morphisms over the open square goes to the composite over the square. -/
theorem ofSurface_comp {A B D : Boundary C}
    (f : Free.of k ((surfaceSystem openSquareOpens C).obj A.toSurface) ⟶
      Free.of k ((surfaceSystem openSquareOpens C).obj B.toSurface))
    (g : Free.of k ((surfaceSystem openSquareOpens C).obj B.toSurface) ⟶
      Free.of k ((surfaceSystem openSquareOpens C).obj D.toSurface)) :
    ofSurface k A D (f ≫ g) = stackHom k (ofSurface k A B f) (ofSurface k B D g) := by
  have hf : (surfaceFunctor k C).map (X := A) (Y := B) (ofSurface k A B f) =
      (freeFunctor k (isotopyClass openSquareOpens C)).map f :=
    (surfaceHom k A B).apply_symm_apply _
  have hg : (surfaceFunctor k C).map (X := B) (Y := D) (ofSurface k B D g) =
      (freeFunctor k (isotopyClass openSquareOpens C)).map g :=
    (surfaceHom k B D).apply_symm_apply _
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine ((freeFunctor k (isotopyClass openSquareOpens C)).map_comp f g).trans ?_
  rw [← hf, ← hg]
  exact ((surfaceFunctor k C).map_comp (X := A) (Y := B) (Z := D) _ _).symm

/-- Every morphism over the square comes from the open square of the plane. -/
theorem ofSurface_surjective (A B : Boundary C) : Function.Surjective (ofSurface k A B) := by
  intro f
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨f, rfl⟩ := hf
    obtain ⟨g, rfl⟩ := hg
    exact ⟨f + g, map_add _ f g⟩
  | single q x =>
    obtain ⟨F, rfl⟩ := Quot.exists_rep q
    refine ⟨x • _, (map_smul _ x _).trans ((congrArg (x • ·) (ofSurface_homMk k F)).trans ?_)⟩
    simp only [Diagram.toHom, Finsupp.smul_single, smul_eq_mul, mul_one]

end RibbonCat

end RibbonGraphB

end
