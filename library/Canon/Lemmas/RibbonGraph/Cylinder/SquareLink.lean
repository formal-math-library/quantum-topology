/-
The structures on the ribbon diagrams over the square and the structures on those over the cylinder
over the open unit interval are given by the same diagrams.
-/
import Canon.Lemmas.RibbonGraph.Cylinder.Translate
import Canon.Lemmas.RibbonGraph.Surface.FigureEq

/-!
# The structures of the square and those of the cylinder over the open unit interval

The cylinder over the open unit interval is the open square, and a diagram over the square is a
diagram over this cylinder. In the category of the square (`RibbonGraphB.RibbonCat`) a diagram also
counts up to deformations that change the contact of its ribbons with its coupons, in the category
of the cylinder (`RibbonGraphB.SurfaceRibbonCat`) only up to motions of space. The structures on the
two categories are given by the same diagrams.

## Main results

* `RibbonGraphB.RibbonCat.exists_diagram_of_isJuxtaposition`: for structures of juxtaposition.
* `RibbonGraphB.RibbonCat.exists_diagram_of_isCrossingTwist`: for braidings and twists.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- An object of the square, as an object of the category of ribbon diagrams over the cylinder over
the open unit interval. -/
abbrev RibbonCat.toCylinder (A : RibbonCat k C) :
    SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C :=
  SurfaceRibbonCat.of k (Boundary.toSurface A)

variable (k) in
/-- The morphism that a diagram over the square gives in the category of ribbon diagrams over the
cylinder over the open unit interval. -/
abbrev Diagram.cylinderHom {A B : Boundary C} (F : Diagram A B) :
    RibbonCat.toCylinder (k := k) A ⟶ RibbonCat.toCylinder B :=
  F.toSurface.toHom k

/-- A diagram over the cylinder over the open unit interval with the figure of a diagram over the
square gives the morphism of the latter. -/
theorem Diagram.arrow_toHom_eq_cylinderHom {X₀ Y₀ : Boundary C} (E₀ : Diagram X₀ Y₀)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C}
    {E : SurfaceDiagram (cylinderOpens unitIntervalOpens) X Y} (hX : X₀.toSurface = X)
    (hY : Y₀.toSurface = Y) (hE : E.figure = E₀.toSurface.figure) :
    Arrow.mk (E.toHom k) = Arrow.mk (E₀.cylinderHom k) := by
  subst hX hY
  exact congrArg Arrow.mk (SurfaceRibbonCat.toHom_eq_of_figure_eq k hE.symm)

variable [M : MonoidalCategory (RibbonCat k C)]
  [N : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)]

/-- A monoidal structure of juxtaposition on the ribbon diagrams over the square and one on those
over the cylinder over the open unit interval have the same tensor product of objects and the same
unit object, and in both the tensor product of the morphisms of two diagrams, the associators and
the unitors are the morphisms of the same diagrams. -/
theorem RibbonCat.exists_diagram_of_isJuxtaposition
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    (h' : SurfaceRibbonCat.IsCylinderJuxtaposition unitIntervalOpens N) :
    (∀ A B : RibbonCat k C, toCylinder A ⊗ toCylinder B = toCylinder (A ⊗ B)) ∧
    𝟙_ _ = toCylinder (𝟙_ (RibbonCat k C)) ∧
    (∀ {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B'),
      ∃ H : Diagram (A.tensor A') (B.tensor B'),
        Arrow.mk (F.hom k ⊗ₘ G.hom k) = Arrow.mk (H.hom k) ∧
          Arrow.mk (F.cylinderHom k ⊗ₘ G.cylinderHom k) = Arrow.mk (H.cylinderHom k)) ∧
    (∀ A B D : RibbonCat k C,
      ∃ E : Diagram (Boundary.tensor (Boundary.tensor A B) D)
          (Boundary.tensor A (Boundary.tensor B D)),
        Arrow.mk (α_ A B D).hom = Arrow.mk (E.hom k) ∧
          Arrow.mk (α_ (toCylinder A) (toCylinder B) (toCylinder D)).hom =
            Arrow.mk (E.cylinderHom k)) ∧
    (∀ A : RibbonCat k C, ∃ E : Diagram (Boundary.tensor Boundary.empty A) A,
      Arrow.mk (λ_ A).hom = Arrow.mk (E.hom k) ∧
        Arrow.mk (λ_ (toCylinder A)).hom = Arrow.mk (E.cylinderHom k)) ∧
    ∀ A : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A Boundary.empty) A,
      Arrow.mk (ρ_ A).hom = Arrow.mk (E.hom k) ∧
        Arrow.mk (ρ_ (toCylinder A)).hom = Arrow.mk (E.cylinderHom k) := by
  refine ⟨fun A B => ?_, ?_, fun {A B A' B'} F G => ?_, fun A B D => ?_, fun A => ?_, fun A => ?_⟩
  · rw [h.1 A B]
    exact (h'.2.1 _ _).trans (congrArg _ (Boundary.toSurface_tensor A B).symm)
  · rw [h.2.1]
    exact h'.2.2.1.trans (congrArg _ Boundary.toSurface_empty.symm)
  · obtain ⟨H, hH, e⟩ := h.2.2.2.2.2.2.1 F G
    obtain ⟨H', hH', e'⟩ := h'.2.2.2.2.2.2.2.1 F.toSurface G.toSurface
    exact ⟨H, e, e'.trans (H.arrow_toHom_eq_cylinderHom (Boundary.toSurface_tensor A A')
      (Boundary.toSurface_tensor B B')
      ((show H'.figure = _ from hH').trans hH.figure_toSurface.symm))⟩
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.1 A B D
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.2.1 (Boundary.toSurface A)
      (Boundary.toSurface B) (Boundary.toSurface D)
    refine ⟨E, e, e'.trans (Diagram.arrow_toHom_eq_cylinderHom E ?_ ?_ (hE'.trans ?_))⟩
    · exact (Boundary.toSurface_tensor (Boundary.tensor A B) D).trans
        (congrArg (SurfaceBoundary.tensor · _) (Boundary.toSurface_tensor A B))
    · exact (Boundary.toSurface_tensor A (Boundary.tensor B D)).trans
        (congrArg (SurfaceBoundary.tensor _ ·) (Boundary.toSurface_tensor B D))
    · exact (Boundary.toSurface_assocFigure A B D).symm.trans
        ((congrArg Figure.toSurface hE).symm.trans E.figure_toSurface.symm)
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.2.1 A
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.2.2.1 (Boundary.toSurface A)
    refine ⟨E, e, e'.trans (Diagram.arrow_toHom_eq_cylinderHom E ?_ rfl (hE'.trans ?_))⟩
    · exact (Boundary.toSurface_tensor Boundary.empty A).trans
        (congrArg (SurfaceBoundary.tensor · _) Boundary.toSurface_empty)
    · exact (Boundary.toSurface_tubeFigure_slide_rHalf A).symm.trans
        ((congrArg Figure.toSurface hE).symm.trans E.figure_toSurface.symm)
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.2.2 A
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.2.2.2 (Boundary.toSurface A)
    refine ⟨E, e, e'.trans (Diagram.arrow_toHom_eq_cylinderHom E ?_ rfl (hE'.trans ?_))⟩
    · exact (Boundary.toSurface_tensor A Boundary.empty).trans
        (congrArg (SurfaceBoundary.tensor _ ·) Boundary.toSurface_empty)
    · exact (Boundary.toSurface_tubeFigure_slide_lHalf A).symm.trans
        ((congrArg Figure.toSurface hE).symm.trans E.figure_toSurface.symm)

/-- A structure of crossings and twists on the ribbon diagrams over the square and a ribbon
structure of the cylinder over the open unit interval have the same duals of objects, and in both
the braidings and the twists are the morphisms of the same diagrams. -/
theorem RibbonCat.exists_diagram_of_isCrossingTwist [Br : BraidedCategory (RibbonCat k C)]
    [Rg : RightRigidCategory (RibbonCat k C)]
    [Rg' : RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)]
    {Br' : HasIntervalComponents unitIntervalOpens →
      BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    {ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)}
    {ϑ' : HasIntervalComponents unitIntervalOpens →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C))}
    (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (h' : SurfaceRibbonCat.IsCylinderRibbon unitIntervalOpens N Rg' Br' ϑ')
    (hJ : HasIntervalComponents unitIntervalOpens) :
    (∀ A : RibbonCat k C, (toCylinder A)ᘁ = toCylinder Aᘁ) ∧
    (∀ A B : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
      Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) ∧
        Arrow.mk ((Br' hJ).braiding (toCylinder A) (toCylinder B)).hom =
          Arrow.mk (E.cylinderHom k)) ∧
    ∀ A : RibbonCat k C, ∃ E : Diagram A A, Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k) ∧
      Arrow.mk ((ϑ' hJ).hom.app (toCylinder A)) = Arrow.mk (E.cylinderHom k) := by
  have hσ : ∀ _ : Fin 1, IsIntervalComponent unitIntervalOpens
      (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := fun _ => isIntervalComponent_unitIntervalOpens
  have hd : Pairwise fun i j : Fin 1 =>
      Disjoint (stripBase (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))))
        (stripBase (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hp (X : Boundary C) : X.toSurface.pts =
      ⋃ _ : Fin 1, stripPts (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) X := by
    rw [iUnion_const, (hσ 0).stripPts_eq]
  refine ⟨fun A => ?_, fun A B => ?_, fun A => ?_⟩
  · rw [h.2.2.2.1 A]
    exact (h'.2.1 _).trans (congrArg _ (Boundary.toSurface_dual A).symm)
  · obtain ⟨E, hE, e⟩ := h.2.1 A B
    obtain ⟨E', hE', e'⟩ := (h'.2.2.2.2 hJ).1 1 (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
      (fun _ => A) (fun _ => B) (Boundary.toSurface A) (Boundary.toSurface B) hσ hd (hp A) (hp B)
    refine ⟨E, e, e'.trans (Diagram.arrow_toHom_eq_cylinderHom E (Boundary.toSurface_tensor A B)
      (Boundary.toSurface_tensor B A) (hE'.trans ?_))⟩
    rw [iSup_const, (hσ 0).stripSpace_eq_surfacePt, Figure.push_surfacePt]
    exact (congrArg Figure.toSurface hE).symm.trans E.figure_toSurface.symm
  · obtain ⟨E, hE, e⟩ := h.2.2.1 A
    obtain ⟨E', hE', e'⟩ := (h'.2.2.2.2 hJ).2.1 1 (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
      (fun _ => A) (Boundary.toSurface A) hσ hd (hp A)
    refine ⟨E, e, e'.trans (Diagram.arrow_toHom_eq_cylinderHom E rfl rfl (hE'.trans ?_))⟩
    rw [iSup_const, (hσ 0).stripSpace_eq_surfacePt, Figure.push_surfacePt]
    exact (congrArg Figure.toSurface hE).symm.trans E.figure_toSurface.symm

end RibbonGraphB

end
