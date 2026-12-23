/-
Over the cylinder over the open unit interval the twist of a structure of the cylinder is not
the identity.
-/
import Canon.Lemmas.RibbonGraph.Cylinder.Translate
import Canon.Lemmas.RibbonGraph.Surface.Skein
import Canon.Lemmas.RibbonGraph.TwistIsomorphic

/-!
# The twist over the open unit interval is not the identity

Over a non-zero ring of coefficients two diagrams over the square give the same morphism only if
they are isomorphic, and a ribbon with a full turn of its framing is not isomorphic to a vertical
ribbon. So the morphism of a diagram with the figure of the full turn is not an identity, and a
structure of the cylinder over the open unit interval in the sense of
`RibbonGraphB.SurfaceRibbonCat.IsCylinderRibbon` does not have the identity as its twist.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- Over a non-zero ring of coefficients, for the object with one point at the centre of the
square, the morphism of a diagram with the figure of the full turn is not the identity. -/
theorem RibbonCat.hom_ne_id_of_figure_eq_fullTurn [Nontrivial k] {X : C} {d : Bool}
    {A : Boundary C} (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {T : Diagram A A}
    (hT : T.figure = A.tubeFigure Block.fullTurn) :
    T.hom k ≠ @CategoryStruct.id (RibbonCat k C) _ A := by
  intro h
  obtain ⟨E, hE⟩ := A.exists_isVertical
  have h1 : T.toHom k = E.toHom k := h.trans (RibbonCat.idHom_eq k hE)
  have h2 : Quot.mk Diagram.Isomorphic T = Quot.mk Diagram.Isomorphic E :=
    Finsupp.single_left_injective (one_ne_zero (α := k)) h1
  have h3 : Relation.EqvGen Diagram.Isomorphic T E := Quot.eqvGen_exact h2
  exact Twist.not_isomorphic_of_figure_eq_tubeFigure_fullTurn hA hT hE
    ((Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence Diagram.IsotopicB)).1 h3)

variable {k}

/-- Over a non-zero ring of coefficients, the twist of a structure of the cylinder over the
open unit interval is not the identity on the object with one point at the centre of the
square, framed by the direction of the interval. -/
theorem SurfaceRibbonCat.IsCylinderRibbon.twist_app_ne_id [Nontrivial k] (X : C) (d : Bool)
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {Br : HasIntervalComponents unitIntervalOpens →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {ϑ : HasIntervalComponents unitIntervalOpens →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C))}
    (H : SurfaceRibbonCat.IsCylinderRibbon unitIntervalOpens M Rg Br ϑ) :
    (ϑ hasIntervalComponents_unitIntervalOpens).hom.app (SurfaceRibbonCat.of k
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X d).toSurface) ≠
        𝟙 _ := by
  intro h
  have hσ : ∀ _ : Fin 1, IsIntervalComponent unitIntervalOpens
      (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := fun _ => isIntervalComponent_unitIntervalOpens
  obtain ⟨E, hE, harr⟩ := (H.2.2.2.2 hasIntervalComponents_unitIntervalOpens).2.1 1
    (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    (fun _ => Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X d)
    (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X d).toSurface hσ
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (by rw [iUnion_const, (hσ 0).stripPts_eq])
  rw [h] at harr
  have h1 : E.toHom k = 𝟙 _ := ((Arrow.mk_inj _ _).1 harr).symm
  obtain ⟨E₀, rfl⟩ := Diagram.surfaceEquiv.surjective E
  have hfig : E₀.figure = (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp)
      X d).tubeFigure Block.fullTurn := by
    apply Figure.toSurface_injective
    refine E₀.figure_toSurface.symm.trans (hE.trans ?_)
    rw [iSup_const, (hσ 0).stripSpace_eq_surfacePt, Figure.push_surfacePt]
  obtain ⟨V, hV⟩ := (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp)
    X d).exists_isVertical
  have h2 := congrArg (RibbonCat.ofSurface k _ _) (h1.trans
    (SurfaceRibbonCat.toHom_eq_id k ((Diagram.isVertical_toSurface_iff V).2 hV)).symm)
  exact RibbonCat.hom_ne_id_of_figure_eq_fullTurn k rfl hfig
    ((RibbonCat.ofSurface_homMk k E₀).symm.trans (h2.trans
      ((RibbonCat.ofSurface_homMk k V).trans (RibbonCat.idHom_eq k hV).symm)))

end RibbonGraphB

end
