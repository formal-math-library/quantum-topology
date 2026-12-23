/-
Two structures of juxtaposition on the category of ribbon diagrams over a cylinder agree on
objects, on the unit, on the morphisms of diagrams and in their structure isomorphisms.
-/
import Canon.RibbonGraph.Cylinder
import Canon.Lemmas.RibbonGraph.Surface.FigureEq

/-!
# The structure of juxtaposition over a cylinder is determined

The condition `RibbonGraphB.SurfaceRibbonCat.IsCylinderJuxtaposition` names the tensor product
of two objects and the unit object, and it gives the tensor product of the morphisms of two
diagrams, the associator and the unitors by the figures of diagrams. Over a Hausdorff surface
two diagrams with the same figure give the same morphism of the category of ribbon diagrams
(`RibbonGraphB.SurfaceRibbonCat.toHom_eq_of_figure_eq`), so two structures that satisfy the
condition agree in all of these
(`RibbonGraphB.SurfaceRibbonCat.IsCylinderJuxtaposition.eq_of_isCylinderJuxtaposition`).
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

namespace RibbonGraphB

namespace SurfaceRibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (N × ℝ)] [IsOrientedAtlas (N × ℝ)] [ChartedSpace ℝ N]
  {k : Type w} [CommRing k] {J : Opens N}

/-- Over a Hausdorff 1-manifold two monoidal structures of juxtaposition on the category of
ribbon diagrams over the cylinder agree: they have the same tensor products of objects and the
same unit object, the same tensor product of the morphisms of any two diagrams, and the same
associators and unitors of objects; morphisms are compared as arrows. -/
theorem IsCylinderJuxtaposition.eq_of_isCylinderJuxtaposition [T2Space N]
    {M M' : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    (h : IsCylinderJuxtaposition J M) (h' : IsCylinderJuxtaposition J M') :
    (∀ A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
      M.tensorObj (of k A) (of k B) = M'.tensorObj (of k A) (of k B)) ∧
    M.tensorUnit = M'.tensorUnit ∧
    (∀ {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C}
      (F : SurfaceDiagram (cylinderOpens J) A B) (G : SurfaceDiagram (cylinderOpens J) A' B'),
      Arrow.mk (M.tensorHom (F.toHom k) (G.toHom k)) =
        Arrow.mk (M'.tensorHom (F.toHom k) (G.toHom k))) ∧
    (∀ A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
      Arrow.mk (M.associator (of k A) (of k B) (of k D)).hom =
        Arrow.mk (M'.associator (of k A) (of k B) (of k D)).hom) ∧
    (∀ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
      Arrow.mk (M.leftUnitor (of k A)).hom = Arrow.mk (M'.leftUnitor (of k A)).hom) ∧
    ∀ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
      Arrow.mk (M.rightUnitor (of k A)).hom = Arrow.mk (M'.rightUnitor (of k A)).hom := by
  refine ⟨fun A B => (h.2.1 A B).trans (h'.2.1 A B).symm, h.2.2.1.trans h'.2.2.1.symm,
    fun F G => ?_, fun A B D => ?_, fun A => ?_, fun A => ?_⟩
  · obtain ⟨H, hH, e⟩ := h.2.2.2.2.2.2.2.1 F G
    obtain ⟨H', hH', e'⟩ := h'.2.2.2.2.2.2.2.1 F G
    have hfig : H'.figure = H.figure := (show H'.figure = _ from hH').trans
      (show H.figure = _ from hH).symm
    exact e.trans ((congrArg Arrow.mk (toHom_eq_of_figure_eq k hfig)).trans e'.symm)
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.2.1 A B D
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.2.1 A B D
    exact e.trans ((congrArg Arrow.mk (toHom_eq_of_figure_eq k (hE'.trans hE.symm))).trans
      e'.symm)
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.2.2.1 A
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.2.2.1 A
    exact e.trans ((congrArg Arrow.mk (toHom_eq_of_figure_eq k (hE'.trans hE.symm))).trans
      e'.symm)
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.2.2.2 A
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.2.2.2 A
    exact e.trans ((congrArg Arrow.mk (toHom_eq_of_figure_eq k (hE'.trans hE.symm))).trans
      e'.symm)

end SurfaceRibbonCat

end RibbonGraphB
