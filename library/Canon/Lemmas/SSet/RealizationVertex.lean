import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.TopologicalSimplex

/-!
# Vertices of a simplicial set as points of its realization

A vertex `v` of a simplicial set `S` is a map `Δ[0] ⟶ S`, and so gives a point of the
realization `|S|`, the image of the one point of `|Δ[0]| ≅ Δ^0` (`SSet.toTopVertex`). Maps of
simplicial sets send the point of a vertex to the point of its image, and under `|Δ[n]| ≅ Δ^n`
the point of the vertex `i` of the standard simplex is the vertex `i` of the topological simplex.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- The point of the realization of a simplicial set given by a vertex. -/
noncomputable def toTopVertex (S : SSet.{u}) (v : S _⦋0⦌) : SSet.toTop.obj S :=
  SSet.toTop.map (SSet.yonedaEquiv.symm v) (SSet.toTopSimplex.inv.app ⦋0⦌ default)

/-- The realization of a map of simplicial sets sends the point of a vertex to the point of its
image. -/
theorem toTop_map_toTopVertex {S T : SSet.{u}} (f : S ⟶ T) (v : S _⦋0⦌) :
    SSet.toTop.map f (S.toTopVertex v) = T.toTopVertex (f.app (op ⦋0⦌) v) := by
  have h : SSet.toTop.map (SSet.yonedaEquiv.symm v) ≫ SSet.toTop.map f =
      SSet.toTop.map (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) v)) := by
    rw [← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
  exact ConcreteCategory.congr_hom h (SSet.toTopSimplex.inv.app ⦋0⦌ default)

/-- Under the homeomorphism `|Δ[n]| ≅ Δ^n` the point of a vertex `θ : [0] ⟶ [n]` of the standard
simplex is the vertex `θ 0` of the topological simplex. -/
theorem toTopSimplex_hom_toTopVertex (n : SimplexCategory) (θ : ⦋0⦌ ⟶ n) :
    SSet.toTopSimplex.{u}.hom.app n
        ((stdSimplex.obj n).toTopVertex (stdSimplex.objEquiv.symm θ)) =
      ULift.up (_root_.stdSimplex.vertex (θ.toOrderHom 0)) := by
  have h1 : SSet.yonedaEquiv.symm (stdSimplex.objEquiv.{u}.symm θ) =
      (stdSimplex : SimplexCategory ⥤ SSet.{u}).map θ :=
    SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_map θ).symm
  have h2 := ConcreteCategory.congr_hom (SSet.toTopSimplex.{u}.hom.naturality θ)
    (SSet.toTopSimplex.{u}.inv.app ⦋0⦌ default)
  have h3 : SSet.toTopSimplex.{u}.hom.app ⦋0⦌ (SSet.toTopSimplex.{u}.inv.app ⦋0⦌ default) =
      default :=
    ConcreteCategory.congr_hom (SSet.toTopSimplex.{u}.inv_hom_id_app ⦋0⦌) default
  have h4 : (default : SimplexCategory.toTop.{u}.obj ⦋0⦌) =
      ULift.up (_root_.stdSimplex.vertex (0 : Fin 1)) :=
    Subsingleton.elim _ _
  have h5 : SimplexCategory.toTop.{u}.map θ (ULift.up (_root_.stdSimplex.vertex (0 : Fin 1))) =
      ULift.up (_root_.stdSimplex.vertex (θ.toOrderHom 0)) :=
    congrArg ULift.up (_root_.stdSimplex.map_vertex _ _)
  rw [toTopVertex, h1]
  exact h2.trans ((congrArg (SimplexCategory.toTop.{u}.map θ) (h3.trans h4)).trans h5)

end SSet
