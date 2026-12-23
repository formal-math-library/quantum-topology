import Canon.Bridge.Proofs.Export.Higher.SliceOverVertex
import Canon.InfinityFoundations.MappingSpace

/-!
# The transformation of the slice over a vertex, through the fat slice

The slice over a vertex, with its simplices of one dimension more, has a tautological
transformation from its projection to the constant map. It is the map from the slice to the fat
slice, each simplex of which is read as a simplex of arrows.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Export.SliceOverVertexBridge (iso)
open InfinityFoundations (collapseOver coneOver fatSliceOverArrow prismOver sliceOverToFat)

universe u

namespace Published3.Links.SliceHomotopy

variable {C : SSet.{u}} (x : C _⦋0⦌)

/-- The prism that a simplex of the slice gives in the fat slice, read as a simplex of arrows. -/
theorem whiskerLeft_uncurry {m : SimplexCategory} (s : (SSet.sliceOverVertex x).obj (op m)) :
    Δ[1] ◁ SSet.yonedaEquiv.symm s ≫
        MonoidalClosed.uncurry (sliceOverToFat x ≫ fatSliceOverArrow (SSet.const x)) =
      prismOver m ≫ collapseOver m ≫ SSet.yonedaEquiv.symm (coneOver s) := by
  rw [← MonoidalClosed.uncurry_natural_left, SSet.yonedaEquiv_symm_comp]
  refine Eq.trans ?_ (MonoidalClosed.uncurry_curry _)
  exact congrArg MonoidalClosed.uncurry (Equiv.symm_apply_apply _ _)

/-- The transformation from the projection of the slice over `x` to the constant map at `x` is
the map from the slice to the fat slice, read as a family of arrows. -/
theorem toConst_h_eq :
    (iso x).hom ▷ Δ[1] ≫ (SSet.overVertex.toConst x).h =
      (β_ (SSet.sliceOverVertex x) Δ[1]).hom ≫
        MonoidalClosed.uncurry (sliceOverToFat x ≫ fatSliceOverArrow (SSet.const x)) := by
  ext ⟨m⟩ ⟨s, t⟩
  have h := congrArg (fun f ↦ f.app (op m) (t, SSet.stdSimplex.objEquiv.symm (𝟙 m)))
    (whiskerLeft_uncurry x s)
  have hs : (SSet.yonedaEquiv.symm s).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m)) = s :=
    (SSet.yonedaEquiv_symm_app_objEquiv_symm s (𝟙 m)).trans (Functor.map_id_apply _ _ _)
  change (MonoidalClosed.uncurry (sliceOverToFat x ≫ fatSliceOverArrow (SSet.const x))).app (op m)
    (t, (SSet.yonedaEquiv.symm s).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m))) = _ at h
  rw [hs] at h
  refine Eq.trans ?_ (h.trans (SSet.yonedaEquiv_symm_app_objEquiv_symm (coneOver s) _)).symm
  refine congrArg (fun k ↦ C.map k (coneOver s)) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))))
  refine ite_congr rfl (fun _ ↦ ?_) (fun _ ↦ ?_)
  · rw [Export.SliceOverVertexBridge.inl_point]
    rfl
  · rw [Export.SliceOverVertexBridge.inr_point]
    rfl

end Published3.Links.SliceHomotopy
