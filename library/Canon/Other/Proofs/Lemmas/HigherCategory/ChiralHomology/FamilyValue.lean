import Canon.Other.Proofs.HigherCategory.Quasicategory.ClassifyingDiagram
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section

/-!
# Families read off the simplices of a mapping simplicial set

A `q`-simplex of the maps from `Δ[l]` into a simplicial set is a map out of `Δ[l] × Δ[q]`; read on
the small simplices it gives the values of a family with these parameters.

## Main definitions

* `Canon.raiseParameters`, the comparison of the small and large products of two simplices;
* `Canon.familyValue`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

universe u

namespace Canon

variable {l l' q q' : SimplexCategory} {X Y : SSet.{u}}

/-- The product of two small simplices, in the large ones. -/
def raiseParameters (l q : SimplexCategory) :
    SSet.uliftFunctor.{u, 0}.obj (SSet.stdSimplex.obj l ⊗ SSet.stdSimplex.obj q) ⟶
      SSet.stdSimplex.{u}.obj l ⊗ SSet.stdSimplex.obj q where
  app _ := ↾fun x ↦ (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.down.1),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.down.2))

theorem raiseParameters_map (g : l' ⟶ l) (h : q' ⟶ q) :
    SSet.uliftFunctor.map (SSet.stdSimplex.map g ⊗ₘ SSet.stdSimplex.map h) ≫
        raiseParameters.{u} l q =
      raiseParameters l' q' ≫ (SSet.stdSimplex.map g ⊗ₘ SSet.stdSimplex.map h) :=
  rfl

/-- The map out of two small simplices given by a simplex of the maps out of the first. -/
noncomputable def familyValue
    (x : ((ihom (SSet.stdSimplex.{u}.obj l)).obj X).obj (op q)) :
    SSet.uliftFunctor.{u, 0}.obj (SSet.stdSimplex.obj l ⊗ SSet.stdSimplex.obj q) ⟶ X :=
  raiseParameters l q ≫ uncurry (SSet.yonedaEquiv.symm x)

theorem familyValue_map (x : ((ihom (SSet.stdSimplex.{u}.obj l)).obj X).obj (op q))
    (h : q' ⟶ q) :
    familyValue (((ihom (SSet.stdSimplex.obj l)).obj X).map h.op x) =
      SSet.uliftFunctor.map (SSet.stdSimplex.map (𝟙 l) ⊗ₘ SSet.stdSimplex.map h) ≫
        familyValue x := by
  rw [familyValue, familyValue, ← Category.assoc, raiseParameters_map, Category.assoc,
    ← SSet.yonedaEquiv_symm_naturality_left, uncurry_natural_left]
  have h₁ : SSet.stdSimplex.{u}.map (𝟙 l) = 𝟙 _ := SSet.stdSimplex.map_id l
  exact congrArg (fun a ↦ raiseParameters l q' ≫ a ≫ _)
    ((id_tensorHom _ _).symm.trans (congrArg (· ⊗ₘ SSet.stdSimplex.map h) h₁.symm))

theorem familyValue_ihom_map (x : ((ihom (SSet.stdSimplex.{u}.obj l)).obj X).obj (op q))
    (G : X ⟶ Y) :
    familyValue (((ihom (SSet.stdSimplex.obj l)).map G).app (op q) x) = familyValue x ≫ G := by
  rw [familyValue, familyValue, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp]

theorem familyValue_pre (x : ((ihom (SSet.stdSimplex.{u}.obj l)).obj X).obj (op q))
    (g : l' ⟶ l) :
    familyValue (((pre (SSet.stdSimplex.map g)).app X).app (op q) x) =
      SSet.uliftFunctor.map (SSet.stdSimplex.map g ⊗ₘ SSet.stdSimplex.map (𝟙 q)) ≫
        familyValue x := by
  rw [familyValue, familyValue, ← Category.assoc, raiseParameters_map, Category.assoc,
    ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
  rfl

end Canon
