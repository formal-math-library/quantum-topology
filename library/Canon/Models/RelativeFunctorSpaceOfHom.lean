import Canon.AlgebraicTopology.Quasicategory.Enriched.Equivalence

universe u

open CategoryTheory Limits Simplicial MonoidalClosed

namespace RelativeFunctorSpaceOfHom

/-- The vertex named by a functor `F` over `B` names `F`. -/
theorem toHom_ofHom {A B C : SSet.{u}} {f : A ⟶ B} {p : C ⟶ B} (F : A ⟶ C) (hF : F ≫ p = f) :
    SSet.relativeFunctorSpace.toHom (SSet.relativeFunctorSpace.ofHom F hF) = F := by
  rw [SSet.relativeFunctorSpace.toHom, SSet.homOfVertex, SSet.relativeFunctorSpace.ofHom,
    ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

end RelativeFunctorSpaceOfHom
