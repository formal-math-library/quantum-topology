import Canon.MainEquivalence.LinePrestack

/-!
# The morphism to the prestack of lines of an inverse image

The morphism to the prestack of lines of the inverse image of a line is the composite, up to the
identification of equal algebras.

## Main definitions

* `LanglandsStatement.StackLine.pullbackToLines`: the transformation to the composite.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace LanglandsStatement.StackLine

variable {k : Type u} [CommRing k]

/-- A module over an equal algebra as a point of the prestack of lines. -/
def transportHom {R S : CommAlgCat.{u} k} (h : R = S) (M : ModuleCat.{u} S)
    [Module.Invertible S M] :
    LinePoint.Hom ⟨R, transportModule h M, invertible_transportModule h M⟩
      ⟨S, M, inferInstance⟩ where
  base := eqToHom h
  map := { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  span_range := top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩

variable {Y Z : ClassicalPrestack k}

/-- The morphism to the prestack of lines of an inverse image. -/
def pullbackToLines (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (M : StackLine Z) :
    (M.pullback F).toLines ⟶ F.comp M.toLines where
  app a := transportHom (F.w_obj a).symm (M.module (F.obj a))
  naturality a b φ := LinePoint.Hom.ext_apply
    (by
      change Y.p.map φ ≫ eqToHom (F.w_obj b).symm = eqToHom (F.w_obj a).symm ≫ Z.p.map (F.map φ)
      simp [map_eq_conj F φ]) fun _ => rfl
  isHomLift' a := IsHomLift.of_fac _ _ _ rfl (F.w_obj a)
    (by
      change 𝟙 (Y.p.obj a) = 𝟙 _ ≫ eqToHom (F.w_obj a).symm ≫ eqToHom (F.w_obj a)
      simp)

end LanglandsStatement.StackLine

end
