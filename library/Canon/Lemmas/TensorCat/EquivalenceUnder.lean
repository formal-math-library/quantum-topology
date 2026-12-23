/-
The inverse of a monoidal equivalence under a category.
-/
import Canon.Lemmas.TensorCat.Functor

/-!
# The inverse of a monoidal equivalence under a category

Let `ι : B ⥤ M` and `ι₀ : B ⥤ Z` be monoidal functors and `G : M ⥤ Z` a monoidal equivalence
with a monoidal isomorphism `ι ⋙ G ≅ ι₀`.  Then the inverse of `G` carries `ι₀` to `ι` by a
monoidal isomorphism.

* `TensorCat.inverseUnderIso`: the isomorphism `ι₀ ⋙ e.inverse ≅ ι` for an equivalence `e`.
* `TensorCat.isMonoidal_inverseUnderIso_hom`: it is monoidal.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory

namespace TensorCat

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]
  {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z]

/-- If an equivalence `e : M ≌ Z` carries a functor `ι : B ⥤ M` to `ι₀ : B ⥤ Z`, its inverse
carries `ι₀` to `ι`. -/
noncomputable def inverseUnderIso (e : M ≌ Z) (ι : B ⥤ M) (ι₀ : B ⥤ Z)
    (i : ι ⋙ e.functor ≅ ι₀) : ι₀ ⋙ e.inverse ≅ ι :=
  Functor.isoWhiskerRight i.symm e.inverse ≪≫ Functor.associator ι e.functor e.inverse ≪≫
    Functor.isoWhiskerLeft ι e.unitIso.symm ≪≫ ι.rightUnitor

/-- If a monoidal equivalence carries a monoidal functor `ι` to `ι₀` by a monoidal
isomorphism, its inverse, with the monoidal structure that Mathlib puts on it, carries `ι₀` to
`ι` by a monoidal isomorphism. -/
theorem isMonoidal_inverseUnderIso_hom (e : M ≌ Z) [e.functor.Monoidal] (ι : B ⥤ M)
    [ι.Monoidal] (ι₀ : B ⥤ Z) [ι₀.Monoidal] (i : ι ⋙ e.functor ≅ ι₀)
    [NatTrans.IsMonoidal i.hom] :
    letI := e.inverseMonoidal
    NatTrans.IsMonoidal (inverseUnderIso e ι ι₀ i).hom := by
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  have h2 : NatTrans.IsMonoidal (Functor.whiskerRight i.inv e.inverse) := inferInstance
  have h3 : NatTrans.IsMonoidal (Functor.whiskerLeft ι e.unitIso.inv) := inferInstance
  change NatTrans.IsMonoidal
    (Functor.whiskerRight i.inv e.inverse ≫ (Functor.associator ι e.functor e.inverse).hom ≫
      Functor.whiskerLeft ι e.unitIso.inv ≫ ι.rightUnitor.hom)
  infer_instance

end TensorCat
