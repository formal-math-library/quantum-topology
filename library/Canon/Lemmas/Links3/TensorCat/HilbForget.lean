import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Published3.TensorCat.Hilb
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Finite-dimensional Hilbert spaces are a fusion category

The functor that forgets the inner products is a monoidal equivalence from the category of
finite-dimensional Hilbert spaces to the category of finite-dimensional complex vector spaces.

## Main definition and results

* `Published3.Hilb.forget`: the functor.
* `Published3.Hilb.isFusion`: the finite-dimensional Hilbert spaces form a fusion category.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Published3.Hilb

/-- The functor that forgets the inner products. -/
def forget : Hilb ⥤ FGModuleCat.{0} ℂ where
  obj X := FGModuleCat.of ℂ X.space
  map f := FGModuleCat.ofHom f

instance : forget.Faithful where
  map_injective h := congrArg (fun f => f.hom.hom) h

instance : forget.Full where
  map_surjective f := ⟨f.hom.hom, rfl⟩

instance : forget.EssSurj where
  mem_essImage V := ⟨⟨EuclideanSpace ℂ (Fin (Module.finrank ℂ V))⟩,
    ⟨((WithLp.linearEquiv 2 ℂ _).trans (Module.finBasis ℂ V).equivFun.symm).toFGModuleCatIso⟩⟩

instance : forget.IsEquivalence where

instance : forget.Additive where

instance : forget.Linear ℂ where

instance : forget.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      associativity := fun _ _ _ =>
        FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

instance : forget.Braided where
  braided _ _ := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The finite-dimensional Hilbert spaces form the same braided category as the finite-dimensional
complex vector spaces. -/
theorem isBraidedEquivalent_fgModuleCat :
    TensorCat.IsBraidedEquivalent ℂ Hilb (FGModuleCat.{0} ℂ) :=
  (TensorCat.isBraidedEquivalent_iff _ _ _).2
    ⟨forget.asEquivalence, inferInstanceAs forget.Braided, inferInstanceAs forget.Additive,
      inferInstanceAs (forget.Linear ℂ)⟩

/-- The finite-dimensional Hilbert spaces form a fusion category. -/
theorem isFusion : TensorCat.IsFusion ℂ Hilb :=
  have : TensorCat.IsFusion ℂ (FGModuleCat.{0} ℂ) := TensorCat.fgModuleCat_isFusion
  isBraidedEquivalent_fgModuleCat.isTensorEquivalent.symm.isFusion

end Published3.Hilb

end
