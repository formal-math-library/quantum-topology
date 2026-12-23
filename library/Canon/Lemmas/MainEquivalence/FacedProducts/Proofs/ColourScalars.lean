import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.RestrictedScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Proofs.FactorScalars
import Mathlib.CategoryTheory.Center.Localization

/-!
# Multiplication of sheaves by scalars

The scalars of the ground field act on all sheaves on a prestack, in their monoidal homotopy
category.  Inverse images keep this action, and so do tensor products in each factor.

## Main definition

* `MainEquivalence.colourScalar`: multiplication by a scalar.

## Main results

* `MainEquivalence.toSheafColours_map_sectionScalar`: its values.
* `MainEquivalence.colourPullback_map_colourScalar`: inverse images.
* `MainEquivalence.colourScalar_whiskerRight`: tensor products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack InfinityCat
  InfinityCat.Operators LanglandsSpectral SatakeTheory

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The comparison of the homotopy categories of sheaves inverts nothing but isomorphisms. -/
theorem isLocalization_toSheafColours (Y : Prestack k) :
    (toSheafColours Y).IsLocalization (MorphismProperty.isomorphisms _) :=
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  .of_isEquivalence _ _ le_rfl

/-- **Multiplication by a scalar** of all sheaves on a prestack, in the monoidal homotopy
category. -/
def colourScalar (Y : Prestack k) (c : k) : CatCenter (sheafColours Y) :=
  have := isLocalization_toSheafColours Y
  CatCenter.localization (C := qcohHo.obj (op Y))
    { app M := sectionScalar M c, naturality _ _ f := (sectionScalar_comp f c).symm }
    (toSheafColours Y) (MorphismProperty.isomorphisms _)

/-- The multiplication by scalars in the homotopy category gives that in the monoidal one. -/
theorem toSheafColours_map_sectionScalar {Y : Prestack k} (M : qcohHo.obj (op Y)) (c : k) :
    (toSheafColours Y).map (sectionScalar M c) =
      (colourScalar Y c).app ((toSheafColours Y).obj M) := by
  rw [colourScalar, CatCenter.localization_app]

/-- **Inverse images** keep multiplication by scalars. -/
theorem colourPullback_map_colourScalar {X Y : Prestack k} (f : X ⟶ Y) (M : sheafColours Y)
    (c : k) : (colourPullback f).map ((colourScalar Y c).app M) =
      (colourScalar X c).app ((colourPullback f).obj M) := by
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  let e := (toSheafColours Y).objObjPreimageIso M
  let α : toSheafColours Y ⋙ colourPullback f ≅ sheafPullback f ⋙ toSheafColours X :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)
  let M₀ := (toSheafColours Y).objPreimage M
  have h : (colourPullback f).map ((colourScalar Y c).app ((toSheafColours Y).obj M₀)) =
      (colourScalar X c).app ((colourPullback f).obj ((toSheafColours Y).obj M₀)) := by
    rw [← toSheafColours_map_sectionScalar]
    refine (cancel_mono (α.hom.app M₀)).1 ((α.hom.naturality (sectionScalar M₀ c)).trans ?_)
    refine Eq.trans (congrArg (α.hom.app M₀ ≫ ·) ?_) ((colourScalar X c).naturality (α.hom.app M₀))
    exact (congrArg (toSheafColours X).map (map_underlyingPullback_sectionScalar f M₀ c)).trans
      (toSheafColours_map_sectionScalar _ c)
  refine (cancel_epi ((colourPullback f).map e.hom)).1 ?_
  refine ((colourPullback f).map_comp _ _).symm.trans ((congrArg (colourPullback f).map
    ((colourScalar Y c).naturality e.hom)).trans (((colourPullback f).map_comp _ _).trans ?_))
  exact (congrArg (· ≫ (colourPullback f).map e.hom) h).trans
    ((colourScalar X c).naturality ((colourPullback f).map e.hom)).symm

/-- **Multiplication of a factor by a scalar** is that of the tensor product. -/
theorem colourScalar_whiskerRight {Y : Prestack k} (M N : sheafColours Y) (c : k) :
    (colourScalar Y c).app M ▷ N = (colourScalar Y c).app (M ⊗ N) := by
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  let e := (toSheafColours Y).objObjPreimageIso M
  let e' := (toSheafColours Y).objObjPreimageIso N
  let i := (toSheafColours Y).objObjPreimageIso (M ⊗ N)
  have h := whiskerRight_sectionScalar_comp ((e.hom ⊗ₘ e'.hom) ≫ i.inv) c
  rw [toSheafColours_map_sectionScalar, toSheafColours_map_sectionScalar] at h
  have h₁ : (colourScalar Y c).app _ ≫ e.hom = e.hom ≫ (colourScalar Y c).app M :=
    ((colourScalar Y c).naturality e.hom).symm
  have h₂ : (colourScalar Y c).app _ ≫ i.inv = i.inv ≫ (colourScalar Y c).app _ :=
    ((colourScalar Y c).naturality i.inv).symm
  rw [← cancel_epi (e.hom ⊗ₘ e'.hom), ← cancel_mono i.inv, Category.assoc, Category.assoc, h₂,
    ← Category.assoc _ i.inv, ← h, tensorHom_comp_whiskerRight_assoc,
    whiskerRight_comp_tensorHom_assoc, h₁]

end MainEquivalence

end
