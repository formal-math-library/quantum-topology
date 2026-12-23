import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Products of schemes over a field

Projections from products with proper schemes are proper.  Products with a scheme keep proper maps
and immersions.

## Main results

* `SatakeTheory.Transforms.isProper_snd_left`, `SatakeTheory.Transforms.isProper_whiskerLeft_left`
* `SatakeTheory.Transforms.isImmersion_whiskerLeft_left`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry (Spec IsProper IsSeparated IsImmersion IsOpenImmersion QuasiCompact
  LocallyOfFiniteType)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {Y Z : Over (Spec (.of k))}

/-- Projections from products with proper schemes. -/
theorem isProper_snd_left (X Y : Over (Spec (.of k))) [IsProper X.hom] : IsProper (snd X Y).left :=
  inferInstanceAs (IsProper (pullback.snd X.hom Y.hom))

/-- Projections from products with proper schemes. -/
theorem isProper_fst_left (X Y : Over (Spec (.of k))) [IsProper Y.hom] : IsProper (fst X Y).left :=
  inferInstanceAs (IsProper (pullback.fst X.hom Y.hom))

/-- Products of proper maps with a scheme. -/
theorem isProper_whiskerLeft_left (X : Over (Spec (.of k))) (f : Y ⟶ Z) [IsProper f.left] :
    IsProper (X ◁ f).left :=
  MorphismProperty.of_isPullback (P := @IsProper)
    ((FourierMukai.isPullback_snd_whiskerLeft X f).map (Over.forget _)) ‹IsProper f.left›

/-- Products of immersions with a scheme. -/
theorem isImmersion_whiskerLeft_left (X : Over (Spec (.of k))) (f : Y ⟶ Z) [IsImmersion f.left] :
    IsImmersion (X ◁ f).left :=
  MorphismProperty.of_isPullback (P := @IsImmersion)
    ((FourierMukai.isPullback_snd_whiskerLeft X f).map (Over.forget _)) ‹IsImmersion f.left›

/-- Products of open immersions with a scheme. -/
theorem isOpenImmersion_whiskerRight_left (f : Y ⟶ Z) [IsOpenImmersion f.left]
    (X : Over (Spec (.of k))) : IsOpenImmersion (f ▷ X).left := by
  rw [Over.whiskerRight_left]
  infer_instance

/-- Products of separated schemes of finite type. -/
theorem finiteType_tensor_hom (X Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] :
    LocallyOfFiniteType (X ⊗ Y).hom ∧ QuasiCompact (X ⊗ Y).hom ∧ IsSeparated (X ⊗ Y).hom :=
  ⟨inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom)),
    inferInstanceAs (QuasiCompact (pullback.fst X.hom Y.hom ≫ X.hom)),
    inferInstanceAs (IsSeparated (pullback.fst X.hom Y.hom ≫ X.hom))⟩

end SatakeTheory.Transforms
