import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Crystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SectionModule
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ActionPrimes

/-!
# Characteristic varieties of crystals from maps

The module of a crystal on a smooth affine chart consists of the maps from the free crystal of the
chart. So its characteristic variety is that of these maps, also if an algebra acts on the crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.characteristicPrimes_chartModule`: charts of a scheme.
* `SatakeTheory.CoarseFunctor.Joint.characteristicPrimes_chartModule_id`: affine schemes.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TensorProduct
open DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] {C : Type u} [CommRing C] [Algebra k C] {A : Type u} [CommRing A]
  [Algebra k A] {T : Type u} [CommRing T] [IsNoetherianRing T] {n : ℕ}
  (Φ : DifferentialFrame T (A ⊗[k] differentialOperators k C) n)

/-- The characteristic variety of a value of a functor that factors through that of a free
generator. -/
theorem characteristicPrimes_of_eq_comp {X Y : Type*} [Category* X] [Preadditive X] [Linear k X]
    [Category* Y] [Preadditive Y] [Linear k Y] [HasShift Y ℤ]
    {H : Y ⥤ ModuleCat.{u} (differentialOperators k C)} [H.Additive] [H.Linear k] {V : Y}
    {e : H.obj V} (h : IsFreeGenerator H e) {S : X ⥤ Y} [S.Additive] [S.Linear k]
    {H' : X ⥤ ModuleCat.{u} (differentialOperators k C)} [H'.Additive] [H'.Linear k]
    (hH : H' = S ⋙ H) {F : X} (α : A →ₐ[k] End F) :
    letI := coefficientModule ((H'.mapEndAlgHom F).comp α)
    Φ.characteristicPrimes (H'.obj F) =
      ActionHom.primes (D := differentialOperators k C) Φ h.action ((S.mapEndAlgHom F).comp α) := by
  subst hH
  let _ : Module (A ⊗[k] differentialOperators k C) (H.obj (S.obj F)) :=
    coefficientModule (((S ⋙ H).mapEndAlgHom F).comp α)
  exact h.characteristicPrimes_eq (β := (S.mapEndAlgHom F).comp α) Φ
    fun a P y => (((S ⋙ H).mapEndAlgHom F).comp α a).hom.map_smul P y

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [Algebra.Smooth k C]
  {W : Over (Spec (CommRingCat.of k))}
  (i : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)) ⟶ W)
  {F : Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj W)} (α : A →ₐ[k] End F) (d : ℤ)

/-- **The characteristic variety of a crystal on a chart** is that of the maps from the free
crystal. -/
theorem characteristicPrimes_chartModule :
    letI : Module (A ⊗[k] differentialOperators k C)
      ((chartModule (Frame.schemePoint i)).obj (F⟦d⟧)) :=
        coefficientModule (chartAction α (Frame.schemePoint i) d)
    Φ.characteristicPrimes ((chartModule (Frame.schemePoint i)).obj (F⟦d⟧)) =
      ActionHom.primes (D := differentialOperators k C) Φ (isFreeGenerator_crystalUnit k C).action
        (((inverse ((Scheme.schemePoints (CommRingCat.of k)).map i)).mapEndAlgHom _).comp
          (translateAction α d)) := by
  let H : Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj W) ⥤
    ModuleCat.{u} (differentialOperators k C) := chartModule (Frame.schemePoint i)
  have : H.Additive := inferInstanceAs (chartModule (Frame.schemePoint i)).Additive
  have : H.Linear k := inferInstanceAs ((chartModule (Frame.schemePoint i)).Linear k)
  exact characteristicPrimes_of_eq_comp Φ (isFreeGenerator_crystalUnit k C) (H' := H)
    (chartModule_schemePoint i) (translateAction α d)

/-- **The characteristic variety of a crystal on an affine scheme** is that of the maps from the
free crystal. -/
theorem characteristicPrimes_chartModule_id {N : AffineCrystals k C} (β : A →ₐ[k] End N) :
    letI : Module (A ⊗[k] differentialOperators k C)
      ((chartModule (Frame.schemePoint (𝟙 ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k C)))))).obj (N⟦d⟧)) :=
          coefficientModule (chartAction β (Frame.schemePoint (𝟙 _)) d)
    Φ.characteristicPrimes ((chartModule (Frame.schemePoint (𝟙 ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k C)))))).obj (N⟦d⟧)) =
      ActionHom.primes (D := differentialOperators k C) Φ (isFreeGenerator_crystalUnit k C).action
        (translateAction β d) := by
  let i := 𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))
  let H : AffineCrystals k C ⥤ ModuleCat.{u} (differentialOperators k C) :=
    chartModule (Frame.schemePoint i)
  have : H.Additive := inferInstanceAs (chartModule (Frame.schemePoint i)).Additive
  have : H.Linear k := inferInstanceAs ((chartModule (Frame.schemePoint i)).Linear k)
  exact characteristicPrimes_of_eq_comp Φ (isFreeGenerator_crystalUnit k C) (H' := H) (S := 𝟭 _)
    ((chartModule_schemePoint i).trans (congrArg (· ⋙ sectionModule k C)
      (inverse_schemePoints_map_id _))) (translateAction β d)

end SatakeTheory.CoarseFunctor.Joint

end
