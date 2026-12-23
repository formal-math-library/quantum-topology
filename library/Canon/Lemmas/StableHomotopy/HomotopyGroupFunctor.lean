import Canon.Lemmas.StableHomotopy.Basic
import Mathlib.CategoryTheory.Localization.Construction

/-!
# The homotopy groups as functors on the homotopy category of spectra

The homotopy group `π_n` is a functor from spectra to sets that inverts the weak equivalences, so
it descends to the homotopy category `ho S`.  An isomorphism in `ho S` therefore induces bijections
of all homotopy groups, and a map of spectra that becomes invertible in `ho S` is a weak
equivalence.

## Main results

* `SequentialSpectrum.homotopyGroupFunctor n`: the functor `π_n` from spectra to sets.
* `SequentialSpectrum.hoHomotopyGroup n`: the induced functor `ho S ⥤ Type`.
* `SequentialSpectrum.weakEquivalences_iff_isIso`: the weak equivalences of spectra are exactly
  the maps that `S ⥤ ho S` makes invertible.
* `SequentialSpectrum.homotopyGroupEquivOfIso`: an isomorphism in `ho S` induces a bijection of
  homotopy groups.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- The functor `π_n` from spectra to sets. -/
noncomputable def homotopyGroupFunctor (n : ℤ) : SequentialSpectrum.{u} ⥤ Type u where
  obj X := X.homotopyGroup n
  map f := TypeCat.ofHom (f.homotopyGroupMap n)
  map_id _ := ConcreteCategory.hom_ext _ _ fun z => Hom.homotopyGroupMap_id n z
  map_comp f g := ConcreteCategory.hom_ext _ _ fun z => Hom.homotopyGroupMap_comp f g n z

/-- The value of the functor `π_n` on a map of spectra is the induced map of homotopy groups. -/
theorem homotopyGroupFunctor_map {X Y : SequentialSpectrum.{u}} (n : ℤ) (f : X ⟶ Y)
    (z : X.homotopyGroup n) : (homotopyGroupFunctor n).map f z = f.homotopyGroupMap n z :=
  rfl

/-- The functor `π_n` takes weak equivalences to bijections. -/
theorem homotopyGroupFunctor_isInvertedBy (n : ℤ) :
    weakEquivalences.{u}.IsInvertedBy (homotopyGroupFunctor n) := fun _ _ _ hf =>
  (isIso_iff_bijective _).2 (hf n)

/-- The functor `π_n` on the homotopy category of spectra. -/
noncomputable def hoHomotopyGroup (n : ℤ) : HomotopyCategory.{u} ⥤ Type u :=
  Localization.Construction.lift (homotopyGroupFunctor n) (homotopyGroupFunctor_isInvertedBy n)

/-- The functor `π_n` on `ho S` restricts to `π_n` on spectra. -/
theorem toHomotopyCategory_comp_hoHomotopyGroup (n : ℤ) :
    toHomotopyCategory.{u} ⋙ hoHomotopyGroup n = homotopyGroupFunctor n :=
  Localization.Construction.fac _ _

/-- On the image of a map of spectra, the functor `π_n` on `ho S` is the induced map of homotopy
groups. -/
theorem hoHomotopyGroup_map {X Y : SequentialSpectrum.{u}} (n : ℤ) (f : X ⟶ Y)
    (z : X.homotopyGroup n) :
    (hoHomotopyGroup n).map (toHomotopyCategory.map f) z = f.homotopyGroupMap n z :=
  rfl

/-- An isomorphism in the homotopy category of spectra induces a bijection of homotopy groups. -/
noncomputable def homotopyGroupEquivOfIso {X Y : SequentialSpectrum.{u}}
    (e : toHomotopyCategory.obj X ≅ toHomotopyCategory.obj Y) (n : ℤ) :
    X.homotopyGroup n ≃ Y.homotopyGroup n :=
  ((hoHomotopyGroup n).mapIso e).toEquiv

/-- The weak equivalences of spectra are exactly the maps that the functor `S ⥤ ho S` makes
invertible. -/
theorem weakEquivalences_iff_isIso {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) :
    weakEquivalences f ↔ IsIso (toHomotopyCategory.map f) := by
  constructor
  · intro hf
    exact weakEquivalences.Q_inverts f hf
  · intro hf n
    have h : IsIso ((hoHomotopyGroup n).map (toHomotopyCategory.map f)) := inferInstance
    exact (isIso_iff_bijective _).1 h

end SequentialSpectrum
