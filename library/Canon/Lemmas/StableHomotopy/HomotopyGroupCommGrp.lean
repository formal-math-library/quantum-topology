import Canon.Lemmas.StableHomotopy.HomotopyGroupFunctor
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# The homotopy groups as functors to abelian groups

The homotopy group `π_n` is a functor from spectra to abelian groups that inverts the weak
equivalences, so it descends to the homotopy category `ho S`.  Forgetting the group structures
gives the functors `π_n` to sets.

## Main definitions

* `SequentialSpectrum.homotopyGroupCommGrp n`: the functor `π_n` from spectra to abelian groups.
* `SequentialSpectrum.hoHomotopyGroupCommGrp n`: the induced functor on `ho S`.
* `SequentialSpectrum.homotopyGroupMulEquivOfIso e n`: the isomorphism of the groups `π_n` induced
  by an isomorphism `e` of `ho S`.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- The homotopy group `π_n` as a functor from spectra to abelian groups. -/
noncomputable def homotopyGroupCommGrp (n : ℤ) : SequentialSpectrum.{u} ⥤ CommGrpCat.{u} where
  obj X := X.homotopyGroup n
  map f := CommGrpCat.ofHom (Hom.homotopyGroupMap f n)
  map_id _ := CommGrpCat.hom_ext (MonoidHom.ext (Hom.homotopyGroupMap_id n))
  map_comp f g := CommGrpCat.hom_ext (MonoidHom.ext (Hom.homotopyGroupMap_comp f g n))

/-- The homotopy group `π_n` as a functor from the homotopy category of spectra to abelian
groups: a weak equivalence induces an isomorphism of `π_n`, so `π_n` descends to `ho S`. -/
noncomputable def hoHomotopyGroupCommGrp (n : ℤ) : HomotopyCategory.{u} ⥤ CommGrpCat.{u} :=
  Localization.Construction.lift (homotopyGroupCommGrp n) fun _ _ f hf =>
    (ConcreteCategory.isIso_iff_bijective ((homotopyGroupCommGrp n).map f)).2 (hf n)

variable {X Y : SequentialSpectrum.{u}}

/-- On the class of a map of spectra, the functor `π_n` on `ho S` is the induced homomorphism of
homotopy groups. -/
theorem hoHomotopyGroupCommGrp_map (n : ℤ) (f : X ⟶ Y) :
    ((hoHomotopyGroupCommGrp n).map (toHomotopyCategory.map f)).hom = f.homotopyGroupMap n :=
  rfl

/-- The functor `π_n` to abelian groups on `ho S` restricts to `π_n` on spectra. -/
theorem toHomotopyCategory_comp_hoHomotopyGroupCommGrp (n : ℤ) :
    toHomotopyCategory.{u} ⋙ hoHomotopyGroupCommGrp n = homotopyGroupCommGrp n :=
  Localization.Construction.fac _ _

/-- Forgetting the group structure of the functor `π_n` on `ho S` gives the functor `π_n` to
sets. -/
theorem hoHomotopyGroupCommGrp_comp_forget (n : ℤ) :
    hoHomotopyGroupCommGrp.{u} n ⋙ forget CommGrpCat = hoHomotopyGroup n :=
  Localization.Construction.uniq _ _ rfl

/-- The functor `π_n` to sets on `ho S` is given on morphisms by the underlying maps of the
homomorphisms of the functor `π_n` to abelian groups. -/
theorem hoHomotopyGroup_map_apply (n : ℤ) {A B : HomotopyCategory.{u}} (φ : A ⟶ B)
    (z : (hoHomotopyGroupCommGrp n).obj A) :
    (hoHomotopyGroup n).map φ z = ((hoHomotopyGroupCommGrp n).map φ).hom z := by
  rw [Functor.congr_hom (hoHomotopyGroupCommGrp_comp_forget.{u} n).symm φ]
  rfl

/-- An isomorphism in the homotopy category of spectra induces an isomorphism of homotopy
groups. -/
noncomputable def homotopyGroupMulEquivOfIso
    (e : toHomotopyCategory.obj X ≅ toHomotopyCategory.obj Y) (n : ℤ) :
    X.homotopyGroup n ≃* Y.homotopyGroup n :=
  ((hoHomotopyGroupCommGrp n).mapIso e).commGroupIsoToMulEquiv

/-- The isomorphism of homotopy groups induced by an isomorphism of `ho S` is the value of the
functor `π_n` on it. -/
theorem homotopyGroupMulEquivOfIso_apply
    (e : toHomotopyCategory.obj X ≅ toHomotopyCategory.obj Y) (n : ℤ) (z : X.homotopyGroup n) :
    homotopyGroupMulEquivOfIso e n z = ((hoHomotopyGroupCommGrp n).map e.hom).hom z :=
  rfl

/-- The inverse of the isomorphism of homotopy groups induced by an isomorphism of `ho S` is the
value of the functor `π_n` on the inverse. -/
theorem homotopyGroupMulEquivOfIso_symm_apply
    (e : toHomotopyCategory.obj X ≅ toHomotopyCategory.obj Y) (n : ℤ) (z : Y.homotopyGroup n) :
    (homotopyGroupMulEquivOfIso e n).symm z = ((hoHomotopyGroupCommGrp n).map e.inv).hom z :=
  rfl

end SequentialSpectrum
