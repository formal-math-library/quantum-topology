import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedClasses

/-!
# Extension by zero on a scheme

The exact functor of extension by zero from a locally closed subset of a scheme, on the sheaves of
modules over a sheaf of rings of the scheme.

## Main definitions

* `SatakeTheory.zeroExtension`
-/

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

noncomputable section

namespace SatakePackage.SatakeTheory

variable {X : Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Z : Set X}
  (hZ : IsLocallyClosed Z)

/-- Extension by zero of the sheaves of modules on a scheme. -/
def zeroExtension : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R :=
  extendByZero hZ

instance additive_zeroExtension : (zeroExtension (R := R) hZ).Additive :=
  inferInstanceAs (extendByZero (R := R) hZ).Additive

instance preservesFiniteLimits_zeroExtension : PreservesFiniteLimits (zeroExtension (R := R) hZ) :=
  (preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ).1

instance preservesFiniteColimits_zeroExtension :
    PreservesFiniteColimits (zeroExtension (R := R) hZ) :=
  (preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ).2

end SatakePackage.SatakeTheory

end
