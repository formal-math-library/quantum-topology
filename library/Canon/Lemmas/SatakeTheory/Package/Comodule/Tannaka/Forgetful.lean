import Canon.Comodule.Forgetful

/-!
# The forgetful functor of finite-dimensional comodules is faithful

* `FDComod.faithful_forgetModule`: the instance.
-/

open CategoryTheory

universe u v

namespace SatakePackage.FDComod

open _root_.FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

instance faithful_forgetModule : (forgetModule (k := k) (A := A)).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

end SatakePackage.FDComod
