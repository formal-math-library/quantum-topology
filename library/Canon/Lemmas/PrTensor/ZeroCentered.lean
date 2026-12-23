/-
The zero centered bimodule category between two central algebras.
-/
import Canon.Lemmas.PrTensor.ZeroCells
import Canon.PrTensor.Centered

/-!
# The zero centered bimodule category

Between any two central algebras there is a centered bimodule category: the zero bimodule
category, the modules over the zero ring with the trivial actions, with identities as
centered structure.

* `PrTensor.CenteredBimod.zero C D`: the zero centered bimodule category.
* `PrTensor.CenteredBimod.isZero_zero`: each of its objects is a zero object.
* `PrTensor.CenteredBimod.nonempty_hom₂ f g`: between any two centered bimodule functors
  there is a 2-morphism, the zero transformation.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The zero centered bimodule category between two central algebras `C` and `D`: the zero
bimodule category, on which every object acts as the identity functor, with identities as
centered structure. -/
noncomputable def CenteredBimod.zero (C D : CentralAlg A B) : CenteredBimod C D where
  toBimodCatB := BimodCatB.zero C.toTensCat D.toTensCat
  centering _ m := Iso.refl m
  centering_naturality _ _ := (subsingleton_hom_moduleCat_punit _ _).elim _ _
  centering_left _ _ _ := (subsingleton_hom_moduleCat_punit _ _).elim _ _
  centering_right _ _ _ := (subsingleton_hom_moduleCat_punit _ _).elim _ _
  centering_tensor _ _ _ := (subsingleton_hom_moduleCat_punit _ _).elim _ _

/-- Every object of the zero centered bimodule category is a zero object. -/
theorem CenteredBimod.isZero_zero (C D : CentralAlg A B)
    (z : (CenteredBimod.zero C D).carrier) :
    IsZero z :=
  isZero_moduleCat_punit z

/-- Between any two centered bimodule functors there is a bimodule transformation: the zero
transformation. -/
theorem CenteredBimod.nonempty_hom₂ {C D : CentralAlg A B} {M N : CenteredBimod C D}
    (f g : M ⟶ N) : Nonempty (f ⟶ g) :=
  BimodCatB.nonempty_hom₂ f.toHom g.toHom

end PrTensor
