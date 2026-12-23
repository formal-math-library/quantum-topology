/-
Restriction of a linear structure along an endomorphism of the ground ring.
-/
import Canon.CategoryTheory.Linear.LocallyPresentable
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Basic

/-!
# Twisted linear structures

For an endomorphism `σ` of a commutative ring `k`, a presentable `k`-linear category becomes
another one, on the same underlying category, when a scalar `r` acts as `σ r` did.  For
`k = ℂ` and complex conjugation this is the conjugate of a category.

* `PrTensor.twistLinear`: the category with the twisted action.
* `PrTensor.twistLinear_ne`, `PrTensor.not_linear_id_twistLinear`: if `σ` moves the action of
  some scalar on some morphism, the twisted category is another object and the identity
  functor between the two is not linear.
-/

universe w v u

open CategoryTheory

namespace PrTensor

variable {k : Type w} [CommRing k]

/-- The presentable linear category on the category `C` in which a scalar `r` acts on the
morphisms as `σ r` does in `C`. -/
noncomputable abbrev twistLinear (σ : k →+* k) (C : Pr.{w, v, u} k) : Pr.{w, v, u} k where
  carrier := C.carrier
  linear :=
    { homModule := fun _ _ => Module.compHom _ σ
      smul_comp := fun _ _ _ r f g => Linear.smul_comp _ _ _ (σ r) f g
      comp_smul := fun _ _ _ f r g => Linear.comp_smul _ _ _ f (σ r) g }

/-- If some scalar acts on some morphism otherwise than its image under `σ`, the twisted
category differs from the category itself. -/
theorem twistLinear_ne (σ : k →+* k) (C : Pr.{w, v, u} k) {r : k} {X Y : C.carrier} (f : X ⟶ Y)
    (h : σ r • f ≠ r • f) : twistLinear σ C ≠ C := by
  obtain ⟨carrier⟩ := C
  intro e
  injection e with _ _ _ e
  exact h (congrArg (fun L : Linear k carrier => (L.homModule X Y).smul r f) e)

/-- If some scalar acts on some morphism otherwise than its image under `σ`, the identity
functor to the twisted category is not linear. -/
theorem not_linear_id_twistLinear (σ : k →+* k) (C : Pr.{w, v, u} k) {r : k} {X Y : C.carrier}
    (f : X ⟶ Y) (h : σ r • f ≠ r • f) :
    ¬ @Functor.Linear k _ C.carrier (twistLinear σ C).carrier _ _ _ _ C.linear
        (twistLinear σ C).linear (𝟭 C.carrier) := by
  intro e
  exact h (@Functor.Linear.map_smul k _ C.carrier (twistLinear σ C).carrier _ _ _ _ C.linear
    (twistLinear σ C).linear (𝟭 C.carrier) e X Y f r).symm

end PrTensor
