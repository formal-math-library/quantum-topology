import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.StandardForms.AnySize.LiftedArrowSpace

/-!
# Functors from a small category as maps out of its lifted nerve

A functor from a small category to a category in any universe gives a map from the lifted nerve of
the first to the nerve of the second. A homomorphism from a small commutative monoid to one in any
universe gives in this way a map of `Γ`-objects. These maps are test objects for constructions on
maps out of lifted spaces.

## Main definitions

* `StandardForms.AnySize.liftedNerveMap F`: the map out of the lifted nerve given by a functor `F`.
* `StandardForms.AnySize.liftedDeloopMap φ`: the map out of the lifted `Γ`-object of a commutative
  monoid, regarded as a category with one object, given by a homomorphism `φ`.
-/

universe v u w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

namespace StandardForms.AnySize

section Nerve

variable {C : Type} [Category.{0} C] {D : Type u} [Category.{v} D]

/-- The map from the lifted nerve of a small category `C` to the nerve of a category `D` given by a
functor `F`: the lift of a string of arrows of `C` goes to its image under `F`. -/
def liftedNerveMap (F : C ⥤ D) :
    liftUple.{max u v} (discreteSpace.obj (nerve C)) ⟶ discreteSpace.obj (nerve D) where
  app _ :=
    { app := fun _ => ↾fun s => (s.down ⋙ F : ComposableArrows D _)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end Nerve

section Monoid

variable {M : Type} [AddCommMonoid M] {N : Type w} [AddCommMonoid N]

/-- A homomorphism `φ` of monoids, applied to every entry of an `m`-tuple, as a functor between
categories with one object. -/
def tupleFunctor (φ : M →+ N) (m : ℕ) :
    SingleObj (Multiplicative (Fin m → M)) ⥤ SingleObj (Multiplicative (Fin m → N)) :=
  SingleObj.mapHom _ _ (AddMonoidHom.toMultiplicative (φ.compLeft (Fin m)))

/-- Applying `φ` to the entries commutes with summing over the fibres of a pointed map. -/
theorem mapHom_gammaPushHom_comp_tupleFunctor (φ : M →+ N) {m k : ℕ}
    (f : Fin (m + 1) → Fin (k + 1)) :
    SingleObj.mapHom _ _ (gammaPushHom (M := M) f) ⋙ tupleFunctor φ k =
      tupleFunctor φ m ⋙ SingleObj.mapHom _ _ (gammaPushHom (M := N) f) := by
  refine congrArg (SingleObj.mapHom (Multiplicative (Fin m → M)) (Multiplicative (Fin k → N)))
    (a₁ := (AddMonoidHom.toMultiplicative (φ.compLeft (Fin k))).comp (gammaPushHom f))
    (a₂ := (gammaPushHom f).comp (AddMonoidHom.toMultiplicative (φ.compLeft (Fin m))))
    (MonoidHom.ext fun a => funext fun j => ?_)
  change φ (gammaPush f _ j) = gammaPush f (φ ∘ _) j
  simp only [gammaPush, Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- A homomorphism `φ` from a small commutative monoid to one in any universe, as a symmetric
monoidal functor between categories with one object. -/
def liftedDeloopMap (φ : M →+ N) :
    liftGamma.{w} (deloopGamma.obj (AddCommMonCat.of M)) ⟶
      deloopGamma.obj (AddCommMonCat.of N) where
  app m := liftedNerveMap (tupleFunctor φ m)
  naturality m m' f := by
    apply NatTrans.ext
    funext K
    apply NatTrans.ext
    funext j
    ext s
    exact congrArg (fun G => (s.down ⋙ G : ComposableArrows _ _))
      (mapHom_gammaPushHom_comp_tupleFunctor φ f.hom.toFun)

end Monoid

end StandardForms.AnySize
