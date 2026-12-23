/-
The looping of a functor out of Segal's category is the looping of its values.
-/
import Canon.HigherCat.KFoldLooping
import Canon.HigherCat.LoopGamma

/-!
# Loopings of a functor out of `Γ` and of its values

`HigherCat.loopGamma` loops a functor `A` out of Segal's category `Γ`, and
`HigherCat.NUpleSimplicialSpace.kFoldLooping` loops an n-uple simplicial space. The values of the
first are the second ones of the values of `A`, at the images of the base object.

## Main results

* `SharedLemmasB.loopGamma_obj`
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace SharedLemmasB

/-- The two recursions for iterated loopings agree. -/
theorem iteratedLooping_eq_kFoldLooping :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj),
      iteratedLooping k X x = kFoldLooping k X x
  | 0, _, _, _ => rfl
  | k + 1, _, X, x => iteratedLooping_eq_kFoldLooping k (X.looping x) (X.idHom x)

/-- **The values of the looping of a functor out of `Γ`** are the loopings of its values at the
images of the base object. -/
theorem loopGamma_obj {n : ℕ} (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    (loopGamma k A e).obj m = kFoldLooping k (A.obj m) (gammaBase A e m) :=
  iteratedLooping_eq_kFoldLooping k (A.obj m) (gammaBase A e m)

end SharedLemmasB
