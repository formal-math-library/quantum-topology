/-
Morphisms and half-braidings of the functor to the centre of the bimodule endofunctors.
-/
import Canon.Lemmas.TensorCat.KongZheng.Identity.Tensorator
import Canon.TensorCat.BimoduleEndBimodule

/-!
# The centre functor of a bimodule category, in components

For a finite bimodule category `M` the functor `endCentreFunctor M` sends `(z, w)` to
`m ↦ (z ⊙ₗ m) ⊙ᵣ w`. Its monoidal structure at an object is computed in
`Canon.Lemmas.TensorCat.KongZheng.Identity.Tensorator`.

* `TensorCat.FinBimodCat.endCentreFunctor_map_app`,
  `TensorCat.FinBimodCat.endCentreFunctor_halfBraiding_app`: morphisms and half-braidings.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- A morphism, in components. -/
theorem endCentreFunctor_map_app {z z' : Center C.carrier} {w w' : Center D.carrier}
    (f : z ⟶ z') (g : w ⟶ w') (m : M.carrier) :
    ((endCat.toHom M).map ((DrinfeldCenter.forget _).map
        (M.endCentreFunctor.map (Prod.mkHom f g)))).1.app m =
      (f.f ⊵ₗ m) ⊵ᵣ w.1 ≫ (z'.1 ⊙ₗ m) ⊴ᵣ g.f :=
  rfl

/-- The half-braiding is given by the lineators. -/
theorem endCentreFunctor_halfBraiding_app (z : Center C.carrier) (w : Center D.carrier)
    (G : M.endCat) (m : M.carrier) :
    ((endCat.toHom M).map
        (DrinfeldCenter.halfBraiding (M.endCentreFunctor.obj (z, w)) G).hom).1.app m =
      μₗ ((endCat.toHom M).obj G).toFunctor z.1 m ⊵ᵣ w.1 ≫
        μᵣ ((endCat.toHom M).obj G).toFunctor (z.1 ⊙ₗ m) w.1 := by
  change (((𝟙 ((z.1 ⊙ₗ ((endCat.toHom M).obj G).toFunctor.obj m) ⊙ᵣ w.1 : M.carrier) ≫
      μₗ ((endCat.toHom M).obj G).toFunctor z.1 m ⊵ᵣ w.1) ≫ 𝟙 _) ≫
      μᵣ ((endCat.toHom M).obj G).toFunctor (z.1 ⊙ₗ m) w.1) ≫ 𝟙 _ = _
  simp

end TensorCat.FinBimodCat
