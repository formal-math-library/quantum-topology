/-
The canonical functors to the centre of the bimodule endofunctor category are linear in each
variable.
-/
import Canon.TensorCat.BimoduleEndCentre
import Canon.TensorCat.DrinfeldCenterCat

/-!
# Linearity of the canonical functors

`TensorCat.FinBimodCat.oppositeEndCentreFunctor` and `TensorCat.FinBimodCat.endCentreFunctor`
are additive and linear on morphisms in each of the two variables.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- The functor from the centre of the left category is additive. -/
instance additive_leftCentreFunctor : M.leftCentreFunctor.Additive where
  map_add {_ _ f g} := DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    exact @Functor.map_add _ _ _ _ _ _ _ (M.leftAction_bilinear.2 m).1 _ _ f.f g.f))

/-- The functor from the centre of the left category is linear. -/
instance linear_leftCentreFunctor : M.leftCentreFunctor.Linear k where
  map_smul f r := DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    have := (M.leftAction_bilinear.2 m).2.1
    exact ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_smul r f.f))

/-- The functor from the centre of the right category is additive. -/
instance additive_rightCentreFunctor : M.rightCentreFunctor.Additive where
  map_add {_ _ f g} := DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    exact @Functor.map_add _ _ _ _ _ _ _ (M.rightAction_bilinear.2 m).1 _ _ f.f g.f))

/-- The functor from the centre of the right category is linear. -/
instance linear_rightCentreFunctor : M.rightCentreFunctor.Linear k where
  map_smul f r := DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    have := (M.rightAction_bilinear.2 m).2.1
    exact ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_smul r f.f))

/-- The functor on pairs, into the opposite endofunctors, is additive in the left variable. -/
theorem additive_sectL_oppositeEndCentreFunctor (w : DrinfeldCenter D.carrier) :
    (Prod.sectL (DrinfeldCenter C.carrier) w ⋙ M.oppositeEndCentreFunctor).Additive where
  map_add {_ _ f g} := by
    change M.leftCentreFunctor.map (f + g) ⊗ₘ M.rightCentreFunctor.map (𝟙 w) =
      M.leftCentreFunctor.map f ⊗ₘ M.rightCentreFunctor.map (𝟙 w) +
        M.leftCentreFunctor.map g ⊗ₘ M.rightCentreFunctor.map (𝟙 w)
    rw [Functor.map_add, MonoidalPreadditive.add_tensor]

/-- The functor on pairs, into the opposite endofunctors, is linear in the left variable. -/
theorem linear_sectL_oppositeEndCentreFunctor (w : DrinfeldCenter D.carrier) :
    (Prod.sectL (DrinfeldCenter C.carrier) w ⋙ M.oppositeEndCentreFunctor).Linear k where
  map_smul f r := by
    change M.leftCentreFunctor.map (r • f) ⊗ₘ M.rightCentreFunctor.map (𝟙 w) =
      r • (M.leftCentreFunctor.map f ⊗ₘ M.rightCentreFunctor.map (𝟙 w))
    rw [Functor.map_smul, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- The functor on pairs, into the opposite endofunctors, is additive in the right variable. -/
theorem additive_sectR_oppositeEndCentreFunctor (z : DrinfeldCenter C.carrier) :
    (Prod.sectR z (DrinfeldCenter D.carrier) ⋙ M.oppositeEndCentreFunctor).Additive where
  map_add {_ _ f g} := by
    change M.leftCentreFunctor.map (𝟙 z) ⊗ₘ M.rightCentreFunctor.map (f + g) =
      M.leftCentreFunctor.map (𝟙 z) ⊗ₘ M.rightCentreFunctor.map f +
        M.leftCentreFunctor.map (𝟙 z) ⊗ₘ M.rightCentreFunctor.map g
    rw [Functor.map_add, MonoidalPreadditive.tensor_add]

/-- The functor on pairs, into the opposite endofunctors, is linear in the right variable. -/
theorem linear_sectR_oppositeEndCentreFunctor (z : DrinfeldCenter C.carrier) :
    (Prod.sectR z (DrinfeldCenter D.carrier) ⋙ M.oppositeEndCentreFunctor).Linear k where
  map_smul f r := by
    change M.leftCentreFunctor.map (𝟙 z) ⊗ₘ M.rightCentreFunctor.map (r • f) =
      r • (M.leftCentreFunctor.map (𝟙 z) ⊗ₘ M.rightCentreFunctor.map f)
    rw [Functor.map_smul, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- `toMonoidalOpposite`, typed as a functor to the centre of `endCat M`. -/
def toEndCentre : DrinfeldCenter M.oppositeEndCat ⥤ DrinfeldCenter M.endCat :=
  DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat

/-- The passage to the centre of the endofunctors is additive. -/
instance additive_toEndCentre : M.toEndCentre.Additive where
  map_add {_ _ _ _} := DrinfeldCenter.hom_ext rfl

/-- The passage to the centre of the endofunctors is linear. -/
instance linear_toEndCentre : M.toEndCentre.Linear k where
  map_smul _ _ := DrinfeldCenter.hom_ext rfl

/-- The functor on pairs of central objects is additive in the left variable. -/
theorem additive_sectL_endCentreFunctor (w : DrinfeldCenter D.carrier) :
    (Prod.sectL (DrinfeldCenter C.carrier) w ⋙ M.endCentreFunctor).Additive :=
  haveI := M.additive_sectL_oppositeEndCentreFunctor w
  inferInstanceAs ((Prod.sectL (DrinfeldCenter C.carrier) w ⋙ M.oppositeEndCentreFunctor) ⋙
    M.toEndCentre).Additive

/-- The functor on pairs of central objects is linear in the left variable. -/
theorem linear_sectL_endCentreFunctor (w : DrinfeldCenter D.carrier) :
    (Prod.sectL (DrinfeldCenter C.carrier) w ⋙ M.endCentreFunctor).Linear k :=
  haveI := M.linear_sectL_oppositeEndCentreFunctor w
  inferInstanceAs (Functor.Linear k ((Prod.sectL (DrinfeldCenter C.carrier) w ⋙
    M.oppositeEndCentreFunctor) ⋙
      M.toEndCentre))

/-- The functor on pairs of central objects is additive in the right variable. -/
theorem additive_sectR_endCentreFunctor (z : DrinfeldCenter C.carrier) :
    (Prod.sectR z (DrinfeldCenter D.carrier) ⋙ M.endCentreFunctor).Additive :=
  haveI := M.additive_sectR_oppositeEndCentreFunctor z
  inferInstanceAs ((Prod.sectR z (DrinfeldCenter D.carrier) ⋙ M.oppositeEndCentreFunctor) ⋙
    M.toEndCentre).Additive

/-- The functor on pairs of central objects is linear in the right variable. -/
theorem linear_sectR_endCentreFunctor (z : DrinfeldCenter C.carrier) :
    (Prod.sectR z (DrinfeldCenter D.carrier) ⋙ M.endCentreFunctor).Linear k :=
  haveI := M.linear_sectR_oppositeEndCentreFunctor z
  inferInstanceAs (Functor.Linear k ((Prod.sectR z (DrinfeldCenter D.carrier) ⋙
    M.oppositeEndCentreFunctor) ⋙
      M.toEndCentre))

end TensorCat.FinBimodCat
