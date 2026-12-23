import Canon.StandardForms.AnySize.BordismComparison

/-!
# Functors induced on homotopy categories by maps out of lifted spaces

A map `f` to `Y` from the lift of a small space `X` induces a functor from the homotopy category of
`X` to that of `Y`. It is natural in `X` and in `Y`. So the functors that a map out of a lifted
`Γ`-object induces on the homotopy categories of its values commute with the maps of Segal's
category `Γ`.

## Main results

* `StandardForms.AnySize.map_comp_liftedHoCatMap`: naturality in the small space.
* `StandardForms.AnySize.liftedHoCatMap_comp_map`: naturality in the target.
* `StandardForms.AnySize.map_comp_liftedHoCatMap_app`: naturality over `Γ`.
-/

universe w

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

namespace StandardForms.AnySize

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 1)} {Y Y' : NUpleSimplicialSpace.{w} (n + 1)}

/-- The lifting functor sends the class of an arrow to the class of its lift. -/
theorem liftHoCat_map_homMk {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    (liftHoCat.{w} X).map (hoCat.homMk a) = hoCat.homMk (objMap (liftArrow X x y) (ULift.up a)) :=
  hoCat.lift_map_homMk _ _ _ _ a

/-- Lifting homotopy categories is natural. -/
theorem map_comp_liftHoCat (g : X ⟶ X') :
    hoCat.map g ⋙ liftHoCat.{w} X' =
      liftHoCat X ⋙ hoCat.map (X := liftUple X) (Y := liftUple X') (Functor.whiskerRight g _) := by
  refine hoCat.functor_ext (fun _ => rfl) fun x y a => heq_of_eq ?_
  let F := hoCat.map (X := liftUple.{w} X) (Y := liftUple X') (Functor.whiskerRight g _)
  exact ((congrArg (liftHoCat X').map (hoCat.map_map_homMk g a)).trans
    (liftHoCat_map_homMk _)).trans ((congrArg (fun φ => hoCat.homMk (objMap φ (ULift.up a)))
      (liftArrow_naturality g (x := x) (y := y) rfl rfl)).trans
        ((congrArg F.map (liftHoCat_map_homMk a)).trans (hoCat.map_map_homMk _ _)).symm)

/-- The functor induced by a map out of a lifted space is natural in the small space: it sends the
functor of a small map `g` followed by that of `f` to the functor of the lift of `g` followed by
`f`. -/
theorem map_comp_liftedHoCatMap (g : X ⟶ X') (f : liftUple.{w} X' ⟶ Y) :
    hoCat.map g ⋙ liftedHoCatMap f = liftedHoCatMap (Functor.whiskerRight g _ ≫ f) := by
  rw [liftedHoCatMap, liftedHoCatMap, hoCat.map_comp (X := liftUple X) (Y := liftUple X'),
    ← Functor.assoc, map_comp_liftHoCat, Functor.assoc]

/-- The functor induced by a map out of a lifted space is natural in the target. -/
theorem liftedHoCatMap_comp_map (f : liftUple.{w} X ⟶ Y) (h : Y ⟶ Y') :
    liftedHoCatMap f ⋙ hoCat.map h = liftedHoCatMap (f ≫ h) := by
  rw [liftedHoCatMap, liftedHoCatMap, hoCat.map_comp (X := liftUple X), Functor.assoc]

/-- The functors that a map out of a lifted `Γ`-object induces on the homotopy categories of its
values commute with the maps of `Γ`. -/
theorem map_comp_liftedHoCatMap_app {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (Z : liftGamma.{w} A ⟶ C)
    {k l : SegalGamma} (f : k ⟶ l) :
    hoCat.map (A.map f) ⋙ liftedHoCatMap (Z.app l) =
      liftedHoCatMap (Z.app k) ⋙ hoCat.map (C.map f) :=
  (map_comp_liftedHoCatMap (A.map f) (Z.app l)).trans
    ((congrArg liftedHoCatMap (Z.naturality f)).trans (liftedHoCatMap_comp_map (Z.app k) _).symm)

end StandardForms.AnySize
