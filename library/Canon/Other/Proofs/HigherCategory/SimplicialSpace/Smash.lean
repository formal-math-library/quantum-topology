import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The smash product of finite pointed sets
-/

open CategoryTheory

namespace Canon

namespace SegalGamma

/-- Maps of pairs of finite pointed sets compose as the maps of the smash products. -/
theorem smashMap_comp {p q r : SegalGamma × SegalGamma} (f : p ⟶ q) (g : q ⟶ r)
    (i : Fin (p.1.card * p.2.card)) :
    ((f ≫ g).1.toFun (finProdFinEquiv.symm i).1).bind
        (fun a ↦ ((f ≫ g).2.toFun (finProdFinEquiv.symm i).2).map fun b ↦ finProdFinEquiv (a, b)) =
      ((f.1.toFun (finProdFinEquiv.symm i).1).bind fun a ↦
          (f.2.toFun (finProdFinEquiv.symm i).2).map fun b ↦ finProdFinEquiv (a, b)).bind fun c ↦
        (g.1.toFun (finProdFinEquiv.symm c).1).bind fun a ↦
          (g.2.toFun (finProdFinEquiv.symm c).2).map fun b ↦ finProdFinEquiv (a, b) := by
  change ((f.1.toFun _).bind g.1.toFun).bind
      (fun a ↦ ((f.2.toFun _).bind g.2.toFun).map fun b ↦ finProdFinEquiv (a, b)) =
    ((f.1.toFun _).bind fun a ↦ (f.2.toFun _).map fun b ↦ finProdFinEquiv (a, b)).bind _
  cases f.1.toFun (finProdFinEquiv.symm i).1 with
  | none => rfl
  | some a =>
    cases f.2.toFun (finProdFinEquiv.symm i).2 with
    | none =>
      simp only [Option.bind_some, Option.map_none, Option.bind_none]
      cases g.1.toFun a <;> rfl
    | some b => simp only [Option.bind_some, Option.map_some, Equiv.symm_apply_apply]

/-- The smash product of finite pointed sets: `⟨m⟩ ∧ ⟨j⟩ = ⟨m * j⟩`, pairs being numbered by
`finProdFinEquiv`; a pair goes to the base point as soon as one of its entries does. -/
def smash : SegalGamma × SegalGamma ⥤ SegalGamma where
  obj p := SegalGamma.mk (p.1.card * p.2.card)
  map {p q} f :=
    { toFun := fun i ↦ (f.1.toFun (finProdFinEquiv.symm i).1).bind fun a ↦
        (f.2.toFun (finProdFinEquiv.symm i).2).map fun b ↦ finProdFinEquiv (a, b) }
  map_id p := by
    refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
    exact congrArg some (finProdFinEquiv.apply_symm_apply i)
  map_comp f g := SegalGamma.Hom.ext (funext fun i ↦ by exact smashMap_comp f g i)

end SegalGamma

end Canon
