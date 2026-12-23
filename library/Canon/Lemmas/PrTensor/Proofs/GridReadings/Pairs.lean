/-
Grids in a product of two simplices as pairs of chains.
-/
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Codes

/-!
# Grids in a product of two simplices

A grid in the product of two ordinals is a pair of chains, and a morphism of grids restricts both of
them along monotone maps.

## Main definitions

* `PrTensor.pairGrid`: the grid that a pair of chains is.
* `PrTensor.pairMap`: the morphism that a pair of restrictions is.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite

namespace PrTensor

/-- The shape of the grid that a pair of chains is. -/
def pairShape (m n : ℕ) : Fin 2 → SimplexCategory := fun i => match i with
  | 0 => ⦋m⦌
  | 1 => ⦋n⦌

/-- A morphism of `Δ²` is a pair of monotone maps. -/
def deltaPair {a b : Fin 2 → SimplexCategory} (f : Fin ((a 0).len + 1) →o Fin ((b 0).len + 1))
    (e : Fin ((a 1).len + 1) →o Fin ((b 1).len + 1)) : DeltaN.of.{u} a ⟶ DeltaN.of b :=
  fun i => match i with
  | 0 => SimplexCategory.Hom.mk f
  | 1 => SimplexCategory.Hom.mk e

/-- Morphisms of `Δ²` with the same components are equal. -/
theorem deltaHom_ext {a b : DeltaN.{u} 2} {f g : a ⟶ b} (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) : f = g :=
  funext fun i => match i with
    | 0 => h₀
    | 1 => h₁

variable {I : Fin 2 → SimplexCategory} {m n m' n' m'' n'' : ℕ}

/-- The grid that a pair of chains is. -/
def pairGrid (x : Fin (m + 1) →o Fin ((I 0).len + 1)) (y : Fin (n + 1) →o Fin ((I 1).len + 1)) :
    Grid.{u} I :=
  op (Over.mk (Y := DeltaN.of (pairShape m n)) (deltaPair x y))

variable {x : Fin (m + 1) →o Fin ((I 0).len + 1)} {y : Fin (n + 1) →o Fin ((I 1).len + 1)}
  {x' : Fin (m' + 1) →o Fin ((I 0).len + 1)} {y' : Fin (n' + 1) →o Fin ((I 1).len + 1)}
  {x'' : Fin (m'' + 1) →o Fin ((I 0).len + 1)} {y'' : Fin (n'' + 1) →o Fin ((I 1).len + 1)}

/-- The restriction of a pair of chains along two monotone maps. -/
def pairMap (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1)) (h : x.comp f = x')
    (g : y.comp e = y') : pairGrid.{u} x y ⟶ pairGrid x' y' :=
  Quiver.Hom.op (Over.homMk (deltaPair f e) (deltaHom_ext (SimplexCategory.Hom.ext _ _ h)
    (SimplexCategory.Hom.ext _ _ g)))

/-- Restrictions of pairs of chains are composed. -/
theorem pairMap_comp {f : Fin (m' + 1) →o Fin (m + 1)} {e : Fin (n' + 1) →o Fin (n + 1)}
    (h : x.comp f = x') (g : y.comp e = y') {f' : Fin (m'' + 1) →o Fin (m' + 1)}
    {e' : Fin (n'' + 1) →o Fin (n' + 1)} (h' : x'.comp f' = x'') (g' : y'.comp e' = y'')
    {f'' : Fin (m'' + 1) →o Fin (m + 1)} {e'' : Fin (n'' + 1) →o Fin (n + 1)}
    (hf : f.comp f' = f'') (he : e.comp e' = e'') (h'' : x.comp f'' = x'')
    (g'' : y.comp e'' = y'') :
    pairMap.{u} f e h g ≫ pairMap f' e' h' g' = pairMap f'' e'' h'' g'' := by
  subst hf he
  exact congrArg Quiver.Hom.op (Over.OverMorphism.ext (deltaHom_ext rfl rfl))

/-- Restrictions of pairs of chains are composed with identifications. -/
theorem pairMap_id_comp {x₀ : Fin (m + 1) →o Fin ((I 0).len + 1)}
    {y₀ : Fin (n + 1) →o Fin ((I 1).len + 1)} (h : x = x₀) (g : y = y₀)
    {f f' : Fin (m' + 1) →o Fin (m + 1)} {e e' : Fin (n' + 1) →o Fin (n + 1)} (hf : f = f')
    (he : e = e') (h₀ : x₀.comp f = x') (g₀ : y₀.comp e = y') (h' : x.comp f' = x')
    (g' : y.comp e' = y') :
    pairMap.{u} OrderHom.id OrderHom.id h g ≫ pairMap f e h₀ g₀ = pairMap f' e' h' g' := by
  subst hf he
  exact congrArg Quiver.Hom.op (Over.OverMorphism.ext (deltaHom_ext rfl rfl))

end PrTensor
