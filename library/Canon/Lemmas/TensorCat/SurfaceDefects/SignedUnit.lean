/-
Monoidal functors constant at the unit of a centre, twisted by signs.
-/
import Canon.TensorCat.DrinfeldCenter
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# The signed constant functor to the centre of abelian groups

* `TensorCat.SurfaceDefectModels.signedUnit c`: for a normalised sign cocycle `c` on the group
  with two elements, the functor constant at the unit of the centre of `ℤ`-modules whose
  tensorator is `c`.
* `TensorCat.SurfaceDefectModels.carry`: the carry cocycle, `-1` at the pair of generators.
-/

noncomputable section

namespace TensorCat.SurfaceDefectModels

open CategoryTheory MonoidalCategory

/-- The group with two elements. -/
abbrev Two := Multiplicative (ZMod 2)

/-- A normalised two-cocycle of signs. -/
structure SignCocycle where
  /-- The sign of a pair. -/
  sign : Two → Two → ℤˣ
  one_left : ∀ y, sign 1 y = 1
  one_right : ∀ x, sign x 1 = 1
  assoc : ∀ x y z, sign x y * sign (x * y) z = sign y z * sign x (y * z)

/-- The cocycle of the carry: `-1` exactly at the pair of generators. -/
def carry : SignCocycle where
  sign x y := if x ≠ 1 ∧ y ≠ 1 then -1 else 1
  one_left := by decide
  one_right := by decide
  assoc := by decide

/-- The trivial cocycle. -/
def one : SignCocycle where
  sign _ _ := 1
  one_left _ := rfl
  one_right _ := rfl
  assoc _ _ _ := rfl

/-- The left unitor of the unit of the centre times a sign. -/
def signIso (u : ℤˣ) :
    𝟙_ (DrinfeldCenter (ModuleCat.{0} ℤ)) ⊗ 𝟙_ (DrinfeldCenter (ModuleCat.{0} ℤ)) ≅
      𝟙_ (DrinfeldCenter (ModuleCat.{0} ℤ)) where
  hom := (u : ℤ) • (λ_ _).hom
  inv := (u : ℤ) • (λ_ _).inv
  hom_inv_id := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  inv_hom_id := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The functor constant at the unit of the centre. -/
@[nolint unusedArguments]
def signedUnit (_c : SignCocycle) : Discrete Two ⥤ DrinfeldCenter (ModuleCat.{0} ℤ) :=
  (Functor.const _).obj (𝟙_ _)

/-- Its monoidal structure, with the cocycle as tensorator. -/
instance signedUnitMonoidal (c : SignCocycle) : (signedUnit c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun x y => signIso (c.sign x.as y.as)
      μIso_hom_natural_left := fun {x y} f z => by
        obtain rfl : x = y := Discrete.ext (Discrete.eq_of_hom f)
        simp [signedUnit, signIso, Discrete.functor_map_id]
      μIso_hom_natural_right := fun {x y} z f => by
        obtain rfl : x = y := Discrete.ext (Discrete.eq_of_hom f)
        simp [signedUnit]
      associativity := fun x y z => by
        have h : (c.sign (x.as * y.as) z.as : ℤ) * c.sign x.as y.as =
            (c.sign x.as (y.as * z.as) : ℤ) * c.sign y.as z.as := by
          rw [← Units.val_mul, ← Units.val_mul, mul_comm, c.assoc, mul_comm]
        simp [signedUnit, signIso, smul_smul, h, unitors_equal, unitors_inv_equal]
        congr 1
        monoidal_coherence
      left_unitality := fun x => by simp [signedUnit, signIso, c.one_left]
      right_unitality := fun x => by simp [signedUnit, signIso, c.one_right, unitors_equal] }

end TensorCat.SurfaceDefectModels

end
