import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Operators
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Modules on the product with a line over the operators of the base

A module over the operators of the product of a base with a line is a module over the operators of
the base, with the coordinate of the line and its derivation as endomorphisms.

## Main definitions

* `DerivedGeometry.CoordinateSystem.baseModule`: the restriction.
* `DerivedGeometry.CoordinateSystem.lineDerivation`,
  `DerivedGeometry.CoordinateSystem.lineCoordinate`: the endomorphisms.
* `DerivedGeometry.CoordinateSystem.IsLocalized`: the chart at infinity.
-/

noncomputable section

universe u

open CategoryTheory Polynomial

namespace DerivedGeometry.CoordinateSystem

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n))

/-- A module on the product with a line as a module over the operators of the base. -/
abbrev baseModule : ModuleCat.{u} (differentialOperators k R[X]) ⥤
    ModuleCat.{u} (differentialOperators k R) :=
  ModuleCat.restrictScalars c.constantOperators

/-- The derivation along the line. -/
def lineDerivation : c.baseModule ⟶ c.baseModule where
  app M := ModuleCat.ofHom (X := c.baseModule.obj M) (Y := c.baseModule.obj M)
    { toFun := fun x => c.line.derivOperator (Fin.last n) • (show M from x)
      map_add' := fun x y => smul_add (c.line.derivOperator (Fin.last n)) (show M from x) y
      map_smul' := fun P x => by
        change c.line.derivOperator (Fin.last n) • c.constantOperators P • (show M from x) =
          c.constantOperators P • c.line.derivOperator (Fin.last n) • (show M from x)
        rw [smul_smul, smul_smul, (c.commute_derivOperator_last P).eq] }
  naturality M M' f := by
    ext x
    exact (f.hom.map_smul (c.line.derivOperator (Fin.last n)) (show M from x)).symm

/-- The coordinate of the line. -/
def lineCoordinate : c.baseModule ⟶ c.baseModule where
  app M := ModuleCat.ofHom (X := c.baseModule.obj M) (Y := c.baseModule.obj M)
    { toFun := fun x => (mulOperator X : differentialOperators k R[X]) • (show M from x)
      map_add' := fun x y =>
        smul_add (mulOperator X : differentialOperators k R[X]) (show M from x) y
      map_smul' := fun P x => by
        change (mulOperator X : differentialOperators k R[X]) • c.constantOperators P •
            (show M from x) = c.constantOperators P •
              (mulOperator X : differentialOperators k R[X]) • (show M from x)
        rw [smul_smul, smul_smul, (c.commute_mulOperator_X P).eq] }
  naturality M M' f := by
    ext x
    exact (f.hom.map_smul (mulOperator X : differentialOperators k R[X]) (show M from x)).symm

/-- The restriction of a module on the chart with coordinate `t` of the projective line to the chart
with coordinate `1 / t`, for a module without sections supported at infinity. -/
structure IsLocalized {M M' : ModuleCat.{u} (differentialOperators k R[X])}
    (ρ : c.baseModule.obj M ⟶ c.baseModule.obj M') : Prop where
  bijective : Function.Bijective (c.lineCoordinate.app M')
  coordinate : c.lineCoordinate.app M ≫ ρ ≫ c.lineCoordinate.app M' = ρ
  derivation : c.lineDerivation.app M ≫ ρ =
    -ρ ≫ c.lineDerivation.app M' ≫ c.lineCoordinate.app M' ≫ c.lineCoordinate.app M'
  exists_eq_zero : ∀ x, ρ x = 0 → ∃ i : ℕ, (mulOperator (X ^ i) : differentialOperators k R[X]) •
    (show M from x) = 0
  exists_eq : ∀ y, ∃ (i : ℕ) (x : c.baseModule.obj M),
    (mulOperator (X ^ i) : differentialOperators k R[X]) • (show M' from ρ x) = y

end DerivedGeometry.CoordinateSystem

end
