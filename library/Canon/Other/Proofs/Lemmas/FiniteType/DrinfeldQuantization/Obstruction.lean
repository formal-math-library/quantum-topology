import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Braided
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Linearisation

/-!
# The obstruction in the first degree in which two associators differ

An associator of `(g, t)` has counit one in every leg and satisfies the pentagon and the hexagon
relation. The difference of two of them in the first differing degree satisfies the linearised
relations.

## Main results

* `Canon.FiniteType.AssociatorRelations.linearRelations_sub`: the linearised relations.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

/-- An element in three legs that every counit kills and that satisfies the linearised pentagon
and hexagon relations and is invariant. -/
structure LinearRelations {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
    (φ : EnvelopingPower k g 3) : Prop where
  invariant : IsInvariant φ
  counit (i : Fin 3) : legMap (fun j : Fin 2 ↦ some (i.succAbove j)) φ = 0
  pentagon : legMap ![none, some 0, some 1, some 2] φ +
      legMap ![some 0, some 1, some 1, some 2] φ + legMap ![some 0, some 1, some 2, none] φ =
    legMap ![some 0, some 1, some 2, some 2] φ + legMap ![some 0, some 0, some 1, some 2] φ
  hexagon : legMap ![some 2, some 0, some 1] φ + φ = legMap ![some 1, some 0, some 2] φ

/-- The equations of an associator with the braiding given by `R`. -/
structure AssociatorRelations {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
    (R : PowerSeries (EnvelopingPower k g 2)) (Φ : PowerSeries (EnvelopingPower k g 3)) :
    Prop where
  invariant : IsInvariantSeries Φ
  coeff_zero : PowerSeries.coeff 0 Φ = 1
  counit (i : Fin 3) : legMapSeries (fun j : Fin 2 ↦ some (i.succAbove j)) Φ = 1
  pentagon : legMapSeries ![none, some 0, some 1, some 2] Φ *
      legMapSeries ![some 0, some 1, some 1, some 2] Φ *
      legMapSeries ![some 0, some 1, some 2, none] Φ =
    legMapSeries ![some 0, some 1, some 2, some 2] Φ *
      legMapSeries ![some 0, some 0, some 1, some 2] Φ
  hexagon : legMapSeries ![some 2, some 0, some 1] Φ *
      legMapSeries ![some 0, some 1, some 1] R * Φ =
    legMapSeries ![some 0, none, some 1] R * legMapSeries ![some 1, some 0, some 2] Φ *
      legMapSeries ![some 0, some 1, none] R

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {R : PowerSeries (EnvelopingPower k g 2)} {Φ Φ' : PowerSeries (EnvelopingPower k g 3)}

/-- The difference in the first differing degree satisfies the linearised relations. -/
theorem AssociatorRelations.linearRelations_sub (hR : PowerSeries.coeff 0 R = 1)
    (hΦ : AssociatorRelations R Φ) (hΦ' : AssociatorRelations R Φ') {n : ℕ} (hn : n ≠ 0)
    (h : AgreeBelow n Φ' Φ) :
    LinearRelations (PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ) where
  invariant x := (hΦ'.invariant n x).sub_right (hΦ.invariant n x)
  counit i := by
    rw [map_sub, ← coeff_legMapSeries, ← coeff_legMapSeries, hΦ.counit, hΦ'.counit, sub_self]
  pentagon := coeff_pentagon_sub hn h hΦ.coeff_zero hΦ.pentagon hΦ'.pentagon
  hexagon := coeff_hexagon_sub hn hR h hΦ.coeff_zero hΦ.hexagon hΦ'.hexagon

end Canon.FiniteType
