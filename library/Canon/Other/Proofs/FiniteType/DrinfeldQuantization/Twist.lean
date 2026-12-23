import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.EnvelopingPower
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Twists of series in three legs

An invertible series `F` in `U(g)^{⊗2}[[ℏ]]` twists a series in `U(g)^{⊗3}[[ℏ]]`. The normalised
ones are the twists `Canon.HAdic.IsTwist` of the enveloping algebra with its counit.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The leg notation for series in `U(g)^{⊗m}[[ℏ]]`, a leg map extended `ℏ`-adically: for `Φ` with
three legs, `![none, some 0, some 1, some 2]` gives `Φ₂₃₄` and `![some 0, some 1, some 1, some 2]`
gives `(id ⊗ Δ ⊗ id)Φ`.


-/
def legMapSeries {m n : ℕ} (f : Fin n → Option (Fin m)) :
    PowerSeries (EnvelopingPower k g m) →+* PowerSeries (EnvelopingPower k g n) :=
  PowerSeries.map (legMap f).toRingHom

/-- The invariants `(U(g)^{⊗n})^g[[ℏ]]` of the diagonal adjoint action of `g`: the series each of
whose coefficients is killed by the commutator with `∑ᵢ x⁽ⁱ⁾` for every `x : g`.


-/
def IsInvariantSeries {n : ℕ} (u : PowerSeries (EnvelopingPower k g n)) : Prop :=
  ∀ i, IsInvariant (PowerSeries.coeff i u)

/-- The twist `(1 ⊗ F⁻¹) · (id ⊗ Δ)(F⁻¹) · Φ · (Δ ⊗ id)(F) · (F ⊗ 1)` of `Φ` by `F`.


-/
def twistSeries (F : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (Φ : PowerSeries (EnvelopingPower k g 3)) : PowerSeries (EnvelopingPower k g 3) :=
  legMapSeries ![none, some 0, some 1] F⁻¹.val * legMapSeries ![some 0, some 1, some 1] F⁻¹.val *
    Φ * legMapSeries ![some 0, some 0, some 1] F.val * legMapSeries ![some 0, some 1, none] F.val

end Canon.FiniteType
