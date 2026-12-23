/-
The unit functors of pairings with their tensorator rescaled by a pairing of degrees.
-/
import Canon.Lemmas.TensorCat.UnitTwistFunctor
import Mathlib.Data.ZMod.Basic

/-!
# Rescaled monoidal structures on the unit functor of a pairing

For a pairing `σ` of `G` with itself, the tensorator of the functor of a pairing `c` multiplied
by `σ(y, y')` on the second degrees is again a monoidal structure, and braided when `σ` is
symmetric.  Such structures give models of monoidal bimodules that differ only in the tensorator.

* `TensorCat.UnitTwist.monoidalTwist`: the rescaled structure.
* `TensorCat.UnitTwist.isProdBraided_monoidalTwist`: it is braided for a symmetric `σ`.
* `TensorCat.UnitTwist.signPairing`: the pairing `(-1) ^ (x y)` of `ℤ/2` with values in `ℤ/7`,
  whose value at `(1, 1)` is no square.
-/

noncomputable section

namespace TensorCat.UnitTwist

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe w

variable {G H R : Type w} [AddCommGroup G] [AddCommGroup H] [CommRing R] (c : Pairing G H R)
  (σ : Pairing G G R)

/-- The tensorator of the functor of a pairing times `σ` of the second degrees. -/
def twistedTensorIso
    (x y : Pointed (Pointed.trivialBichar G R) × Pointed (Pointed.trivialBichar G R)) :
    (functor c).obj x ⊗ (functor c).obj y ≅ (functor c).obj (x ⊗ y) where
  hom := (σ.toFun x.2.deg y.2.deg : R) • (tensorIso c x y).hom
  inv := ((σ.toFun x.2.deg y.2.deg)⁻¹ : Rˣ).val • (tensorIso c x y).inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.inv_mul, one_smul, Iso.inv_hom_id]

/-- The monoidal structure with rescaled tensorator. -/
@[instance_reducible]
def monoidalTwist : (functor c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso c
      μIso := twistedTensorIso c σ
      μIso_hom_natural_left := fun {x y} f z => hom_ext (by
        change (Pointed.scalar f.1 * Pointed.scalar f.2) * ((σ.toFun y.2.deg z.2.deg : R) * 1) =
          (σ.toFun x.2.deg z.2.deg : R) * 1 * (Pointed.scalar f.1 * Pointed.scalar f.2)
        by_cases h : x.2.deg = y.2.deg
        · rw [h]; ring
        · rw [Pointed.scalar_eq_zero f.2 h]; ring)
      μIso_hom_natural_right := fun {x y} z f => hom_ext (by
        change (Pointed.scalar f.1 * Pointed.scalar f.2) * ((σ.toFun z.2.deg y.2.deg : R) * 1) =
          (σ.toFun z.2.deg x.2.deg : R) * 1 * (Pointed.scalar f.1 * Pointed.scalar f.2)
        by_cases h : x.2.deg = y.2.deg
        · rw [h]; ring
        · rw [Pointed.scalar_eq_zero f.2 h]; ring)
      associativity := fun x y z => hom_ext (by
        change (σ.toFun x.2.deg y.2.deg : R) * 1 *
            ((σ.toFun (x.2.deg + y.2.deg) z.2.deg : R) * 1 * (1 * 1)) =
          1 * ((σ.toFun y.2.deg z.2.deg : R) * 1 *
            ((σ.toFun x.2.deg (y.2.deg + z.2.deg) : R) * 1))
        rw [σ.map_add_left, σ.map_add_right, Units.val_mul, Units.val_mul]
        ring)
      left_unitality := fun x => hom_ext (by
        change (1 : R) = 1 * ((σ.toFun 0 x.2.deg : R) * 1 * (1 * 1))
        rw [σ.zero_left, Units.val_one]
        ring)
      right_unitality := fun x => hom_ext (by
        change (1 : R) = 1 * ((σ.toFun x.2.deg 0 : R) * 1 * (1 * 1))
        rw [σ.zero_right, Units.val_one]
        ring) }

/-- For a symmetric `σ` the rescaled functor is still braided. -/
theorem isProdBraided_monoidalTwist (hσ : ∀ x y, σ.toFun x y = σ.toFun y x) :
    @IsProdBraided (Pointed (Pointed.trivialBichar G R)) _ _ (reverseBraiding _)
      (Pointed (Pointed.trivialBichar G R)) _ _ _
      (DrinfeldCenter (Pointed (Pointed.trivialBichar H R))) _ _ _ (functor c)
      (monoidalTwist c σ) :=
  fun X X' Y Y' => hom_ext (by
    change (σ.toFun Y.deg Y'.deg : R) * 1 * ((((1 : Rˣ)⁻¹ : Rˣ) : R) * ((1 : Rˣ) : R)) =
      (c.toFun Y.deg 0 : R) * ((σ.toFun Y'.deg Y.deg : R) * 1)
    simp [c.zero_right, hσ Y'.deg Y.deg])

/-- The pairing `(-1) ^ (x y)` of `ℤ/2` with values in `ℤ/7`. -/
def signPairing : Pairing (ZMod 2) (ZMod 2) (ZMod 7) where
  toFun x y := if x = 1 ∧ y = 1 then -1 else 1
  map_add_left := by decide
  map_add_right := by decide

/-- The sign pairing is symmetric. -/
theorem signPairing_symm : ∀ x y, signPairing.toFun x y = signPairing.toFun y x := by decide

/-- The value of the sign pairing at `(1, 1)` is no square. -/
theorem signPairing_nonsquare : ∀ t : ZMod 7, t * t ≠ (signPairing.toFun 1 1 : ZMod 7) := by
  decide

end TensorCat.UnitTwist
