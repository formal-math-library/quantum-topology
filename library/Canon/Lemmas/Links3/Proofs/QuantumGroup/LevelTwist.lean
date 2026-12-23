import Canon.ColoredJones.RossoJones
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Twist
import Canon.QuantumGroup.LevelParameter

/-!
# The twists of quantum `sl₂` at a level

`Canon.Sl2Level.twistValue k a` is the number `exp (π i a (a + 2) / (2 (k + 2)))`, by which the
twist acts on the simple object of weight `a` at the level `k`. It is the official twist scalar of
the weight `a` for the Cartan datum `A₁`, at the official parameter of the R-matrix of the level.

## Main result

* `Published3.Links.LevelTwist.twistValue_eq`
-/

open QuantumGroup CartanDatum

namespace Published3.Links.LevelTwist

/-- **The twist of the weight `a` at the level `k`** is the official twist scalar of `A₁` at the
parameter of the R-matrix of this level. -/
theorem twistValue_eq (k a : ℕ) : Canon.Sl2Level.twistValue k a =
    ((typeA 1).twistScalar ((typeA 1).levelRMatrixRoot k) fun _ => (a : ℤ) : ℂˣ) := by
  have h : (typeA 1).scaledWeightForm (fun _ => (a : ℤ)) ((fun _ => (a : ℤ)) + 2 • (typeA 1).rho) =
      ((a * (a + 2) : ℕ) : ℤ) := by
    rw [Verlinde.TypeA1.scaledWeightForm_eq]
    simp [rho]
  rw [twistScalar, h, zpow_natCast, Units.val_pow_eq_pow_val, levelRMatrixRoot, Units.val_mk0,
    ← Complex.exp_nat_mul, Canon.Sl2Level.twistValue, typeA1_lacingNumber, typeA1_dualCoxeterNumber,
    Verlinde.TypeA1.index_eq]
  congr 1
  push_cast
  field_simp

end Published3.Links.LevelTwist
