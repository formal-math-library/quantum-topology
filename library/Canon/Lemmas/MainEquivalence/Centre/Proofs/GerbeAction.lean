import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeInvolution
import Canon.MainEquivalence.GerbePullback
import Canon.MainEquivalence.TorsorTwist
import Mathlib.GroupTheory.NoncommCoprod

/-!
# The automorphisms of the gerbe given by central points and signs

The points of a central subgroup and the signs act on the gerbe of square roots of a line on the
stack of bundles.

## Main definitions

* `SatakeTheory.MainEquivalence.signCentre`: the action of the signs.
* `SatakeTheory.MainEquivalence.gerbeAction`: the action of central points and signs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry LanglandsStatement
open scoped IsMulCommutative MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- **The signs act on the gerbe of square roots.** -/
def signCentre {X : ClassicalPrestack k} (L : StackLine X) :
    ℤˣ →* (squareRootGerbe L).baseCenter where
  toFun ε := if ε = 1 then 1 else gerbeCentre L
  map_one' := if_pos rfl
  map_mul' ε δ := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
    · simp
    · simp
    · simp
    · simp [gerbeCentre_mul_self]

variable {X F G : Over (Spec (CommRingCat.of k))} [GrpObj F] [GrpObj G] {j : F ⟶ G} [IsMonHom j]
  (hj : IsCentralPoint j) {L : StackLine (bunStack X G)}
  (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L)

/-- **Central points and signs act on the gerbe of square roots.** -/
def gerbeAction :
    (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) × ℤˣ →* (squareRootGerbe L).baseCenter :=
  ((rootCentre L).comp ((bunCentre hj).codRestrict _ hL)).noncommCoprod (signCentre L)
    fun _ _ => Subtype.ext (mul_comm (G := CatCenter _) _ _)

end SatakeTheory.MainEquivalence

end
