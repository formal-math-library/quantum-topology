/-
Lescop's invariant recovers Walker's: proof.
-/
import Canon.Bridge.Proofs.Lescop.GeneralSlope
import Canon.Bridge.Proofs.Lescop.UnitSlope
import Canon.Bridge.Proofs.Lescop.WalkerCasson
import Canon.Bridge.Proofs.Lescop.WalkerUnique
import Canon.Bridge.Proofs.Lescop.WalkerValue
import Canon.Bridge.Proofs.Lescop.WellDefined
import Canon.Lescop.Invariant.Statements

/-!
# Lescop's invariant and Walker's: proof

Divided by half the order of the first homology, Lescop's invariant obeys Walker's surgery formula
on rational homology spheres, so it is Walker's invariant there.
-/

open scoped Manifold

namespace Lescop

open Casson.IsWalkerInvariant in
/-- **Lescop's invariant recovers Walker's.**

Route: Lescop's theorem that all surgery presentations of a manifold give the same value is
`Lescop.wellDefined`; the order of the first homology is the determinant of the linking matrix
(`Kirby.IsSurgery.firstHomologyOrder_eq`).  Her invariant divided by half of it
(`Lescop.walkerValue`) obeys Walker's surgery formula for integral slopes by the algebra of the
global formula and the Alexander polynomial of a presented knot
(`Lescop.walkerValue_sub_eq_surgeryJump_of_unit`), hence for every slope
(`Casson.IsWalkerInvariant.surgeryFormula_of_integral`); the formula gives twice Casson's
invariant on homology spheres (`Casson.IsWalkerInvariant.extendsCasson_of_surgery`) and determines
the function by chains of surgeries on knots (`Casson.IsWalkerInvariant.eq`).
Departure: the source quotes the comparison; Walker's representation-theoretic invariant is not
built, existence comes from Lescop's formula. -/
theorem lescopInvariant_eq_walker_proved :
    (∃! lamW, Casson.IsWalkerInvariant lamW) ∧
    ∀ lamW, Casson.IsWalkerInvariant lamW →
      ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (z : ℚ),
        IsLescopInvariant M z ↔
          z = (Manifold3.firstHomologyOrder M.carrier : ℚ) / 2 * lamW M hM := by
  have hinv : ∀ (M N : BordismB.ClosedOrientedManifold 3) (hM hN),
      M.orientation.Diffeomorphic N.orientation → walkerValue M hM = walkerValue N hN :=
    fun _ _ hM hN hd => walkerValue_diffeomorphic hM hN hd
  have hsurg := surgeryFormula_of_integral hinv walkerValue_sub_eq_surgeryJump_of_unit
  have h : Casson.IsWalkerInvariant walkerValue :=
    ⟨hinv, walkerValue_sphere, hsurg, extendsCasson_of_surgery hinv walkerValue_sphere hsurg⟩
  exact ⟨⟨walkerValue, h, fun _ hf => Casson.IsWalkerInvariant.eq hf h⟩,
    fun _ hf M hM z => Casson.IsWalkerInvariant.eq hf h ▸ isLescopInvariant_iff_walkerValue hM z⟩

end Lescop
