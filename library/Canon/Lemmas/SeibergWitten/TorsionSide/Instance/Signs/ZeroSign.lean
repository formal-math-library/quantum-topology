/-
The sign of a zero of a datum against an outward field.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TurnedPiece

/-!
# The sign of a zero

The sign of a monopole of a datum against an outward field is the parity of the flow from the
turned configuration with the whole defect of the turned field to the monopole.  The sign of a
zero is that of a representative adapted to the ends.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.PreData.pieceSign`: the sign of a configuration.
* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroSign`: the sign of a zero.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_zeroSign_eq`: it is read from an adapted
  representative.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- **The sign of a configuration of the field `u` against an outward field**: the parity of the
flow from the turned configuration with the defect of the turned field. -/
def PreData.pieceSign (d : P.PreData b) (Q : P.OutwardField) (u : P.Field)
    (f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) : ℤˣ :=
  pieceParity d.isFrame u (defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)))
    (d.turnedConfiguration Q) f

namespace Data

variable (d : P.Data b) (Q : P.OutwardField)

/-- **The sign of a zero against an outward field**: that of a representative adapted to the
ends. -/
def zeroSign (z : d.Zero) : ℤ :=
  d.pieceSign Q (d.exists_representative z).choose.1.1 (d.exists_representative z).choose.1.2

/-- The sign of a zero is that of one of its adapted representatives. -/
theorem exists_zeroSign_eq (z : d.Zero) :
    ∃ p : EndSolution d.isFrame d.endField d.form d.reference, Quot.mk _ p = z ∧
      (∀ x, 1 < d.exhaustion x →
        direction d.isFrame p.1.1 x = direction d.isFrame d.endField x) ∧
      Tendsto (fun x => p.1.2 x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) ∧
      d.zeroSign Q z = d.pieceSign Q p.1.1 p.1.2 :=
  let h := (d.exists_representative z).choose_spec
  ⟨_, h.1, h.2.1, h.2.2, rfl⟩

/-- The sign of a zero is one or minus one. -/
theorem natAbs_zeroSign (z : d.Zero) : (d.zeroSign Q z).natAbs = 1 :=
  Int.units_natAbs _

end Data

end SeibergWitten.TorsionSide.TorusManifold

end
