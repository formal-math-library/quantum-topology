/-
The complex structure of the moduli space of flat connections.
-/
import Canon.QuantumRep.SUn.Prequantum

/-!
# The complex structure `I = -*`

A point of Teichmüller space gives every tangent vector of the moduli space of flat
`SU(n)`-connections a harmonic representative, and a complex structure, which is `-*` on these.

## Main results

* `QuantumRep.SUn.QuantumModuli.J_eq_iff`: the complex structure takes `v` to `w` exactly when `v`
  is the class of a harmonic form and `w` that of its image under `-*`.
-/

open FlatConnection
open scoped MatrixGroups

namespace QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
  {m : irreducibleModuli g n d}
  {v w : EuclideanSpace ℝ (Fin (moduliDim g n))}

/-- The complex structure is `-*` on harmonic representatives: it takes `v` to `w` exactly when `v`
is the class of a harmonic form and `w` that of its image under `-*`. -/
theorem QuantumModuli.J_eq_iff : Q.J h hh m v = w ↔ @IsHarmonicPair g n d Q.charted h hh m v w := by
  let := Q.charted
  have hJ := (Q.complexStructureData h hh m).2
  refine ⟨?_, hJ.2.2 v w⟩
  rintro rfl
  obtain ⟨w, hw⟩ := hJ.2.1 v
  exact (hJ.2.2 v w hw : Q.J h hh m v = w) ▸ hw

end QuantumRep.SUn
