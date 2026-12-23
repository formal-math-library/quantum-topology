/-
Proof of the homotopy classification of lens spaces.
-/
import Canon.Lemmas.Manifold3.LensSpace.HomotopyClassification
import Canon.Manifold3.LensSpace.Statements

/-!
# The homotopy classification of lens spaces: proof

The lens space is the quotient of the unit sphere of `ℂ²` by the powers of
`(z, w) ↦ (ζ z, ζ ^ q w)`, so the classification is
`Manifold3.ComplexSphere.nonempty_homotopyEquiv_iff_of_cyclic`.
-/

open Topology

namespace Manifold3.LensSpace

/-- The homotopy classification of lens spaces.

Route: as in Theorem 11.35 of the source, a map of lens spaces lifts to a map of the three-sphere
that intertwines the rotations (`Manifold3.ComplexSphere.exists_intertwining_lift`), and its degree
`d` satisfies `d q ≡ j² q'` modulo `p`, where `j` is its value on the fundamental groups
(`Manifold3.ComplexSphere.degree_mul_modEq`). The lift of a homotopy equivalence has degree `±1`
(`Manifold3.ComplexSphere.degree_eq_one_of_lift_homotopic_id`), and all degrees with this congruence
occur (`Manifold3.ComplexSphere.exists_intertwining_degree_eq`). Departures: the congruence comes
from a comparison with power maps (`Manifold3.ComplexSphere.exists_model_intertwining`) and not from
the cellular chain complexes of the universal covers. Neither obstruction theory nor Whitehead's
theorem (Theorem 6.71) is used: a map of degree `±1` has such a map in the other direction, and the
composites, of degree `1`, are homotopic to the identity
(`Manifold3.ComplexSphere.comp_homotopic_id`), by a deformation cell by cell
(`Manifold3.ComplexSphere.exists_intertwining_homotopy`). -/
theorem nonempty_homotopyEquiv_iff_proved (p : ℕ) (hp : 2 ≤ p) (q q' : ℤ)
    (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p : ℤ) q') :
    Nonempty (ContinuousMap.HomotopyEquiv (LensSpace p q) (LensSpace p q')) ↔
      ∃ n : ℤ, q * q' ≡ n ^ 2 [ZMOD p] ∨ q * q' ≡ -n ^ 2 [ZMOD p] := by
  have hf : ∀ r : ℤ, IsQuotientMap (LensSpace.mk p r) := fun _ => isQuotientMap_quotient_mk'
  exact ComplexSphere.nonempty_homotopyEquiv_iff_of_cyclic (by omega) (hf q) (hf q') hq hq'
    (fun x y => (Quotient.eq (r := lensSetoid p q)).trans
      (exists_congr fun _ => ComplexSphere.rot_eq_iff.symm))
    fun x y => (Quotient.eq (r := lensSetoid p q')).trans
      (exists_congr fun _ => ComplexSphere.rot_eq_iff.symm)

end Manifold3.LensSpace
