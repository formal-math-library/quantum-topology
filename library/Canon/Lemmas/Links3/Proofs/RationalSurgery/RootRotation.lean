import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.Handle
import Canon.Topology.CWComplex.Classical.Skeleton

/-!
# The rotations of real four space by roots of unity

The action on the handle in the proof of the formula for the Casson-Gordon invariants is, in the
complex coordinates, by the rotations whose quotient of the sphere is a lens space.
-/

namespace Published3.Links.RootRotation

open FurtherProofs.RationalSurgery.Manifold3
open FurtherProofs.RationalSurgery.Knot.CassonGordon

/-- The residue class of `k` acts by the `k`-th power of the rotation with the weights `1` and
`-q`. -/
theorem rotAction_smul (p : ℕ+) (q k : ℤ) (w : EuclideanSpace ℂ (Fin 2)) :
    (Collar.rotAction p q).smul (Multiplicative.ofAdd (k : ZMod p)) (coordIsometry w) =
      coordIsometry (LensSpace.diagRotation p (-q) k w) := by
  have h (j : ℤ) : (ZMod.toCircle (j : ZMod p) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ j := by
    rw [ZMod.toCircle_intCast, ← Complex.exp_int_mul]
    ring_nf
  have hw : w = !₂[w 0, w 1] := by
    ext i
    fin_cases i <;> rfl
  have key := SquareSurface.realRot_pairEquiv (ZMod.toCircle (k : ZMod p))
    (ZMod.toCircle (((-q : ℤ) : ZMod p) * (k : ZMod p))) (w 0, w 1)
  rw [SquareSurface.pairEquiv_apply, SquareSurface.pairEquiv_apply, ← hw, ← Int.cast_mul, h, h,
    Int.cast_mul] at key
  exact key

end Published3.Links.RootRotation
