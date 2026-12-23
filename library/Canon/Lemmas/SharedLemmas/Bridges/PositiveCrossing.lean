import Canon.Lemmas.GaussDiagram.Formula.DiagramCode
import Canon.Skein.Surface.SimpleDiagram

/-!
# Positive crossings of a long knot

The Gauss diagram of a long knot asks at each crossing whether it is positive
(`Knot.LongKnot.Positive`), while the official `FiniteTypeSurface.crossingSign` gives the sign of
two tangent vectors in the complex plane. A crossing is positive exactly when the official sign of
the velocities of its upper and its lower strand is `1`, and at every crossing of a regular long
knot that is not positive this sign is `-1`.
-/

open Diagram (planeDet)

namespace SharedLemmas

open Complex Knot FiniteTypeSurface

/-- The sign of two vectors of the plane is the sign of their determinant. -/
theorem crossingSign_repr_symm (u v : EuclideanSpace ℝ (Fin 2)) :
    crossingSign (orthonormalBasisOneI.repr.symm u) (orthonormalBasisOneI.repr.symm v) =
      SignType.sign (planeDet u v) := by
  simp [crossingSign, planeDet, orthonormalBasisOneI_repr_symm_apply]

/-- A crossing is positive exactly when the velocities of its upper and its lower strand have the
official sign `1`. -/
theorem positive_iff_crossingSign_eq_one {K : LongKnot} {s t : ℝ} :
    K.Positive s t ↔ crossingSign (orthonormalBasisOneI.repr.symm (deriv K.proj s))
      (orthonormalBasisOneI.repr.symm (deriv K.proj t)) = 1 := by
  rw [crossingSign_repr_symm, LongKnot.Positive]
  rcases lt_trichotomy (planeDet (deriv K.proj s) (deriv K.proj t)) 0 with h | h | h
  · simp [sign_neg h, h.not_gt]
  · simp [h]
  · simp [sign_pos h, h]

/-- At the crossings of a regular long knot the official sign is `1` or `-1`, according to whether
the crossing is positive. -/
theorem crossingSign_eq_ite {K : LongKnot} (hK : K.IsRegular) {s t : ℝ} (h : K.Crossing s t)
    [Decidable (K.Positive s t)] :
    crossingSign (orthonormalBasisOneI.repr.symm (deriv K.proj s))
      (orthonormalBasisOneI.repr.symm (deriv K.proj t)) = if K.Positive s t then 1 else -1 := by
  have h0 := Diagram.planeDet_ne_zero_of_linearIndependent (hK.2.1 s t h.ne h.1)
  rw [crossingSign_repr_symm]
  split_ifs with hp
  · rw [sign_pos hp, SignType.coe_one]
  · rw [sign_neg (lt_of_le_of_ne (not_lt.1 hp) h0), SignType.coe_neg_one]

end SharedLemmas
