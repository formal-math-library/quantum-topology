import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# An annulus in the torus

The open annulus `S¹ × ℝ` is embedded in the torus as a neighbourhood of the circle `{1} × S¹`.
-/

namespace Published3

open Real

/-- An open annulus in the torus around the circle of the points `(1, z)`. -/
theorem isOpenEmbedding_torusAnnulus : Topology.IsOpenEmbedding fun p : Circle × ℝ =>
    (Circle.exp (arctan p.2), p.1) := by
  have h (t : ℝ) : Complex.arg (Circle.exp (arctan t)) = arctan t :=
    Circle.arg_exp (by linarith [neg_pi_div_two_lt_arctan t, pi_pos])
      (by linarith [arctan_lt_pi_div_two t, pi_pos])
  have h' : Topology.IsOpenEmbedding fun t => Circle.exp (arctan t) := by
    refine (isLocalHomeomorph_circleExp.comp (tanPartialHomeomorph.symm.isOpenEmbedding
      rfl).isLocalHomeomorph).isOpenEmbedding_of_injective fun s t hst => arctan_injective ?_
    rw [← h s, ← h t]
    exact congrArg (fun z : Circle => Complex.arg z) hst
  exact (Homeomorph.prodComm _ _).isOpenEmbedding.comp (.prodMap .id h')

end Published3
