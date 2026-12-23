import Canon.Lemmas.Port.Topology.Plane.JordanAnnulus
import Canon.Lemmas.Port.Topology.SphereDegree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cut-off equation of a round torus

A function on space less the axis which is a positive constant off a tube, vanishes exactly on a
torus in the tube, regularly, and is negative exactly inside it.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Port.DehnLemma

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ρ ε : ℝ}

theorem strictMonoOn_expNegInvGlue : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro a (ha : (0 : ℝ) ≤ a) b _ hab
  have hb : 0 < b := ha.trans_lt hab
  rcases ha.eq_or_lt with rfl | ha
  · simpa using expNegInvGlue.pos_of_pos hb
  · simp only [expNegInvGlue, not_le.2 ha, not_le.2 hb, if_false]
    exact Real.exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ ha hab))

end Port.DehnLemma
