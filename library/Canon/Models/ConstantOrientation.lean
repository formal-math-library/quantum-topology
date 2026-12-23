import Canon.Topology.Knot.ColoredJones.KauffmanBracket

noncomputable section

namespace ConstantOrientation

open Manifold

/-- The constant manifold orientation of `ℝ³`, charted on itself as model space, whose value at
each point is the usual orientation `Canon.Skein.StandardBall.orientation`, that is, the class of
the ordered basis `(1,0,0), (0,1,0), (0,0,1)`.
See more: Sikora–Westbury, Confluence theory for graphs, §3.2 (unnumbered, prose).
-/
def standard :
    ManifoldOrientation (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ)) (ℝ × ℝ × ℝ) := {
  toFun := fun _ ↦ Orientation.reindex ℝ (ℝ × ℝ × ℝ) (finCongr <|
      Fact.out (p := Module.finrank ℝ (ℝ × ℝ × ℝ) = 3)).symm Canon.Skein.StandardBall.orientation
  eventually_det_pos := by
    intro _
    apply Filter.Eventually.of_forall
    intro _ u v hu hv
    -- Two bases in the same class have a positive change-of-basis determinant.
    have hpos := (u.orientation_eq_iff_det_pos v).mp (hu.trans hv.symm)
    -- The chart is the identity, and so is its derivative.
    rw [extChartAt_model_space_eq_id]
    rw [PartialEquiv.refl_coe, mfderiv_id]
    exact hpos }

/-- The mirror orientation of `ℝ³`: at each point it is the negative of the one given by
`standard`.
See more: Sikora–Westbury, Confluence theory for graphs, §3.2 (unnumbered, prose).
-/
def reversed :
    ManifoldOrientation (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ)) (ℝ × ℝ × ℝ) := {
  toFun := fun x ↦ -(standard.toFun x)
  eventually_det_pos := by
    intro _
    apply Filter.Eventually.of_forall
    intro _ u v hu hv
    -- Both bases lie in the class opposite to the usual one.
    have hpos := (u.orientation_eq_iff_det_pos v).mp (hu.trans hv.symm)
    rw [extChartAt_model_space_eq_id]
    rw [PartialEquiv.refl_coe, mfderiv_id]
    exact hpos }

end ConstantOrientation
