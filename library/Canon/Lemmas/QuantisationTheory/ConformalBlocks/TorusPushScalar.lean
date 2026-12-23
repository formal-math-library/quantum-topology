/-
The scalar of a morphism of the torus which does not fix the Lagrangian subgroup.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.Bordism.MarkedTorusComposite
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.DiagonalPeriods
import Canon.Lemmas.FurtherNotions.Ghost.GhostFactor

/-!
# A turn of the torus between two lines

The diffeomorphism with the rows `(1, 1)` and `(-1, 0)` pulls the class `a` back to `a + b` and
`a + b` back to `b`.  So it pushes the line of `a + b` forward to the line of `a` and pulls it
back to the line of `b`: as a morphism from the one to the other it acts on the powers of the ghost
theory by its integer alone, while the change of frame from the pulled back line to that of `a` is
not trivial.

## Main results

* `FarTopology.ConformalBlocks.TorusTurn.ghostFactor_morphism`: the action of the integer alone.
* `FarTopology.ConformalBlocks.TorusTurn.map_span_add`: the pull-back is the other circle.
* `FarTopology.ConformalBlocks.TorusTurn.not_isFrameExponent_zero`: its frame differs.
-/

noncomputable section

open AlgebraicTopology BordismB BordismB.MarkedSurface Manifold.FlatTorus
open scoped Manifold ContDiff Real

namespace FarTopology.ConformalBlocks.TorusTurn

/-- The matrix with the rows `(1, 1)` and `(-1, 0)`. -/
def matrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- The line of the sum of the two classes is Lagrangian. -/
theorem isCupLagrangian_add :
    flatTorus.IsCupLagrangian
      (Submodule.span ℤ {windingClassOne ℤ + windingClassTwo ℤ}) :=
  isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The torus with the line of the sum of the two classes, without labels. -/
def source : Labeled (LevelLabel hN K) :=
  Labeled.mk (plainTorus isCupLagrangian_add) fun p => absurd p.2 (Finset.notMem_empty _)

/-- The torus with the line of the first class, without labels. -/
def target : Labeled (LevelLabel hN K) :=
  Labeled.mk plainTorusOne fun p => absurd p.2 (Finset.notMem_empty _)

/-- The turn with the integer `s`, as a morphism between these tori. -/
def morphism (s : ℤ) : source (hN := hN) (K := K) ⟶ target :=
  ⟨⟨Quot.mk _ (plainTorusMatrix _ _ matrix), s⟩, fun _ _ p => absurd p.2 (Finset.notMem_empty _)⟩

/-- The turn pushes the line of the sum forward to that of the first class. -/
theorem push_morphism (s : ℤ) :
    Morphism.push (morphism (hN := hN) (K := K) s).toMorphism.isotopyClass
        (source (hN := hN) (K := K)).toMarkedSurface.lagrangian =
      Submodule.span ℤ {windingClassOne ℤ} := by
  refine Morphism.push_mk_span_singleton (plainTorusMatrix isCupLagrangian_add
    isIntegralLagrangian_flatTorus_span_windingClassOne matrix) ?_
  have h := map_matrixDiffeo_smul_add_smul matrix 1 0
  simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at h
  rw [show matrix.1 0 0 = (1 : ℤ) from rfl, show matrix.1 0 1 = (1 : ℤ) from rfl] at h
  simp only [one_smul] at h
  exact h

/-- **The turn acts by its integer alone.** -/
theorem ghostFactor_morphism (α : ℂ) (s : ℤ) {m : ℕ}
    (c : PointedCurve (target (hN := hN) (K := K)).toMarkedSurface m) :
    ghostFactor α (morphism (hN := hN) (K := K) s).toMorphism c =
      Complex.exp (-(π * Complex.I * α * s) / 2) :=
  ghostFactor_of_push_eq α (push_morphism s) c

/-- The turn pulls the line of the sum back to that of the second class. -/
theorem map_span_add :
    (Submodule.span ℤ {windingClassOne ℤ + windingClassTwo ℤ}).map
        (singularCohomologyB.map ℤ ℤ 1
          (⟨matrixDiffeo matrix, (matrixDiffeo matrix).continuous⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))) =
      Submodule.span ℤ {windingClassTwo ℤ} := by
  rw [Submodule.map_span, Set.image_singleton]
  have h := map_matrixDiffeo_smul_add_smul matrix 1 1
  simp only [one_smul] at h
  rw [h, show matrix.1 0 0 = (1 : ℤ) from rfl, show matrix.1 0 1 = (1 : ℤ) from rfl,
    show matrix.1 1 0 = (-1 : ℤ) from rfl, show matrix.1 1 1 = (0 : ℤ) from rfl]
  simp

/-- **Between the circles the frame changes**: zero is no exponent from the second to the
first. -/
theorem not_isFrameExponent_zero :
    letI := PlumbedTorus.surfaceChartedSpace 0
    ¬ IsFrameExponent flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
      (Submodule.span ℤ {windingClassOne ℤ}) 0 := fun h => by
  have e := (PlumbedTorus.isFrameExponent_circles 0).1 h
  have hpos : 0 < Real.log (2 * π / PlumbedTorus.period) :=
    Real.log_pos ((one_lt_div PlumbedTorus.period_pos).2 PlumbedTorus.period_lt_two_pi)
  exact hpos.ne (by exact_mod_cast e)

end FarTopology.ConformalBlocks.TorusTurn

end
