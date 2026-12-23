/-
Faces of the configuration space of the three-sphere over its finite points.
-/
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm
import Canon.Lemmas.Manifold3.KKT.Primitive.Polar

/-!
# Faces over finite points of the three-sphere

The polar coordinates of a finite point and a direction lie in the domains of the polar maps at the
diagonal and where the first point tends to infinity.
-/

open Set Manifold Manifold.PropagatorSanity Manifold3.KKT

noncomputable section

namespace Published5

open PropagatorWitnesses (end₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- A finite point and a direction give a point of the diagonal. -/
theorem mem_diagonalDomain_coe (a z : E) {u : E} (hu : u ≠ 0) :
    ((z, 0, u) : E × ℝ × E) ∈ diagonalDomain end₃ (a : S) := by
  refine ⟨⟨?_, ?_, le_rfl, hu⟩, ?_, ?_⟩
  · simp [PropagatorWitnesses.chartX, PropagatorWitnesses.chartAt_coe]
  · simp [PropagatorWitnesses.chartX, PropagatorWitnesses.chartAt_coe]
  · rw [PropagatorWitnesses.end₃_zero]
    exact OnePoint.coe_ne_infty _
  · rw [PropagatorWitnesses.end₃_zero]
    exact OnePoint.coe_ne_infty _

/-- A direction and a finite point give a point of the face where the first point is at infinity. -/
theorem mem_firstDomain_coe (a z : E) {u : E} (hu : u ≠ 0) :
    ((0, u, z) : ℝ × E × E) ∈ firstDomain end₃ 1 (a : S) := by
  refine ⟨le_rfl, hu, by simp, ?_, ?_, ?_⟩
  · simp [PropagatorWitnesses.chartX, PropagatorWitnesses.chartAt_coe]
  · rw [PropagatorWitnesses.end₃_zero]
    exact OnePoint.coe_ne_infty _
  · rw [show ((0, u, z) : ℝ × E × E).1 • ((0, u, z) : ℝ × E × E).2.1 = 0 from zero_smul ℝ u,
      PropagatorWitnesses.end₃_zero]
    exact OnePoint.coe_ne_infty _

end Published5
