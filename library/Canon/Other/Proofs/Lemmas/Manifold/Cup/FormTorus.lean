import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SurfaceCycle
import Canon.Other.Proofs.Lemmas.Topology.TorusPairing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The cup product form of the flat two-torus

The two coordinate classes `dx` and `dy` of the flat two-torus have `dx ⌣ dy = 1` on the
fundamental class of the standard orientation.
-/

noncomputable section

open scoped Manifold

namespace Canon.FlatTorus

open FiniteGauge.TorusCover

/-- The flat two-torus with the standard orientation, as a closed oriented surface. -/
@[reducible]
def surface : ClosedOrientedManifold 2 where
  carrier := Space 2
  orientation := orientation 2

/-- The increase of the `i`-th coordinate along an edge, a real one-cocycle. -/
def coordinateCochain (i : Fin 2) (σ : SingularSimplex (Space 2) 1) : ℝ :=
  (logIncrement (coordinate i) σ 0 1).im / (2 * Real.pi)

theorem logIncrement_edge (a : C(Space 2, {z : ℂ // z ≠ 0}))
    (τ : SingularSimplex (Space 2) 2) (i j : Fin 3) :
    logIncrement a (τ.edge i j) 0 1 = logIncrement a τ i j := by
  rw [logIncrement_eq a (τ.edge i j)
    ((simplexLog a τ).comp ⟨stdSimplex.map ![i, j], stdSimplex.continuous_map _⟩)
    fun p => exp_simplexLog a τ _]
  simp [logIncrement, simplexVertex, stdSimplex.map_vertex]

/-- The coordinate cochains are cocycles. -/
theorem isRealOneCocycle_coordinateCochain (i : Fin 2) :
    IsRealOneCocycle (coordinateCochain i) := fun σ => by
  simp only [coordinateCochain, logIncrement_edge]
  rw [← add_div, ← Complex.add_im]
  congr 2
  simp only [logIncrement]
  ring

/-- The class of the `i`-th coordinate. -/
def coordinateClass (i : Fin 2) : RealFirstCohomology (Space 2) :=
  (exists_isRepresentedBy_of_isRealOneCocycle (isRealOneCocycle_coordinateCochain i)).choose

theorem isRepresentedBy_coordinateClass (i : Fin 2) :
    (coordinateClass i).IsRepresentedBy (coordinateCochain i) :=
  (exists_isRepresentedBy_of_isRealOneCocycle (isRealOneCocycle_coordinateCochain i)).choose_spec

/-- On a straight segment the coordinate cochain is the difference of the coordinates. -/
theorem coordinateCochain_torusSimplex (i : Fin 2) (v : Fin 2 → Fin 2 → ℝ) :
    coordinateCochain i (torusSimplex v) = v 1 i - v 0 i := by
  let L : C(stdSimplex ℝ (Fin 2), ℂ) :=
    ⟨fun p => ((2 * Real.pi * ∑ k, p k * v k i : ℝ) : ℂ) * Complex.I,
      (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        (((continuous_apply k).comp continuous_subtype_val).mul continuous_const)))).mul
        continuous_const⟩
  rw [coordinateCochain, logIncrement_eq (coordinate i) (torusSimplex v) L fun p => ?_]
  · simp [L, simplexVertex, stdSimplex.vertex, Fin.sum_univ_two]
    field_simp
  · show _ = ((AddCircle.toCircle ((∑ k, p k * v k i : ℝ) : UnitAddCircle) : Circle) : ℂ)
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    simp [L]

/-- On the torus `dx ⌣ dy = 1`. -/
theorem cupForm_coordinateClass :
    surface.cupForm (coordinateClass 0) (coordinateClass 1) = 1 := by
  rw [surface.cupForm_eq_evalChain isFundamentalCycle_squareCycle
    (isRepresentedBy_coordinateClass 0) (isRepresentedBy_coordinateClass 1)]
  have hf : ∀ (v : Fin 3 → Fin 2 → ℝ),
      (torusSimplex v).face 2 = torusSimplex ![v 0, v 1] ∧
        (torusSimplex v).face 0 = torusSimplex ![v 1, v 2] := fun v ↦ by
    constructor <;>
    · refine (face_torusSimplex v _).trans (congrArg _ ?_)
      funext k
      fin_cases k <;> rfl
  simp only [squareCycle, map_sub, evalChain_toChain, realCupCochain, (hf _).1, (hf _).2,
    coordinateCochain_torusSimplex]
  simp [lowerCorners, upperCorners]

end Canon.FlatTorus

end
