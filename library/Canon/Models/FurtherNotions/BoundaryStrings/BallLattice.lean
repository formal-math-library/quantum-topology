/-
A lattice with smooth boundary in the ball.
-/
import Canon.LatticeConjectures.PlaquetteCurves.CellulatedSpace.Sanity
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.Topology.BallGluing
import Canon.Manifold.Models.ClosedBall
import Canon.Lemmas.FurtherNotions.BoundaryStrings.Region

/-!
# A lattice in the ball

The theta graph on the boundary sphere of the ball cuts it into three faces. It is a lattice in the
ball with two vertices, three edges and three two-cells, all of them in the boundary, and one
three-cell. The boundary surface of the thickened graph, cut along the curves of the faces, has two
pieces, and one of them faces the outside.

## Main definitions

* `FurtherNotions.BoundaryStrings.BallLattice.lattice`: the lattice.
-/

namespace FurtherNotions.BoundaryStrings.BallLattice

open CombinatorialMapB CombinatorialMapB.ThetaSphere LatticeConjectures Metric
open scoped RealInnerProductSpace

/-- The curves of the three faces. -/
abbrev curves : PlaquetteCurves thetaSphere (Fin 3) := ofSystem facialSystem

/-- The vertex, the edge with the face, and the side of the sphere of a flag. -/
def coords : curves.Flag ≃ FlagCoord := flagEquiv

/-- The changes of a flag act on these coordinates as on those of the facial system. -/
theorem coords_change (i : Fin 4) (f : curves.Flag) :
    coords (curves.change i f) = flagChange i (coords f) :=
  (congrArg coords (CellulatedSpaceTest.change_ofSystem facialSystem i f)).trans
    (CombinatorialMapB.CellulatedSpaceTest.flagEquiv_change i f)

/-- Adjacent gaps of the faces lie on one side of the sphere. -/
theorem facialClass_eq (a b : curves.Gap) (h : curves.AreAdjacent a b) :
    PlaquetteSystemTest.facialClass a = PlaquetteSystemTest.facialClass b := by
  refine PlaquetteSystemTest.facialClass_eq a b ?_
  have hjoin : curves.joinGap = facialSystem.joinGap := by
    funext ⟨d, c, top, i⟩
    cases c <;> rfl
  rwa [PlaquetteCurves.AreAdjacent, hjoin] at h

/-- The piece of a flag lies on its side of the sphere. -/
theorem facialClass_flagCell (f : curves.Flag) :
    Quot.lift _ facialClass_eq (flagCell curves f) = !(coords f).2.2 :=
  (by decide : ∀ f : facialSystem.Flag,
    Quot.lift _ facialClass_eq (flagCell curves f) = !(flagEquiv f).2.2) f

/-- Two flags have the same piece exactly when they lie on the same side of the sphere. -/
theorem flagCell_eq_iff (f g : curves.Flag) :
    flagCell curves f = flagCell curves g ↔ (coords f).2.2 = (coords g).2.2 := by
  refine ⟨fun e => Bool.not_inj ((facialClass_flagCell f).symm.trans
    ((congrArg (Quot.lift _ facialClass_eq) e).trans (facialClass_flagCell g))), fun e => ?_⟩
  have h := (eq_of_position_eq (A := Quot curves.AreAdjacent) (s := Pi.single 3 1)
    (t := Pi.single 3 1) (x := coords f) (y := coords g)
    (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp) ?_).2
    (fun x => flagCell curves (coords.symm x)) fun i z hi => ?_
  · simpa using h
  · generalize coords f = x at e
    generalize coords g = y at e
    obtain ⟨v, k, b⟩ := x
    obtain ⟨v', k', b'⟩ := y
    obtain rfl : b = b' := e
    funext j
    fin_cases j <;> fin_cases k <;> fin_cases k' <;> simp [position]
  · have hi3 : i ≠ 3 := by
      rintro rfl
      simp at hi
    rw [← flagCell_change curves hi3]
    exact congrArg _ (coords.injective (by simp [coords_change]))

/-- The map to the three-sphere that is radial on the tetrahedra. -/
noncomputable def toSphere :
    curves.cellulatedSpace → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quot.lift (fun a => spherePosition (coords a.1) a.2) (by
    rintro ⟨f, s⟩ ⟨g, t⟩ ⟨i, rfl, rfl, h⟩
    change spherePosition (coords f) s = spherePosition (coords (curves.change i f)) s
    rw [coords_change, spherePosition_flagChange h])

/-- The tetrahedra fill the three-sphere once. -/
theorem bijective_toSphere : Function.Bijective toSphere := by
  refine ⟨?_, fun p => ?_⟩
  · intro a b
    refine Quot.induction_on₂ a b ?_
    rintro ⟨f, s⟩ ⟨g, t⟩ h
    obtain ⟨rfl, hc⟩ := eq_of_spherePosition_eq (A := curves.cellulatedSpace) h
    have := hc (fun x => curves.toCellulatedSpace (coords.symm x) s) fun i z hi =>
      CellulatedSpaceTest.toCellulatedSpace_change curves
        (coords.injective (by simp [coords_change])) s hi
    change curves.toCellulatedSpace f s = curves.toCellulatedSpace g s
    simpa using this
  · obtain ⟨x, t, h⟩ := exists_spherePosition_eq p
    exact ⟨curves.toCellulatedSpace (coords.symm x) t,
      (congrArg (spherePosition · t) (coords.apply_symm_apply x)).trans h⟩

/-- The faces of the theta graph cellulate the three-sphere. -/
noncomputable def sphereHomeomorph :
    curves.cellulatedSpace ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  have := CellulatedSpaceTest.compactSpace_cellulatedSpace curves
  have hc : Continuous toSphere :=
    continuous_quot_lift _ (continuous_sigma fun f => continuous_spherePosition (coords f))
  hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_toSphere)

/-- The piece on one side of the sphere faces the outside. -/
def outside : Set (Quot curves.AreAdjacent) := {flagCell curves (coords.symm (false, 0, false))}

/-- The region is a half of the three-sphere. -/
theorem mem_region_iff (y : curves.cellulatedSpace) :
    y ∈ region curves outside ↔
      ⟪(sphereHomeomorph y : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 3 1⟫ ≤ 0 := by
  have key (f : curves.Flag) (t : stdSimplex ℝ (Fin 4)) :
      ⟪(sphereHomeomorph (curves.toCellulatedSpace f t) : EuclideanSpace ℝ (Fin 4)),
        EuclideanSpace.single 3 1⟫ ≤ 0 ↔ flagCell curves f ∈ outside → (t : Fin 4 → ℝ) 3 = 0 := by
    have ht := stdSimplex.zero_le t 3
    rw [outside, Set.mem_singleton_iff, flagCell_eq_iff, coords.apply_symm_apply]
    change ⟪(spherePosition (coords f) t : EuclideanSpace ℝ (Fin 4)), _⟫ ≤ 0 ↔ _
    have hc : 0 < ‖WithLp.toLp 2 (position (coords f) (t : Fin 4 → ℝ))‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (by simpa using position_ne_zero (coords f) t))
    simp only [spherePosition, EuclideanSpace.inner_single_right]
    generalize ‖WithLp.toLp 2 (position (coords f) (t : Fin 4 → ℝ))‖⁻¹ = c at hc
    obtain ⟨v, k, b⟩ := coords f
    cases b
    · simpa [position, mul_nonpos_iff, hc.le, hc.not_ge] using
        ⟨fun h => le_antisymm h ht, fun h => h.le⟩
    · simp [position, hc.le, ht, mul_nonneg]
  constructor
  · rintro ⟨f, t, rfl, h⟩
    exact (key f t).2 h
  · induction y using Quot.inductionOn with | _ a
    exact fun h => ⟨a.1, a.2, rfl, (key a.1 a.2).1 h⟩

/-- The curves of a plaquette system run along no edge twice. -/
theorem once (p : Fin 3) : ∀ x ∈ curves.loop p, ∀ y ∈ curves.loop p, x.2.1 = false →
    y.2.1 = false → thetaSphere.edge x.1 = thetaSphere.edge y.1 → x = y := by
  intro x hx y hy
  obtain ⟨m, rfl⟩ := curves.mem_loop_iff_iterate.1 hx
  obtain ⟨l, rfl⟩ := curves.mem_loop_iff_iterate.1 hy
  exact facialSystem.once p m l

/-- The theta graph and its faces on the boundary sphere as a lattice in the ball. -/
noncomputable def lattice :
    LatticeIn curves (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  outside := outside
  isManifold := ⟨inferInstanceAs (ChartedSpace (EuclideanHalfSpace 3) (Manifold.ClosedBall 3))⟩
  fills := by
    obtain ⟨e, -⟩ := exists_homeomorph_hemisphere_convexBody'
      (E := EuclideanSpace ℝ (Fin 4)) (F := EuclideanSpace ℝ (Fin 3)) (by simp)
      (EuclideanSpace.single 3 1) (by simp) (convex_closedBall 0 1) (isCompact_closedBall 0 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
    exact ⟨((sphereHomeomorph.subtype mem_region_iff).trans e).symm⟩
  hasPassage := PlaquetteCurvesTest.facial_isCellulation.1
  once := once

end FurtherNotions.BoundaryStrings.BallLattice
