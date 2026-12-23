/-
A value of the turned direction on the diagonal.
-/
import Canon.Lemmas.Published5.PropagatorFamily.TurnedFrames

/-!
# A value of the turned direction

At the origin the direction read in the turned frames rotates as time goes on, and the solid angle
of this rotation does not vanish.

## Main results

* `Published5.pullSolid_turned_ne_zero`: a value of its solid angle.
-/

open Set Filter Module Manifold Manifold.PropagatorSanity Manifold3.KKT
open scoped ContDiff Topology

noncomputable section

namespace Published5

attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The direction read in the turned frames, in the coordinates of three-space. -/
theorem framedDirection_turnedFrame (t : ℝ) (a z u : E) :
    framedDirection (a : S) (turnedFrame t) (z, u) = turn (t * (bump z * bump z)) u :=
  (turnedFrame_symm_apply t (z : S) _).trans (congrArg (turn _)
    (DFunLike.congr_fun (PropagatorWitnesses.tangentCoordChange_coe a z z) u))

/-- The direction read in the frame of translations, in the coordinates of three-space. -/
theorem framedDirection_sphereFrame (a z u : E) :
    framedDirection (a : S) sphereFrame (z, u) = u :=
  DFunLike.congr_fun (PropagatorWitnesses.tangentCoordChange_coe a z z) u

/-- The velocity of the rotation about the third axis. -/
theorem hasDerivAt_turn (v : E) : HasDerivAt (fun θ => turn θ v) (spin v) 0 := by
  have h₁ : HasDerivAt (fun θ => v + Real.sin θ • spin v) (spin v) 0 := by
    simpa using ((Real.hasDerivAt_sin 0).smul_const (spin v)).const_add v
  have h₂ : HasDerivAt (fun θ => (1 - Real.cos θ) • spin (spin v)) 0 0 := by
    simpa using ((Real.hasDerivAt_cos 0).const_sub 1).smul_const (spin (spin v))
  exact (h₁.add h₂).congr_deriv (add_zero _)

/-- The solid angle of the direction read in the turned frames does not vanish in the direction of
the time. -/
theorem pullSolid_turned_ne_zero : pullSolid
    (fun q : ℝ × E × ℝ × E => framedDirection ((0 : E) : S) (turnedFrame q.1) (q.2.1, q.2.2.2))
    (0, 0, 0, EuclideanSpace.single 0 1)
    ![(1, 0, 0, 0), (0, 0, 0, EuclideanSpace.single 2 1)] ≠ 0 := by
  simp only [framedDirection_turnedFrame]
  set G : ℝ × E × ℝ × E → E := fun q => turn (q.1 * (bump q.2.1 * bump q.2.1)) q.2.2.2
  set q₀ : ℝ × E × ℝ × E := (0, 0, 0, EuclideanSpace.single 0 1)
  have hb : ContDiff ℝ ∞ fun q : ℝ × E × ℝ × E => bump q.2.1 :=
    contDiff_bump.comp (contDiff_fst.comp contDiff_snd)
  have hG : DifferentiableAt ℝ G q₀ :=
    (((contDiff_turn.comp (contDiff_fst.mul (hb.mul hb))).clm_apply
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).differentiable (by simp)) q₀
  have hc : ∀ v : ℝ × E × ℝ × E, HasDerivAt (fun s : ℝ => G (q₀ + s • v)) (fderiv ℝ G q₀ v) 0 :=
    fun v => by
      have h : HasDerivAt (fun s : ℝ => q₀ + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q₀
      have h' : HasFDerivAt G (fderiv ℝ G q₀) (q₀ + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact hG.hasFDerivAt
      exact h'.comp_hasDerivAt 0 h
  have h₁ : fderiv ℝ G q₀ (1, 0, 0, 0) = spin (EuclideanSpace.single 0 1) := by
    refine (hc _).unique ((hasDerivAt_turn _).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_))
    simp [G, q₀, bump_zero]
  have h₂ : fderiv ℝ G q₀ (0, 0, 0, EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
    have h : HasDerivAt (fun s : ℝ => (EuclideanSpace.single 0 1 : E) +
        s • EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 2 1 : E)).const_add
        (EuclideanSpace.single 0 1)
    refine (hc _).unique (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp [G, q₀, turn_zero]
  have h₃ : pullSolid G q₀ ![(1, 0, 0, 0), (0, 0, 0, EuclideanSpace.single 2 1)] =
      solidAngleForm (G q₀) ![spin (EuclideanSpace.single 0 1), EuclideanSpace.single 2 1] :=
    congrArg (solidAngleForm (G q₀)) (funext fun i => by
      fin_cases i
      · exact h₁
      · exact h₂)
  rw [h₃, SolidAngle.apply_eq_det]
  simp [G, q₀, turn_zero, spin, Matrix.det_fin_three]

end Published5
