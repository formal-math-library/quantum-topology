/-
A trisection diagram of genus one on the flat torus.
-/
import Canon.Lemmas.Trisection.DiagramCurves
import Canon.Lemmas.Trisection.TorusCurves

/-!
# The trisection diagram of slopes `0`, `∞`, `1`

On the torus the three closed geodesics `(t, 0)`, `(0, t)` and `(t, π + t)` of
`Trisection.TorusCurves` cross pairwise once, and each two of them form the Heegaard diagram of
genus one of the 3-sphere: they form a trisection diagram with parameters `(1; 0, 0, 0)`.

* `Trisection.TorusDiagram.diagram`: the diagram.
* `Trisection.TorusDiagram.mirror`: the same curves on the torus with the opposite orientation.
* `Trisection.TorusDiagram.isCode_code`: `Trisection.TorusCurves.code` is its datum.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection.TorusDiagram

open Manifold

/-- The three curves. -/
abbrev curves : Fin 3 → Fin 1 → Circle → FlatTorus 2 :=
  TorusCurves.curves TorusCurves.Shear.id π

/-- The velocities of the three curves are constant. -/
theorem velocity_curves (c : Fin 3) (i : Fin 1) (t : ℝ) :
    velocity (curves c i) t =
      (2 * π)⁻¹ • !₂[(TorusCurves.dir c).1, (TorusCurves.dir c).2] :=
  (TorusCurves.mfderiv_curves _ _ c i t).trans (TorusCurves.vel_id π c t)

theorem model_zero : model 0 = closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [← TorusCurves.frontier_ball.1]
  simp [model]

theorem frontier_model_zero :
    frontier (model 0) = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [model_zero, TorusCurves.frontier_ball.2]

theorem areDiagramCurves_curves : AreDiagramCurves 1 (fun _ => 0) curves where
  isSmoothEmbedding c i := TorusCurves.isSmoothEmbedding_curves _ _ c i fun t => by
    rw [TorusCurves.vel_id]
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    fin_cases c <;> simp [TorusCurves.dir, Real.pi_ne_zero] at h0 h1
  transverse c c' hc i j s t _ := by
    rw [velocity_curves, velocity_curves]
    refine TorusCurves.linearIndependent_pair ?_
    fin_cases c <;> fin_cases c' <;>
      first
      | exact absurd rfl hc
      | simp [TorusCurves.dir, Real.pi_ne_zero]
  noTriple := TorusCurves.disjoint_curves _ π fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ).re) h
    simp at h'
    norm_num at h'
  heegaard c := isDiagramOfSums_of_eq frontier_model_zero (TorusCurves.exists_heegaard _ π c)

/-- The trisection diagram of the slopes `0`, `∞`, `1` on the torus. -/
def diagram : Diagram :=
  .ofCurves { carrier := FlatTorus 2, orientation := FlatTorus.orientation 2 }
    areDiagramCurves_curves

/-- The same curves on the torus with the opposite orientation. -/
def mirror : Diagram :=
  .ofCurves { carrier := FlatTorus 2, orientation := -FlatTorus.orientation 2 }
    areDiagramCurves_curves

/-- Two of the curves cross with the sign of the determinant of their directions. -/
theorem isCrossing_curves {c c' : Fin 3} {i j : Fin 1} {s t : ℝ} {ε : ℤˣ}
    (he : curves c i (Circle.exp s) = curves c' j (Circle.exp t))
    (hd : 0 < ((ε : ℤ) : ℝ) * ((TorusCurves.dir c).1 * (TorusCurves.dir c').2 -
      (TorusCurves.dir c).2 * (TorusCurves.dir c').1)) :
    IsCrossing (FlatTorus.orientation 2) (curves c i) (curves c' j) s t ε := by
  refine ⟨he, fun e hor => TorusCurves.det_pos hor ?_⟩
  rw [velocity_curves, velocity_curves]
  have h2 : 0 < (2 * π)⁻¹ * (2 * π)⁻¹ := by positivity
  calc (0 : ℝ) < _ := mul_pos h2 hd
    _ = _ := by simp; ring

/-- The datum of the diagram. -/
theorem isCode_code : IsCode diagram TorusCurves.code := by
  have hp := Real.pi_pos
  refine ⟨Sum.elim (fun _ => 0) fun _ => π, Sum.elim (fun _ => 0) fun _ => π,
    Sum.elim (fun _ => 0) fun _ => π, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) <;> simp [Real.pi_nonneg, hp]
  · rintro (x | x) <;> simp [Real.pi_nonneg, hp]
  · rintro (x | x) <;> simp [Real.pi_nonneg, hp]
  · intro i; simp [TorusCurves.code, hp]
  · intro i; simp [TorusCurves.code, hp]
  · intro i; simp [TorusCurves.code, hp]
  · refine ⟨fun i j x _ _ => isCrossing_curves (i := i) (j := j) ?_ ?_,
      fun i j s hs t ht h => ?_⟩
    · exact (TorusCurves.curves_eq_iff _ _ _ _ _ _).1.2 ⟨by simp, by simp⟩
    · simp [TorusCurves.code, TorusCurves.dir]
    · obtain ⟨h1, h2⟩ := (TorusCurves.angle_eq_of_curves_eq _ (i := i) (j := j) hs ht).1.1 h
      exact ⟨(0 : Fin 1), List.mem_cons_self, List.mem_cons_self, h1.symm, h2.symm⟩
  · refine ⟨fun i j x _ _ => isCrossing_curves (i := i) (j := j) ?_ ?_,
      fun i j s hs t ht h => ?_⟩
    · exact (TorusCurves.curves_eq_iff _ _ _ _ _ _).2.1.2 ⟨by simp, by simp⟩
    · simp [TorusCurves.code, TorusCurves.dir]
    · obtain ⟨h1, h2⟩ := (TorusCurves.angle_eq_of_curves_eq _ (i := i) (j := j) hs ht).2.1.1 h
      exact ⟨(0 : Fin 1), List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self,
        h1.symm, h2.symm⟩
  · refine ⟨fun i j x _ _ => isCrossing_curves (i := i) (j := j) ?_ ?_,
      fun i j s hs t ht h => ?_⟩
    · exact (TorusCurves.curves_eq_iff _ _ _ _ _ _).2.2.2
        ⟨by simp [TorusCurves.exp_pi_inv], by simp [TorusCurves.exp_pi_inv]⟩
    · simp [TorusCurves.code, TorusCurves.dir]
    · obtain ⟨h1, h2⟩ := (TorusCurves.angle_eq_of_curves_eq _ (i := i) (j := j) hs ht).2.2.1 h
      exact ⟨(0 : Fin 1), List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ List.mem_cons_self, h1.symm, h2.symm⟩

end Trisection.TorusDiagram
