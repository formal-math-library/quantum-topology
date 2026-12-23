import Canon.Lemmas.NormalSurfaces.Knottedness.StartTable
import Canon.NormalSurfaces.Knottedness.Proofs.TubeProgram

/-!
# The first stage of the exterior of a diagram as a program

The first certificate vector orients the tetrahedra of the exterior of the tube about the runs
of a diagram; the table of the first stage of coherently oriented ones is computed from the code
of the diagram in polynomial time.

## Main definitions

* `Knottedness.startProgram`.

## Main results

* `Knottedness.startProgram_eq_some_iff`, `Knottedness.polyTime_startProgram`.
* `Knottedness.exists_length_tubeTetrahedra_le`: polynomially many tetrahedra.
-/

namespace NormalSurfaces.Knottedness

open Complexity Complexity.PCode
open Canon.Complexity (Word runsIn)

/-- The first stage from the code of a diagram and the orientations of its tetrahedra. -/
def startProgram (x : List Bool) (v : List ℕ) : Option DartTable :=
  StageList.orientedStart (Canon.RunTube.tetrahedra (runsIn ⟨x⟩)) v

/-- The start is the first stage of the oriented tetrahedra of the exterior. -/
theorem startProgram_eq_some_iff {x : List Bool} {v : List ℕ} {t : DartTable} :
    startProgram x v = some t ↔
      ∃ h : IsStageData (StageList.vertices
        (StageList.oriented (Canon.RunTube.tetrahedra (runsIn ⟨x⟩)) v)), h.start.table = t :=
  StageList.orientedStart_eq_some_iff

/-- **The start is computed in polynomial time.** -/
theorem polyTime_startProgram :
    PolyTime fun p : List Bool × List ℕ => startProgram p.1 p.2 :=
  StageList.polyTime_orientedStart
    (t := fun p : List Bool × List ℕ => Canon.RunTube.tetrahedra (runsIn ⟨p.1⟩))
    (polyTime_tubeTetrahedra.comp PolyTime.fst') PolyTime.snd'

/-- The exterior has polynomially many tetrahedra in the length of the code. -/
theorem exists_length_tubeTetrahedra_le : ∃ p : Polynomial ℕ, ∀ x : List Bool,
    (Canon.RunTube.tetrahedra (runsIn ⟨x⟩)).length ≤ p.eval x.length := by
  obtain ⟨q, hq⟩ := polyTime_tubeTetrahedra.size_le
  have hx : ∀ x : List Bool, size x ≤ 2 * x.length := fun x => by
    induction x with
    | nil => simp [size_nil]
    | cons a l ih =>
      rw [size_cons, List.length_cons]
      have : size a ≤ 1 := by cases a <;> decide
      omega
  refine ⟨q.comp (2 * Polynomial.X), fun x => (length_le_size _).trans ((hq x).trans ?_)⟩
  rw [Polynomial.eval_comp]
  exact Polynomial.eval_mono_nat q (by simpa using hx x)

end NormalSurfaces.Knottedness
