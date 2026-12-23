import Canon.Other.Proofs.Lemmas.Complexity.CrossingVerifier
import Canon.Other.Proofs.Lemmas.Complexity.FaceListProgram
import Canon.Other.Proofs.Lemmas.Complexity.LayoutProgram.Greedy
import Canon.Other.Proofs.Lemmas.Complexity.RunTubeProgram

/-!
# From the code of a knot diagram to the faces of an exterior

One algorithm turns the code of a diagram into the faces of the triangulated exterior of the tube
about the runs of its greedy layout, in polynomial time.

## Main results

* `Canon.Complexity.polyTimeComputableOn_faceList_layoutRuns`.
-/

namespace Canon.Complexity

/-- The runs of a string are within their bound. -/
theorem coordBound_runsIn_le (x : Word) : RunTube.coordBound (runsIn x) ≤ runsBound x := by
  have key : ∀ R : List RunTube.Run, (∀ r ∈ R, ∀ v, v = r.1 ∨ v = r.2 →
      v.1.natAbs ≤ runsBound x ∧ v.2.1.natAbs ≤ runsBound x ∧ v.2.2.natAbs ≤ runsBound x) →
      RunTube.coordBound R ≤ runsBound x := fun R => by
    induction R with
    | nil => simp [RunTube.coordBound]
    | cons r R ih =>
      intro h
      have h₁ := h r List.mem_cons_self r.1 (.inl rfl)
      have h₂ := h r List.mem_cons_self r.2 (.inr rfl)
      have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp only [RunTube.coordBound, List.foldr_cons] at this ⊢
      omega
  exact key _ fun r hr v hv => natAbs_runsIn_le hr hv

/-- **The faces of the exterior of the runs of a diagram are computed in polynomial time.** -/
theorem polyTimeComputableOn_faceList_layoutRuns (P : UnorientedDiagram → Prop) :
    PolyTimeComputableOn (fun D : {D : UnorientedDiagram // P D} => D.1.code) faceListCode
      fun D => RunTube.faceList D.1.layoutRuns := by
  have h := ((isPolyTimeFun_runsIn.runTubeFaceList isPolyTimeFun_runsBound
    coordBound_runsIn_le)).polyTimeComputableOn_faceListCode
    fun D : {D : UnorientedDiagram // P D} => Word.mk D.1.code
  simpa only [runsIn_code, code_word] using h

end Canon.Complexity
