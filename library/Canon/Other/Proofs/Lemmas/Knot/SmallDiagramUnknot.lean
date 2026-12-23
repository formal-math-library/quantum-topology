import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents

/-!
# Knot diagrams with at most one crossing are diagrams of the unknot

With one crossing a traversal may begin on the lower branch, so the diagram is ascending.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

open SkeinState

/-- A code with at most one crossing is ascending along some traversal. -/
theorem exists_isAscending_of_numCrossings_le_one {D : LinkDiagram} (h : D.numCrossings ≤ 1) :
    ∃ ts, IsTraversal D.visitPerm ts ∧ IsAscending Finset.univ D.upperVisit ts.flatten := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · refine ⟨[], ⟨by simp, by simp, fun v => ?_⟩, List.Pairwise.nil⟩
    exact (h0 ▸ v.1 : Fin 0).elim0
  · let c : Fin D.numCrossings := ⟨0, by omega⟩
    have hc : ∀ d, d = c := fun d => Fin.ext (show (d : ℕ) = 0 by omega)
    let lo : Fin D.numCrossings × Bool := (c, !D.upperVisit c)
    let up : Fin D.numCrossings × Bool := (c, D.upperVisit c)
    have hne : lo ≠ up := fun e => by simpa [lo, up] using congrArg Prod.snd e
    have hall : ∀ v, v = lo ∨ v = up := by
      rintro ⟨d, b⟩
      rw [hc d]
      cases b <;> cases hu : D.upperVisit c <;> simp [lo, up, hu]
    have hasc : IsAscending Finset.univ D.upperVisit [lo, up] :=
      List.pairwise_cons.2 ⟨fun v hv _ _ => by
        obtain rfl : v = up := by simpa using hv
        rfl, List.pairwise_singleton _ _⟩
    by_cases hσ : D.visitPerm lo = lo
    · have hup : D.visitPerm up = up := (hall _).resolve_left fun e =>
        hne (D.visitPerm.injective (hσ.trans e.symm))
      refine ⟨[[lo], [up]], ⟨?_, by simp [hne], fun v => by simpa using hall v⟩, by simpa using hasc⟩
      intro b hb
      rcases List.mem_pair.1 hb with rfl | rfl
      · exact ⟨by simp, lo, rfl, hσ⟩
      · exact ⟨by simp, up, rfl, hup⟩
    · have hlo : D.visitPerm lo = up := (hall _).resolve_left hσ
      have hup : D.visitPerm up = lo := (hall _).resolve_right fun e =>
        hne (D.visitPerm.injective (hlo.trans e.symm))
      refine ⟨[[lo, up]], ⟨?_, by simp [hne], fun v => by simpa using hall v⟩, by simpa using hasc⟩
      intro b hb
      obtain rfl : b = [lo, up] := by simpa using hb
      exact ⟨by simp, lo, rfl, hlo.symm, (congrArg D.visitPerm hlo).trans hup⟩

end LinkDiagram

namespace UnorientedDiagram

/-- A knot diagram with at most one crossing represents the unknot only. -/
theorem Represents.isUnknot_of_numCrossings_le_one {D : UnorientedDiagram} {L : Link}
    (hD : D.Represents L) (hK : D.IsKnotDiagram) (h : D.numCrossings ≤ 1) : L.IsUnknot := by
  have hn : L.numComponents = 1 := hD.numComponents_eq.symm.trans hK
  obtain ⟨E, hE, r, L', hiso, hproj⟩ := hD
  obtain ⟨ts, hts, hasc⟩ :=
    LinkDiagram.exists_isAscending_of_numCrossings_le_one (D := E) (hE.numCrossings_eq ▸ h)
  have hu : L'.IsIsotopicUnoriented (Link.unlink L'.numComponents) :=
    hproj.isUnlink_of_isAscending hts hasc
  have h' : L'.numComponents = 1 := hiso.numComponents_eq.symm.trans hn
  rw [h'] at hu
  exact Link.IsIsotopicUnoriented.trans ⟨r, hiso⟩ hu

end UnorientedDiagram

end Canon

end
