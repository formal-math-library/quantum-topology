/-
Renumbering and reversing the bands over a marked diagram.
-/
import Canon.Lemmas.Diagram.MarkedShadow.Reorient

/-!
# Renumbering and reversing the bands over a marked diagram

The bands of a family which realises a marked diagram, or is framed over it, follow the diagram
when its components are renumbered and some of them are reversed: the band over a reversed
component is run through backwards.  (For a family which realises the diagram this is
`Diagram.MarkedDiagram.IsRealizationBand.reorient_reindex`.)

* `Diagram.MarkedDiagram.BandCarries.comp_equiv_flipParam`,
  `Diagram.MarkedDiagram.framedOver_reorient_reindex`: a diffeotopy which carries a family of
  bands carries the renumbered and reversed family, and the renumbered and reversed bands of a
  family framed over a diagram are framed over the renumbered and reversed diagram.
-/

open scoped Manifold ContDiff Topology

namespace Diagram

namespace MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n n' : ℕ}

/-- Carrying is compatible with renumbering the bands and running some of them backwards: the
same diffeotopy carries the renumbered and reversed family, because the strips are mapped onto
the strips. -/
theorem BandCarries.comp_equiv_flipParam {g g' : Fin n' → ℝ × ℝ → M} (h : BandCarries I g g')
    (e : Fin n ≃ Fin n') (ε : Fin n → Bool) :
    BandCarries I (fun i q => g (e i) (PlaneDiagram.flipParam (ε i) q.1, q.2))
      fun i q => g' (e i) (PlaneDiagram.flipParam (ε i) q.1, q.2) := by
  obtain ⟨Φ, h1, h0, hK, hA⟩ := h
  exact ⟨Φ, h1, h0, hK, fun a ha =>
    hA (e a.1, PlaneDiagram.flipParam (ε a.1) a.2.1, a.2.2) ha⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A band run through backwards closes up after one turn exactly if the band does. -/
theorem forall_flipParam_add_two_pi_iff (f : ℝ × ℝ → M) (c : Bool) :
    (∀ s u, f (PlaneDiagram.flipParam c (s + 2 * Real.pi), u) =
        f (PlaneDiagram.flipParam c s, u)) ↔
      ∀ s u, f (s + 2 * Real.pi, u) = f (s, u) := by
  cases c
  · exact Iff.rfl
  · refine ⟨fun h s u => ?_, fun h s u => ?_⟩
    · have h1 := h (-(s + 2 * Real.pi)) u
      simp only [PlaneDiagram.flipParam, cond_true] at h1
      rw [neg_add, neg_neg, add_neg_cancel_right] at h1
      exact h1.symm
    · have h1 := h (-(s + 2 * Real.pi)) u
      rw [neg_add, neg_add_cancel_right] at h1
      simp only [PlaneDiagram.flipParam, cond_true]
      rw [neg_add]
      exact h1.symm

variable [T2Space M] [IsManifold I ∞ M]

/-- Renumbering and reversing a family of bands framed over a diagram: the renumbered bands,
those over the reversed components run through backwards, are framed over the renumbered
diagram with these components reversed. -/
theorem framedOver_reorient_reindex (o : Manifold.Orientation I M) {p : M → F}
    {D : MarkedDiagram J F n'} {g : Fin n' → ℝ × ℝ → M} (hg : FramedOver D o p g)
    (e : Fin n ≃ Fin n') (ε : Fin n → Bool) :
    FramedOver ((D.reindex e).reorient ε) o p
      fun i q => g (e i) (PlaneDiagram.flipParam (ε i) q.1, q.2) := by
  obtain ⟨hg1, b, hb, hcore, htype⟩ := hg
  exact ⟨(hg1.comp_equiv e).flipParam ε,
    fun i q => b (e i) (PlaneDiagram.flipParam (ε i) q.1, q.2),
    hb.reorient_reindex e ε, fun i s => hcore (e i) _, fun i =>
      (forall_flipParam_add_two_pi_iff (g (e i)) (ε i)).trans ((htype (e i)).trans
        (forall_flipParam_add_two_pi_iff (b (e i)) (ε i)).symm)⟩

end MarkedDiagram

end Diagram
