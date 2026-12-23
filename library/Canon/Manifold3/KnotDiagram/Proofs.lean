/-
Proof of the theorem of Sarkar and Wang on the existence of nice Heegaard diagrams.
-/
import Canon.Manifold3.KnotDiagram.Statements
import Canon.Bridge.Proofs.Heegaard.KnotExistence
import Canon.Bridge.Proofs.Heegaard.NiceExistence
import Canon.Bridge.Proofs.Heegaard.Pointed

/-!
# Existence of nice Heegaard diagrams: proof

## Main results

* `Manifold3.exists_isNiceDiagram_proved`.
-/

open Set

open scoped Manifold ContDiff

namespace Manifold3

/-- Existence of nice Heegaard diagrams.

Route: follows Sarkar and Wang. A diagram to start from, by Morse theory:
`Canon.Floer.Heegaard.exists_diagram_definesManifold`, and for a knot a flow through it,
`Canon.exists_heegaardFlow_carriesKnot`. A given diagram is first smoothed on its own surface
(`Bridge.exists_smooth_curveSystem`). The algorithm is
`Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_of_closed`: regions are made discs
(`Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_hasPolygonRegions_of_fingers`), and their
Lemma 4.1, the induction on distance and badness, is
`Canon.Floer.Heegaard.SquareMap.exists_reflTransGen_complexity_lt`. It is realised by moves of
the upper circles in `Bridge.exists_moves_isNiceDiagram`, and for a knot by changes of the flow in
`Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_isReadFromKnotFlow`. Departures: the
separate treatment of admissibility is replaced by
`Canon.Floer.Heegaard.PointedHeegaardDiagram.isAdmissible_of_isNice`, a nice diagram being always
admissible, so one sequence serves both statements about moves; the knot need not be
null-homologous. -/
theorem exists_isNiceDiagram_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    (∃ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M),
      IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsNiceDiagram (H₁ ∩ H₂) α β (range w) ∧
        IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w)) ∧
    (∀ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M),
      IsPointedHeegaardDiagram g k H₁ H₂ α β w →
        (∃ (n : ℕ)
            (d : Fin (n + 1) → (Fin (g + k - 1) → Circle → M) × (Fin (g + k - 1) → Circle → M)),
          d 0 = (α, β) ∧
            (∀ i : Fin n, IsDiagramIsotopy g k H₁ H₂ w (d i.castSucc) (d i.succ) ∨
              IsHandleslide g k H₁ H₂ w (d i.castSucc) (d i.succ)) ∧
            IsPointedHeegaardDiagram g k H₁ H₂ (d (Fin.last n)).1 (d (Fin.last n)).2 w ∧
            IsNiceDiagram (H₁ ∩ H₂) (d (Fin.last n)).1 (d (Fin.last n)).2 (range w)) ∧
        (IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) →
          ∃ (n : ℕ)
            (d : Fin (n + 1) → (Fin (g + k - 1) → Circle → M) × (Fin (g + k - 1) → Circle → M)),
            d 0 = (α, β) ∧
              (∀ i : Fin n, (d i.succ).1 = α ∧
                (IsDiagramIsotopy g k H₁ H₂ w (d i.castSucc) (d i.succ) ∨
                  IsHandleslide g k H₁ H₂ w (d i.castSucc) (d i.succ))) ∧
              IsPointedHeegaardDiagram g k H₁ H₂ (d (Fin.last n)).1 (d (Fin.last n)).2 w ∧
              IsNiceDiagram (H₁ ∩ H₂) (d (Fin.last n)).1 (d (Fin.last n)).2 (range w) ∧
              IsAdmissibleDiagram (H₁ ∩ H₂) (d (Fin.last n)).1 (d (Fin.last n)).2 (range w))) ∧
    ∀ K : Knot.Link (𝓡 3) M 1, K.IsNullHomologous →
      ∃ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w z : Fin k → M),
        IsKnotDiagram g k H₁ H₂ α β w z K ∧
          IsNiceDiagram (H₁ ∩ H₂) α β (range w ∪ range z) := by
  refine ⟨Bridge.exists_isPointedHeegaardDiagram_isNiceDiagram o, fun g k H₁ H₂ α β w h => ?_,
    fun K _ => Bridge.exists_isKnotDiagram_isNiceDiagram o K⟩
  obtain ⟨β', hchain, hpointed, hnice, hadm⟩ := Bridge.exists_upperMoves_isNiceDiagram h
  obtain ⟨n, d, hd0, hdl, hd⟩ := Bridge.exists_fin_chain hchain
  have hfst : ∀ i : Fin (n + 1), (d i).1 = α := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hd0]
    | succ i ih => exact (hd i).1.trans ih
  have hend : IsPointedHeegaardDiagram g k H₁ H₂ (d (Fin.last n)).1 (d (Fin.last n)).2 w ∧
      IsNiceDiagram (H₁ ∩ H₂) (d (Fin.last n)).1 (d (Fin.last n)).2 (range w) := by
    rw [hdl]
    exact ⟨hpointed, hnice⟩
  exact ⟨⟨n, d, hd0, fun i => (hd i).2, hend⟩, fun _ => ⟨n, d, hd0,
    fun i => ⟨hfst i.succ, (hd i).2⟩, hend.1, hend.2, by rw [hdl]; exact hadm⟩⟩

end Manifold3
