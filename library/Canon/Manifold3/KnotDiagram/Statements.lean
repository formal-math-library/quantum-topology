/-
The theorem of Sarkar and Wang on the existence of nice Heegaard diagrams.
-/
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Manifold3.HeegaardMove
import Canon.Manifold3.KnotDiagram
import Canon.Manifold.Orientation

/-!
# Existence of nice Heegaard diagrams: statement

* `Manifold3.exists_isNiceDiagram`: a closed connected oriented three-manifold has a pointed
  Heegaard diagram that is nice and admissible; every pointed Heegaard diagram becomes nice after
  finitely many isotopies and handleslides, which move only the upper circles and keep the
  diagram admissible when it is admissible; and every null-homologous knot has a compatible
  nice Heegaard diagram.
-/

open Set

open scoped Manifold ContDiff

namespace Manifold3

/-- **Existence of nice Heegaard diagrams** (Sarkar–Wang).  Let `M` be a closed, connected,
oriented 3-manifold.

* `M` has a pointed Heegaard diagram which is nice and admissible.
* Every pointed Heegaard diagram of `M` is turned into a nice pointed Heegaard diagram, on the
  same Heegaard splitting and with the same basepoints, by finitely many isotopies and
  handleslides: there is a finite sequence of diagrams that starts with the given one and ends
  with a nice one, in which every diagram is obtained from the one before by one isotopy or
  one handleslide.  If the given diagram is admissible, there is such a sequence in which all
  diagrams have the lower circles of the given one, so that only upper circles move, and which
  ends with a diagram that is admissible and nice.
* For every null-homologous knot `K` in `M` there is a Heegaard diagram compatible with `K`
  which is nice: every region that contains no basepoint of either kind is a bigon or a square.

The Heegaard surface and the basepoints are the same along the sequence of moves, so that no
stabilisation occurs.

Catalogue: qt-thm-existence-of-nice-heegaard-diagrams

First proved or stated (we believe): Sarkar–Wang (2006), An algorithm for computing some Heegaard Floer homologies.
See more: manolescu-ozsvath-sarkar-combinatorial p.7

Convention: diagrams are given with attaching circles on a Heegaard splitting, and compatibility with a knot through its arcs in the two handlebodies, not through a Morse function; the algorithm is stated as the finite sequence of isotopies and handleslides that it produces. -/
theorem exists_isNiceDiagram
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
        IsKnotDiagram g k H₁ H₂ α β w z K ∧ IsNiceDiagram (H₁ ∩ H₂) α β (range w ∪ range z) :=
  sorry

end Manifold3
