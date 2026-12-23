import Canon.Other.Proofs.KnotPolynomial.SeifertMatrix
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Connected
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Surface
import Canon.Other.Proofs.Lemmas.Knot.Seifert.MatrixExists

/-!
# Existence of Seifert surfaces and Seifert matrices

Every link with a component has a diagram in one piece, so by Seifert's algorithm it bounds a
Seifert surface, and so it has a Seifert matrix.

## Main results

* `Canon.Link.nonempty_seifertSurface`
* `Canon.Link.exists_isSeifertMatrix`
-/

noncomputable section

namespace Canon.Link

/-- Every link with a component bounds a Seifert surface. -/
theorem nonempty_seifertSurface (L : Link) (hL : 1 ≤ L.numComponents) :
    Nonempty (SeifertSurface L) := by
  obtain ⟨D, hD, -, hc⟩ := L.exists_represents_isConnected hL
  exact LinkDiagram.nonempty_seifertSurface hD hc

/-- Every link with a component has a Seifert matrix. -/
theorem exists_isSeifertMatrix (L : Link) (hL : 1 ≤ L.numComponents) :
    ∃ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℤ), L.IsSeifertMatrix S := by
  obtain ⟨F⟩ := L.nonempty_seifertSurface hL
  obtain ⟨n, S, hS⟩ := F.exists_isSeifertMatrix
  exact ⟨n, S, F, hS⟩

end Canon.Link

end
