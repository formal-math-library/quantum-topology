import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CrossinglessPair
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.StripChain

/-!
# Descending arcs have simple brackets

The code of descending arcs over a disc is joined by moves to a crossingless code with strips of
one crossing each attached, so the homogeneous self-maps of degree zero of its bracket are up to
homotopy a copy of the integers: it is Kh-simple (Bar-Natan, Lemmas 8.6 to 8.9).

## Main results

* `Canon.Link.DescendingArcs.hasGenerator`.
-/

noncomputable section

namespace Canon.Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m k : ℕ}

open VirtualTangleDiagram in
/-- **Descending arcs are Kh-simple.** The code of descending arcs over a disc has a generator of
characteristic zero to itself. -/
theorem hasGenerator (A : L.DescendingArcs c r m) (hL : L.IsGeneric) {T : VirtualTangleDiagram k}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {e : Fin k → PictureEnd} {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsTangleIn c r T point ends e circle) : T.HasGenerator T 0 := by
  obtain ⟨D₀, D, Bs, hD₀, hc₀, hf₀, hBs, hchain, hmoves⟩ :=
    A.exists_crossingless_presentation hL hT
  have : IsEmpty (Fin D₀.numCrossings) := hc₀ ▸ Fin.isEmpty'
  have key := hasGenerator_of_matching_eq hD₀ hD₀ rfl
  rw [hf₀] at key
  exact ((show D₀.HasGenerator D₀ 0 by simpa using key).stripChain hBs hchain hchain).moveEquiv
    (.symm _ _ hmoves) (.symm _ _ hmoves)

end Canon.Link.DescendingArcs

end
