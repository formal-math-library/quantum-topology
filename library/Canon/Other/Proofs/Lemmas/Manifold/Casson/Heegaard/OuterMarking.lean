import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface

/-!
# Markings whose other generators keep away from the thickened torus

A marking adapted to a thickened surface of genus one knows only its first two generators. It is
outer when all the others run along the diagonal towards the puncture, then round a loop of the
part of the Heegaard surface beyond the torus, and back. The twist about the boundary of the torus
moves such generators by conjugation only.

## Main definitions

* `Canon.CassonHeegaard.farTorus`: the torus at height `0` away from the puncture;
* `Canon.CassonHeegaard.IsOuterMarking`.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

/-- The points of the torus at height `0` outside the closed disc of radius `3 / 2` about the
puncture. -/
def farTorus : Set ((Circle × Circle) × ℝ) :=
  {p | p.2 = 0 ∧ ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 9 / 4 → (Circle.exp v.1, Circle.exp v.2) ≠ p.1}

/-- The diagonal at height `0` from `(-1, -1)` down to angle one. -/
def diagonalArc (t : unitInterval) : (Circle × Circle) × ℝ :=
  ((Circle.exp (Real.pi + t * (1 - Real.pi)), Circle.exp (Real.pi + t * (1 - Real.pi))), 0)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- All generators but the first two are conjugates by the diagonal of loops that miss the far
torus. -/
def IsOuterMarking {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M}
    (m : HeegaardMarking o g U V) (e : (Circle × Circle) × ℝ → M) : Prop :=
  ∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ j : Fin 2, ∃ (x : ↥(U ∩ V)) (w : Path m.base x) (c : Path x x),
    (∀ t, (w t : M) = e (diagonalArc t)) ∧ (∀ t, (c t : M) ∉ e '' farTorus) ∧
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((w.trans c).trans w.symm)) =
      ![m.a i, m.b i] j

end Canon.CassonHeegaard

end
