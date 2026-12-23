/-
The local system of the snake matrices along a homeomorphism.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.SnakeSystem
import Canon.Lemmas.QuantumTrace.SLn.Representation.Transfer

/-!
# Transfer of the local system of the snake matrices

A homeomorphism carries a triangulation and the numbers at its small vertices along, and pulls the
local system of the snake matrices back.

## Main result

* `Skein.SnakePaths.IsSnakeSystem.comap`
-/

open CategoryTheory Surface
open scoped MatrixGroups

noncomputable section

namespace Skein.SnakePaths

/-- The local system of the snake matrices on the image of a triangulated surface, pulled back along
the homeomorphism, is that of the surface. -/
theorem IsSnakeSystem.comap {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {F E : Type*}
    {lam : IdealTriangulation S F E} (h : S ≃ₜ S') {A : Type*} [CommRing A] {n : ℕ}
    {x : lam.smallVertices n → Aˣ} {x' : (lam.congr h).smallVertices n → Aˣ}
    (hx : ∀ f b, x' ((lam.congr h).smallVertex f b) = x (lam.smallVertex f b))
    {ρ : FundamentalGroupoid S' ⥤ SingleObj SL(n, A)} {N : F × Fin 3 → SL(n, A)}
    (H : IsSnakeSystem x' ρ N) :
    IsSnakeSystem x (FundamentalGroupoid.map (h : C(S, S')) ⋙ ρ) N := by
  have hc : (lam.congr h).coordinateAt x' = lam.coordinateAt x := by
    funext f c
    simp only [IdealTriangulation.coordinateAt, hx]
  have h1 : ∀ q, crossingSL x' q = crossingSL x q := fun q => Subtype.ext (by
    simp only [crossingSL, IdealTriangulation.crossingMatrix, hc])
  have h2 : ∀ f a left, turnSL x' f a left = turnSL x f a left := fun f a left => Subtype.ext (by
    simp only [turnSL, IdealTriangulation.turnMatrix, hc])
  refine ⟨fun {f a left q} hq => ?_, fun hq => ?_⟩
  · rw [← h1, ← h2]
    exact H.turn hq
  · rw [← h1]
    exact H.uTurn hq

end Skein.SnakePaths
