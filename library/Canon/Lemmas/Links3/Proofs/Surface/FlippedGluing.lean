/-
The gluing data after the exchange of a diagonal and diagonal exchanges of ideal triangulations.
-/
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Flip

/-!
# Gluing data after the exchange of a diagonal

`Canon.TriangleGluing.flipAt` describes the exchange of a diagonal of a square by a permutation of
the sides of its two triangles.  It is the gluing data of a triangulation obtained by the diagonal
exchange `Surface.IdealTriangulation.IsDiagonalExchange`, up to the names of the two triangles.

## Main results

* `Published3.Links.FlippedGluing.exists_isDiagonalExchange_iff`
-/

open Surface Surface.DiagonalExchange

namespace Published3.Links.FlippedGluing

variable {S F E : Type*} [TopologicalSpace S] [DecidableEq F]

/-- The labelling of the sides after a diagonal exchange is that of the exchanged gluing data with
the two faces of the square interchanged. -/
theorem flipSide_eq_flipAt_side (G : Canon.TriangleGluing E F) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (hs : G.side f₁ k₁ = G.side f₂ k₂) (f : F) (k : Fin 3) :
    flipSide G.side f₁ k₁ f₂ k₂ f k = (G.flipAt (f₁, k₁) (f₂, k₂)).side (swapFace f₁ f₂ f)
      (swapIdx f₁ k₁ f₂ k₂ f k) := by
  have e0 : ∀ k l : Fin 3, k - k + l = l := by decide
  have e1 : ∀ k l : Fin 3, k + 1 - k + l = l + 1 := by decide
  have e2 : ∀ k l : Fin 3, k + 2 - k + l = l + 1 + 1 := by decide
  have e3 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  obtain ⟨va, vb, v1, v2, w1, w2⟩ :=
    Canon.TriangleGluing.flipPerm_values (a := (f₁, k₁)) (b := (f₂, k₂)) hf
  simp only [Canon.TriangleGluing.nextSide] at v1 v2 w1 w2
  have hside : ∀ {x y : F × Fin 3}, Canon.TriangleGluing.flipPerm (f₁, k₁) (f₂, k₂) x = y →
      (G.flipAt (f₁, k₁) (f₂, k₂)).side x.1 x.2 = G.side y.1 y.2 := fun h => by
    rw [Canon.TriangleGluing.flipAt_side, h]
  unfold swapFace swapIdx
  by_cases h₁ : f = f₁
  · subst h₁
    rw [if_pos rfl, if_pos rfl]
    rcases fin_three_cases k₁ k with rfl | rfl | rfl
    · rw [e0, flipSide_fst _ _ _ _ _ hf, hside vb, hs]
    · rw [e1, flipSide_fst_add_one _ _ _ _ _ hf, hside w1, e3]
    · rw [e2, flipSide_fst_add_two _ _ _ _ _ hf, hside w2]
  by_cases h₂ : f = f₂
  · subst h₂
    rw [if_neg h₁, if_pos rfl, if_neg h₁, if_pos rfl]
    rcases fin_three_cases k₂ k with rfl | rfl | rfl
    · rw [e0, flipSide_snd _ _ _ _ _ hf, hside va, hs]
    · rw [e1, flipSide_snd_add_one _ _ _ _ _ hf, hside v1, e3]
    · rw [e2, flipSide_snd_add_two _ _ _ _ _ hf, hside v2]
  · rw [if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂, flipSide_of_ne _ _ _ _ _ h₁ h₂,
      hside (Canon.TriangleGluing.flipPerm_of_ne (d := (f, k)) h₁ h₂)]

/-- **Exchanges of a diagonal.**  Let `G` be the gluing data of an ideal triangulation `T`, and let
the side `k₁` of the face `f₁` and the side `k₂` of another face `f₂` lie on one edge.  The
triangulations obtained from `T` by the diagonal exchange in the square of these faces exist, and
the edge on each of their sides is given by the exchanged gluing data `G.flipAt`, with the faces
`f₁` and `f₂` interchanged in such a way that the new diagonal is the side `k₁` of `f₁` and the
side `k₂` of `f₂`. -/
theorem exists_isDiagonalExchange_iff (T : IdealTriangulation S F E)
    (G : Canon.TriangleGluing E F) (hG : G.side = T.side) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (hs : T.side f₁ k₁ = T.side f₂ k₂) (s : F → Fin 3 → E) :
    (∃ T', T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ ∧ T'.side = s) ↔
      ∀ f k, s f k = (G.flipAt (f₁, k₁) (f₂, k₂)).side (swapFace f₁ f₂ f)
        (swapIdx f₁ k₁ f₂ k₂ f k) := by
  have key := flipSide_eq_flipAt_side G hf (hG ▸ hs)
  rw [hG] at key
  constructor
  · rintro ⟨T', ⟨-, -, h, -⟩, rfl⟩ f k
    rw [h, key]
  · intro h
    refine ⟨_, T.isDiagonalExchange_diagonalExchange hf hs, ?_⟩
    funext f k
    exact (key f k).trans (h f k).symm

end Published3.Links.FlippedGluing
