import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FrameCells
import Canon.Other.Proofs.Lemmas.Knot.Flyping.State

/-!
# A surface across the cells of a frame

A surface that spans the link of a frame drawn by cells is transverse to them when away from the
link its simplices meet theirs in general position. A trace says how it meets them along the
link: each boundary edge is cut by endpoints and letters in turn, at each of which one segment of
the common part leaves into the white, respectively black, face of that edge, and elsewhere none
does; the surface starts above at each over end.

## Main definitions

* `Canon.Flyping.FrameCells.IsTransverse`
* `Canon.Flyping.FrameCells.Trace`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]
  (S : FrameCells F E)

/-- A connected surface that spans the link and is in general position to the cells away from
it. -/
structure IsTransverse (T : Finset (Finset E)) : Prop where
  isEmbedded : IsEmbedded T id
  isSurface : IsSurface T
  isConnected : IsConnected T
  boundary_nonempty : (boundary T).Nonempty
  boundary_space : (⋃ e ∈ boundary T, convexHull ℝ (e : Set E)) = S.linkSet
  transversal : ∀ t ∈ T, ∀ τ ∈ S.triangles, ∀ a ⊆ t, ∀ f ⊆ τ, ∀ x ∈ openFace a,
    x ∈ openFace f → x ∉ S.linkSet →
    5 ≤ a.card + f.card ∧ affineSpan ℝ (↑(a ∪ f) : Set E) = ⊤

/-- The common part of a surface and the cells along the link, as marks: the places of endpoints
and letters on the chain of boundary vertices along each edge, and their segments. -/
structure Trace (T : Finset (Finset E)) (M : Marks F) where
  /-- The boundary vertices along an edge of the link, from its over end. -/
  rim : C × Bool → ℕ → E
  /-- The number of boundary edges along an edge of the link. -/
  rimLength : C × Bool → ℕ
  /-- The place of an endpoint in the chain of its edge. -/
  endPlace : M.Endpoint → ℕ
  /-- The place of a letter in the chain of its edge. -/
  letterPlace : M.Letter → ℕ
  band_eq : ∀ c, M.band c = false
  mem_boundary : ∀ e, e ∈ boundary T ↔ ∃ k, e ∈ chainEdges (rim k) (rimLength k)
  rim_zero : ∀ k, rim k 0 = S.link k 0
  rim_last : ∀ k, rim k (rimLength k) = S.link k (S.linkLength k)
  rim_injOn : ∀ k, Set.InjOn (rim k) (Set.Iic (rimLength k))
  rim_space : ∀ k, (⋃ e ∈ chainEdges (rim k) (rimLength k), convexHull ℝ (e : Set E)) =
    ⋃ e ∈ chainEdges (S.link k) (S.linkLength k), convexHull ℝ (e : Set E)
  endPlace_mem : ∀ p, endPlace p ∈ Set.Ioo 0 (rimLength p.1)
  letterPlace_mem : ∀ l, letterPlace l ∈ Set.Ioo 0 (rimLength l.1)
  endPlace_lt : ∀ e (i : Fin (M.numEnds e)) (j : Fin (M.numLetters e)), (i : ℕ) ≤ j →
    endPlace ⟨e, i⟩ < letterPlace ⟨e, j⟩
  letterPlace_lt : ∀ e (i : Fin (M.numEnds e)) (j : Fin (M.numLetters e)), (j : ℕ) < i →
    letterPlace ⟨e, j⟩ < endPlace ⟨e, i⟩
  end_ray : ∀ p : M.Endpoint, ∃ u : E,
    (∀ᶠ ε : ℝ in 𝓝[>] 0, rim p.1 (endPlace p) + ε • u ∉ S.linkSet ∧
      (∃ t ∈ T, rim p.1 (endPlace p) + ε • u ∈ convexHull ℝ (t : Set E)) ∧
      ∃ τ ∈ S.white (F.under p.1), rim p.1 (endPlace p) + ε • u ∈ convexHull ℝ (τ : Set E)) ∧
    ∀ᶠ y in 𝓝 (rim p.1 (endPlace p)), ∀ t ∈ T, y ∈ convexHull ℝ (t : Set E) → y ∈ S.space →
      y ∈ S.linkSet ∨ ∃ ε : ℝ, 0 < ε ∧ y = rim p.1 (endPlace p) + ε • u
  letter_ray : ∀ l : M.Letter, ∃ u : E,
    (∀ᶠ ε : ℝ in 𝓝[>] 0, rim l.1 (letterPlace l) + ε • u ∉ S.linkSet ∧
      (∃ t ∈ T, rim l.1 (letterPlace l) + ε • u ∈ convexHull ℝ (t : Set E)) ∧
      ∃ τ ∈ S.black l.1, rim l.1 (letterPlace l) + ε • u ∈ convexHull ℝ (τ : Set E)) ∧
    ∀ᶠ y in 𝓝 (rim l.1 (letterPlace l)), ∀ t ∈ T, y ∈ convexHull ℝ (t : Set E) → y ∈ S.space →
      y ∈ S.linkSet ∨ ∃ ε : ℝ, 0 < ε ∧ y = rim l.1 (letterPlace l) + ε • u
  plain : ∀ x ∈ S.linkSet, (∀ p, rim p.1 (endPlace p) ≠ x) →
    (∀ l, rim l.1 (letterPlace l) ≠ x) →
    ∀ᶠ y in 𝓝 x, ∀ t ∈ T, y ∈ convexHull ℝ (t : Set E) → y ∈ S.space → y ∈ S.linkSet
  parity_start : ∀ k, ∀ᶠ y in 𝓝 (rim k 0), ∀ t ∈ T, y ∈ convexHull ℝ (t : Set E) →
    y ∉ S.space → S.parity y = 0

end Canon.Flyping.FrameCells
