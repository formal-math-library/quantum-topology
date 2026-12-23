import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TorusTorsion

/-!
# Closed sets of graded faces

A set of graded faces closed under facets and its complement are convex.

## Main results

* `Canon.BasedChainComplex.convex_of_closed`
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {F : Type*} [Field F]

omit [Fintype σ] in
/-- A closed set of faces and its complement are convex. -/
theorem convex_of_closed {R : Type*} [CommRing R] {a : σ → σ → R} {p : σ → Prop}
    (hp : ∀ r s, p s → a r s ≠ 0 → p r) :
    (∀ r t s, p r → p s → a r t ≠ 0 → a t s ≠ 0 → p t) ∧
      ∀ r t s, ¬p r → ¬p s → a r t ≠ 0 → a t s ≠ 0 → ¬p t :=
  ⟨fun _ t s _ hs _ h => hp t s hs h, fun r t _ hr _ h _ ht => hr (hp r t ht h)⟩

theorem ofFaces_congr {R : Type*} [CommRing R] {a b : σ → σ → R} (ha : IsSquareZero deg a)
    (hb : IsSquareZero deg b) (h : a = b) : ofFaces deg a ha = ofFaces deg b hb := by
  subst h
  rfl

end Canon.BasedChainComplex
