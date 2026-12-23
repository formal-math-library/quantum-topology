/-
`*`-functors from triangulations to temperate distributions.
-/
import Canon.Lemmas.Analysis.TemperateDistribution.Composite
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Gluing
import Canon.QuantumTeichmuller.TeichmullerTQFT

/-!
# Teichmüller TQFTs as functors of categroids

A leveled shaped triangulation whose boundary faces are split into those in `n` and those in `m` is
a morphism from `n` to `m` in the cobordism categroid of Andersen and Kashaev.  Morphisms are
composed by gluing them, the levels adding, if the result is admissible.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluingAlong`: gluing along given pairs of faces.
* `QuantumTeichmuller.IsStarFunctor`: `*`-functors to the categroid of temperate distributions with
  the value `F_ℏ` on one tetrahedron.
-/

noncomputable section

open TemperateDistribution
open scoped SchwartzMap

namespace QuantumTeichmuller

open OrderedTriangulation

/-- The shaped triangulation `β` is glued from `α` **along** the pairs of boundary faces `p i` and
`q i`; its boundary face `r j` is the boundary face `s j` of `α`. -/
def OrderedTriangulation.Shape.IsGluingAlong {X Y : OrderedTriangulation} (α : X.Shape)
    (β : Y.Shape) {m k : Type} (p q : m → X.BoundaryFace) (r : k ≃ Y.BoundaryFace)
    (s : k → X.BoundaryFace) : Prop :=
  ∃ (e : X.Tet ≃ Y.Tet) (h : α.IsGluing β e),
    (∀ i, h.mate (p i).1 = (q i).1) ∧ ∀ j, h.boundaryFace (r j) = s j

/-- The assignment `G` of temperate distributions to leveled shaped triangulations is a
**`*`-functor** from the categroid of admissible leveled shaped triangulations to that of temperate
distributions, with the value `F_ℏ` on one tetrahedron.  A triangulation is a morphism from `n` to
`m` for every way to name its boundary faces by `n ⊔ m`. -/
structure IsStarFunctor (b : ℂ)
    (G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ) : Prop where
  /-- One tetrahedron has the value `F_ℏ`. -/
  apply_tetrahedron (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ) :
    Fintype.card X.Tet = 1 → (∀ s, X.partner s = s) →
    ∀ φ, G X α ℓ φ = leveledPartitionFunction b α ℓ φ
  /-- Based gauge equivalent leveled shapes are the same morphism. -/
  eq_of_isBasedGaugeEquivalent (X : OrderedTriangulation) (α β : X.Shape) (ℓ ℓ' : ℝ) :
    X.IsAdmissible → α.IsBasedGaugeEquivalent β ℓ ℓ' → G X β ℓ' = G X α ℓ
  /-- Isomorphic leveled shaped triangulations are the same morphism. -/
  reindex_of_isIsomorphism (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ : ℝ)
    (e : X.Tet ≃ Y.Tet) (B : X.BoundaryFace ≃ Y.BoundaryFace) :
    X.IsAdmissible → Y.IsAdmissible → α.IsIsomorphism β e B → reindex B (G Y β ℓ) = G X α ℓ
  /-- Triangulations related by leveled 3-2 moves are the same morphism. -/
  reindex_of_isThreeTwoMove (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ ℓ' : ℝ)
    (B : X.BoundaryFace ≃ Y.BoundaryFace) :
    X.IsAdmissible → Y.IsAdmissible → α.IsThreeTwoMove β ℓ ℓ' B → reindex B (G Y β ℓ') = G X α ℓ
  /-- The composite of a morphism from `n` to `m` with one from `m` to `l`, glued from the two along
  the faces in `m`, goes to the composite of distributions. -/
  isComposite {n m l : Type} [Fintype n] [Fintype m] [Fintype l] (X₁ X₂ Y : OrderedTriangulation)
    (α₁ : X₁.Shape) (α₂ : X₂.Shape) (β : Y.Shape) (ℓ₁ ℓ₂ : ℝ) (E₁ : n ⊕ m ≃ X₁.BoundaryFace)
    (E₂ : m ⊕ l ≃ X₂.BoundaryFace) (E : n ⊕ l ≃ Y.BoundaryFace) :
    X₁.IsAdmissible → X₂.IsAdmissible → Y.IsAdmissible →
    (α₁.disjointUnion α₂).IsGluingAlong β
      (fun i => boundaryFaceSum X₁ X₂ (.inl (E₁ (.inr i))))
      (fun i => boundaryFaceSum X₁ X₂ (.inr (E₂ (.inl i)))) E
      (fun j => boundaryFaceSum X₁ X₂ (Sum.map (fun i => E₁ (.inl i)) (fun i => E₂ (.inr i)) j)) →
    IsComposite (reindex E₁ (G X₁ α₁ ℓ₁)) (reindex E₂ (G X₂ α₂ ℓ₂)) (reindex E (G Y β (ℓ₁ + ℓ₂)))
  /-- Identities go to identities: the composite of a morphism from `n` to `m ⊔ m` with the identity
  of `m`, read as a morphism from `m ⊔ m` to the empty set, identifies the two copies of `m`. -/
  isComposite_identity {n m : Type} [Fintype n] [Fintype m] (X Y : OrderedTriangulation)
    (α : X.Shape) (β : Y.Shape) (ℓ : ℝ) (E₁ : n ⊕ m ⊕ m ≃ X.BoundaryFace)
    (E : n ≃ Y.BoundaryFace) : X.IsAdmissible → Y.IsAdmissible →
    α.IsGluingAlong β (fun i => E₁ (.inr (.inl i))) (fun i => E₁ (.inr (.inr i))) E
      (fun j => E₁ (.inl j)) →
    IsComposite (reindex E₁ (G X α ℓ)) (reindex (Equiv.sumEmpty (m ⊕ m) Empty) (identity m))
      (reindex ((Equiv.sumEmpty n Empty).trans E) (G Y β ℓ))
  /-- The opposite orientation, a morphism from `m` to `n`, goes to the adjoint. -/
  isAdjoint {n m : Type} [Fintype n] [Fintype m] (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ)
    (E : n ⊕ m ≃ X.BoundaryFace) (E' : m ⊕ n ≃ X.reverse.BoundaryFace) : X.IsAdmissible →
    (∀ i, (E' i).1 = (E i.swap).1) →
    IsAdjoint (reindex E (G X α ℓ)) (reindex E' (G X.reverse α.reverse (-ℓ)))

end QuantumTeichmuller

end
