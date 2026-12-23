import Canon.Other.Proofs.Lemmas.Manifold.Stellar.EdgeMove

/-!
# Complexes built by attaching cones

`Canon.Stellar.Ball B S` says that `B` is built from cones, each new cone meeting the earlier part
in one half of its base; `S` is its boundary.
-/

open Set

namespace Canon.Stellar

variable {U : Type*} [DecidableEq U]

/-- `Ball B S`: the complex `B` with boundary `S` is a cone on `S`, or is obtained from such a pair
by attaching a cone whose base is the union of two balls with the same boundary, along the first
of the two. -/
inductive Ball : Set (Finset U) → Set (Finset U) → Prop
  | cone {u : U} {S : Set (Finset U)} (hS : IsComplex S) (hu : u ∉ verts S) :
      Ball (join (full {u}) S) S
  | glue {B₁ S₁ P P' Q : Set (Finset U)} {u : U} (h₁ : Ball B₁ S₁) (hP : Ball P Q)
      (hP' : Ball P' Q) (hu₁ : u ∉ verts B₁) (huP : u ∉ verts P) (huP' : u ∉ verts P')
      (hPP' : P ∩ P' = Q) (hmeet : B₁ ∩ join (full {u}) (P ∪ P') = P) (hPS : P ⊆ S₁)
      (hout : ∀ s ∈ S₁, s ∉ P → ∀ t ⊆ s, t ∈ P → t ∈ Q) :
      Ball (B₁ ∪ join (full {u}) (P ∪ P')) ({s ∈ S₁ | s ∉ P ∨ s ∈ Q} ∪ P')

namespace Ball

variable {B S : Set (Finset U)}

theorem isComplex (h : Ball B S) : IsComplex B := by
  induction h with
  | cone hS _ => exact isComplex_full.join hS
  | glue _ _ _ _ _ _ _ _ _ _ h₁ hP hP' => exact h₁.union (isComplex_full.join (hP.union hP'))

theorem boundary_subset (h : Ball B S) : S ⊆ B := by
  induction h with
  | cone _ _ => exact fun s hs => ⟨∅, Finset.empty_subset _, s, hs, Finset.empty_union s⟩
  | glue _ _ _ _ _ _ _ _ _ _ h₁ _ _ =>
    rintro s (⟨hs, -⟩ | hs)
    · exact Or.inl (h₁ hs)
    · exact Or.inr ⟨∅, Finset.empty_subset _, s, Or.inr hs, Finset.empty_union s⟩

theorem isComplex_boundary (h : Ball B S) : IsComplex S := by
  induction h with
  | cone hS _ => exact hS
  | @glue B₁ S₁ P P' Q u _ _ hP' _ _ _ _ _ _ hout h₁ hQ _ =>
    refine ⟨(h₁.finite.subset fun s hs => hs.1).union hP'.isComplex.finite,
      Or.inl ⟨h₁.empty_mem, Or.inr hQ.empty_mem⟩, fun {s t} hs hts => ?_⟩
    rcases hs with ⟨hs, hs'⟩ | hs
    · refine Or.inl ⟨h₁.mono hs hts, ?_⟩
      rcases hs' with hs' | hs'
      · exact or_iff_not_imp_left.2 fun ht => hout s hs hs' t hts (not_not.1 ht)
      · exact Or.inr (hQ.mono hs' hts)
    · exact Or.inr (hP'.isComplex.mono hs hts)

end Ball

end Canon.Stellar
