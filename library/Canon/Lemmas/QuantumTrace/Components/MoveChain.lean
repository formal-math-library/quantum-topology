import Canon.Lemmas.QuantumTrace.Components.Glue

/-!
# Sequences of diagonal exchanges and re-indexings of ideal triangulations

The coordinate changes of Hiatt are composed along finite sequences of ideal triangulations of
a surface in which each triangulation is obtained from the previous one by a diagonal exchange
in a square of two different faces, or by an isotopy and a re-indexing.  This file describes
such sequences by themselves, all the triangulations of a sequence being taken in a given
class, for instance the smooth ones: the quantum trace is only defined for smooth
triangulations.

It also prepares the reduction of such sequences to the connected components of the surface:
two ideal triangulations can be re-indexed so that their faces, and their edges, with the same
index lie in the same component.

## Main definitions

* `Surface.IdealTriangulation.IsMoveChain P T T'`: the ideal triangulations `T` and `T'` are
  joined by a sequence of diagonal exchanges and of isotopies and re-indexings between
  triangulations in the class `P`.
* `Surface.IdealTriangulation.SameParts T T'`: the ideal triangulations `T` and `T'` have the
  same faces and the same edges, by their indices, in every open and closed set.

## Main statements

* `Surface.IdealTriangulation.IsMoveChain.exists_isHiattChange`: a sequence has a coordinate
  change of Hiatt.
* `Surface.IdealTriangulation.exists_equiv_subset_iff`: two families of connected sets with as
  many members in every component are matched by a bijection of the indices.
-/

open Set Topology

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [DecidableEq F]

/-- The ideal triangulations `T` and `T'` of the same surface are joined by a finite sequence of
ideal triangulations in the class `P`, each of them obtained from the previous one by a diagonal
exchange in a square of two different faces or by an isotopy and a re-indexing of the faces and
of the edges, with the sides of the faces renumbered cyclically.  These are the sequences along
which the coordinate changes of Hiatt are composed (`Skein.IsHiattChange`). -/
inductive IsMoveChain (P : IdealTriangulation S F E → Prop) :
    IdealTriangulation S F E → IdealTriangulation S F E → Prop
  | exchange (T T' : IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) :
      P T → P T' → f₁ ≠ f₂ → T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ → IsMoveChain P T T'
  | reindex (T T' : IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3) :
      P T → P T' → T.IsIsotopic T' σ → (∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) →
      IsMoveChain P T T'
  | trans (T T' T'' : IdealTriangulation S F E) :
      IsMoveChain P T T' → IsMoveChain P T' T'' → IsMoveChain P T T''

namespace IsMoveChain

variable {P : IdealTriangulation S F E → Prop} {T T' : IdealTriangulation S F E}

/-- **A sequence of diagonal exchanges and re-indexings has a coordinate change of Hiatt.** -/
theorem exists_isHiattChange [Fintype F] [DecidableEq E] {R : Type*} [CommRing R] [IsDomain R]
    (ω : Rˣ) (h : IsMoveChain P T T') :
    ∃ θ : Skein.ChekhovFock.balancedFraction ω T'.side ≃ₐ[R]
      Skein.ChekhovFock.balancedFraction ω T.side, Skein.IsHiattChange ω T T' θ := by
  have := T.finite_edges
  induction h with
  | exchange T T' f₁ k₁ f₂ k₂ _ _ hne hex =>
    obtain ⟨θ, hθ⟩ := Skein.ChekhovFock.exists_isHiattFlip (R := R) ω hne hex.2.1
      (fun f k hfk => hex.side_eq_diag hne f k hfk) hex.2.2.1
    exact ⟨θ, Skein.IsHiattChange.exchange T T' f₁ k₁ f₂ k₂ θ hex hθ⟩
  | reindex T T' σ τ r _ _ hiso hside =>
    exact ⟨Skein.ChekhovFock.reindexEquiv T.side T'.side σ τ r hside ω,
      Skein.IsHiattChange.reindex T T' σ τ r _ hiso hside
        (Skein.ChekhovFock.coe_reindexEquiv T.side T'.side σ τ r hside ω)⟩
  | trans T T' T'' _ _ ih ih' =>
    obtain ⟨θ, hθ⟩ := ih
    obtain ⟨θ', hθ'⟩ := ih'
    exact ⟨θ'.trans θ, Skein.IsHiattChange.trans T T' T'' θ θ' hθ hθ'⟩

end IsMoveChain

/-! ### From the connected components to the surface -/

/-- Two families of non-empty connected subsets of a space with open and closed connected
components, with as many members in every open and closed set, are matched by a bijection of
their indices which keeps the open and closed sets containing the members. -/
theorem exists_equiv_subset_iff {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {A A' : ι → Set X} (hA : ∀ i, IsPreconnected (A i)) (hA' : ∀ i, IsPreconnected (A' i))
    (hne : ∀ i, (A i).Nonempty) (hne' : ∀ i, (A' i).Nonempty)
    (hcard : ∀ x : X, Nat.card {i // A i ⊆ connectedComponent x} =
      Nat.card {i // A' i ⊆ connectedComponent x}) :
    ∃ π : ι ≃ ι, ∀ D : Set X, IsClopen D → ∀ i, A i ⊆ D ↔ A' (π i) ⊆ D := by
  choose pt hpt using hne
  choose pt' hpt' using hne'
  have hiff : ∀ (B : ι → Set X) (q : ι → X), (∀ i, IsPreconnected (B i)) → (∀ i, q i ∈ B i) →
      ∀ (x : X) (i : ι), connectedComponent (q i) = connectedComponent x ↔
        B i ⊆ connectedComponent x := fun B q hB hq x i =>
    ⟨fun h => h ▸ (hB i).subset_connectedComponent (hq i),
      fun h => (connectedComponent_eq (h (hq i))).symm⟩
  have key : ∀ K : Set X, Nonempty ({i // connectedComponent (pt i) = K} ≃
      {i // connectedComponent (pt' i) = K}) := by
    intro K
    by_cases hK : ∃ x, K = connectedComponent x
    · obtain ⟨x, rfl⟩ := hK
      refine Finite.card_eq.1 ?_
      rw [Nat.card_congr (Equiv.subtypeEquivRight (hiff A pt hA hpt x)),
        Nat.card_congr (Equiv.subtypeEquivRight (hiff A' pt' hA' hpt' x))]
      exact hcard x
    · have h1 : IsEmpty {i // connectedComponent (pt i) = K} :=
        ⟨fun i => hK ⟨_, i.2.symm⟩⟩
      have h2 : IsEmpty {i // connectedComponent (pt' i) = K} :=
        ⟨fun i => hK ⟨_, i.2.symm⟩⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  refine ⟨Equiv.ofFiberEquiv fun K => (key K).some, fun D hD i => ?_⟩
  have hπ : connectedComponent (pt' (Equiv.ofFiberEquiv (fun K => (key K).some) i)) =
      connectedComponent (pt i) := Equiv.ofFiberEquiv_map (fun K => (key K).some) i
  constructor
  · intro h
    refine (hA' _).subset_isClopen hD ⟨_, hpt' _, ?_⟩
    have h1 : pt' (Equiv.ofFiberEquiv (fun K => (key K).some) i) ∈ connectedComponent (pt i) :=
      hπ ▸ mem_connectedComponent
    exact hD.connectedComponent_subset (h (hpt i)) h1
  · intro h
    refine (hA i).subset_isClopen hD ⟨_, hpt i, ?_⟩
    have h1 : pt i ∈ connectedComponent (pt' (Equiv.ofFiberEquiv (fun K => (key K).some) i)) :=
      hπ ▸ mem_connectedComponent
    exact hD.connectedComponent_subset (h (hpt' _)) h1

/-- The ideal triangulations `T` and `T'` have the same faces and the same edges, by their
indices, in every open and closed set. -/
def SameParts (T T' : IdealTriangulation S F E) : Prop :=
  ∀ D : Set S, IsClopen D →
    (∀ f, T.faceSet f ⊆ D ↔ T'.faceSet f ⊆ D) ∧ ∀ e, T.edgeSet e ⊆ D ↔ T'.edgeSet e ⊆ D

omit [DecidableEq F] in
/-- An ideal triangulation each face of which is a face of `T` or of `T''`, with the same index,
has the same faces and edges as `T''` in every open and closed set, if `T` has. -/
theorem SameParts.of_sameFace {T T' T'' : IdealTriangulation S F E} (h : SameParts T T'')
    (hf : ∀ f, SameFace T' T'' f ∨ SameFace T' T f) : SameParts T' T'' := by
  intro D hD
  constructor
  · intro f
    rcases hf f with h1 | h1
    · rw [h1.faceSet_eq]
    · rw [h1.faceSet_eq]
      exact (h D hD).1 f
  · intro e
    obtain ⟨f, k, rfl⟩ := T'.side_surjective e
    rcases hf f with h1 | h1
    · rw [h1.edgeSet_side_eq]
    · rw [h1.edgeSet_side_eq]
      exact (h D hD).2 _

end IdealTriangulation

end Surface
