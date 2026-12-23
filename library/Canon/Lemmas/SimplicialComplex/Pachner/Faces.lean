/-
Stellar subdivisions and bistellar moves of complexes as exchanges of their sets of faces.
-/
import Canon.Lemmas.SimplicialComplex.Pachner.Chains
import Canon.SimplicialComplex.SingularManifold
import Canon.Topology.PiecewiseLinear.Triangulated
import Canon.Lemmas.SimplicialComplex.BistellarLinkForm

/-!
# Stellar subdivisions and bistellar moves as exchanges

A complex `K` gives the set `Pachner.augment K` of its faces together with the empty one. This
file reads stellar subdivisions and bistellar moves of `K` as exchanges of that set.

* `Pachner.chain_of_stellarEquivalent`: stellar equivalence gives a chain of exchanges.
* `Pachner.exists_reflTransGen_isBistellarMoveOfDim`: a chain of admissible exchanges gives a
  chain of bistellar moves.
-/

open PreAbstractSimplicialComplex

namespace Pachner

variable {V W : Type*}

/-- The faces of `K` and the empty set. -/
def augment (K : PreAbstractSimplicialComplex V) : Set (Finset V) :=
  insert ∅ K.faces

/-- Membership in the augmented faces. -/
theorem mem_augment {K : PreAbstractSimplicialComplex V} {t : Finset V} :
    t ∈ augment K ↔ t = ∅ ∨ t ∈ K.faces :=
  Iff.rfl

/-- The nonempty augmented faces are the faces. -/
theorem mem_augment_iff_of_nonempty {K : PreAbstractSimplicialComplex V} {t : Finset V}
    (ht : t.Nonempty) : t ∈ augment K ↔ t ∈ K.faces :=
  or_iff_right ht.ne_empty

/-- Complexes with the same augmented faces are equal. -/
theorem augment_injective : Function.Injective (augment (V := V)) := by
  intro K L h
  ext t
  constructor
  · intro ht
    have hne := (K.isRelLowerSet_faces ht).1
    exact (mem_augment_iff_of_nonempty hne).1 (h ▸ Or.inr ht)
  · intro ht
    have hne := (L.isRelLowerSet_faces ht).1
    exact (mem_augment_iff_of_nonempty hne).1 (h.symm ▸ Or.inr ht)

/-- The vertices are the same. -/
theorem vertexSet_augment (K : PreAbstractSimplicialComplex V) :
    vertexSet (augment K) = K.vertices :=
  Set.ext fun _ => mem_augment_iff_of_nonempty (Finset.singleton_nonempty _)

/-- The augmented faces of a finite complex form a finite complex. -/
theorem isFiniteComplex_augment [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) : IsFiniteComplex (augment K) where
  empty_mem := Or.inl rfl
  mem_of_subset {s t} hs hts := by
    obtain rfl | ht := t.eq_empty_or_nonempty
    · exact Or.inl rfl
    · exact Or.inr ((K.isRelLowerSet_faces
        ((mem_augment_iff_of_nonempty (ht.mono hts)).1 hs)).2 hts ht)
  bounded := by
    refine ⟨hK.toFinset.biUnion id, ?_⟩
    rintro t (rfl | ht)
    · exact Finset.empty_subset _
    · exact Finset.subset_biUnion_of_mem id (hK.mem_toFinset.2 ht)

/-- Renaming commutes with augmenting. -/
theorem augment_map [DecidableEq W] (K : PreAbstractSimplicialComplex V) (f : V → W) :
    augment (K.map f) = rename f (augment K) :=
  (congrArg (insert · ((Finset.image f) '' K.faces)) (Finset.image_empty f).symm).trans
    (Set.image_insert_eq ..).symm

/-- The link of a face, augmented. -/
theorem augment_link [DecidableEq V] (K : PreAbstractSimplicialComplex V) {s : Finset V}
    (hs : s ∈ K.faces) : augment (K.link s) = link (augment K) s := by
  ext t
  have hne := (K.isRelLowerSet_faces hs).1
  rw [mem_link, mem_augment_iff_of_nonempty (hne.mono Finset.subset_union_left), Finset.union_comm,
    disjoint_comm, mem_augment]
  constructor
  · rintro (rfl | ⟨-, hd, hm⟩)
    · exact ⟨Finset.disjoint_empty_left s, by rwa [Finset.empty_union]⟩
    · exact ⟨hd, hm⟩
  · rintro ⟨hd, hm⟩
    obtain rfl | ht := t.eq_empty_or_nonempty
    · exact Or.inl rfl
    · exact Or.inr ⟨ht, hd, hm⟩

variable [DecidableEq V]

/-- A stellar subdivision is an exchange of a face for a new vertex. -/
theorem augment_stellarSubdivision {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    (hσ : σ.Nonempty) {a : V} (ha : ∀ t ∈ K.faces, a ∉ t) (haσ : a ∉ σ) :
    augment (K.stellarSubdivision σ a) = exchange (augment K) σ {a} := by
  ext t
  rw [mem_exchange, mem_augment, mem_augment, Finset.sdiff_singleton_eq_erase,
    mem_augment_iff_of_nonempty (hσ.mono Finset.subset_union_left)]
  constructor
  · rintro (rfl | ⟨ht, hσt⟩ | ⟨u, ⟨hu, hσu⟩, rfl⟩)
    · exact ⟨fun h => hσ.ne_empty (Finset.subset_empty.1 h), Or.inl (Or.inl rfl)⟩
    · exact ⟨hσt, Or.inl (Or.inr ht)⟩
    · have hau : a ∉ u := fun h => ha _ hu (Finset.mem_union_right σ h)
      refine ⟨fun h => hσu fun x hx => ?_, Or.inr (by rwa [Finset.erase_insert hau])⟩
      exact (Finset.mem_insert.1 (h hx)).resolve_left fun e => haσ (e ▸ hx)
  · rintro ⟨hσt, (rfl | ht) | ht⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨ht, hσt⟩)
    · by_cases hat : a ∈ t
      · exact Or.inr (Or.inr ⟨t.erase a, ⟨ht, fun h => hσt (h.trans (Finset.erase_subset _ _))⟩,
          Finset.insert_erase hat⟩)
      · rw [Finset.erase_eq_of_notMem hat] at ht
        obtain rfl | hne := t.eq_empty_or_nonempty
        · exact Or.inl rfl
        · exact Or.inr (Or.inl
            ⟨(K.isRelLowerSet_faces ht).2 Finset.subset_union_right hne, hσt⟩)

/-- A stellar subdivision of a finite complex is finite and gives one exchange. -/
theorem finite_and_chain_of_isStellarSubdivision {K L : PreAbstractSimplicialComplex V}
    (h : IsStellarSubdivision K L) (hKL : K.faces.Finite ∨ L.faces.Finite) :
    K.faces.Finite ∧ L.faces.Finite ∧ Chain none (augment K) (augment L) := by
  obtain ⟨σ, hσ, a, ha, rfl⟩ := h
  have hne := (K.isRelLowerSet_faces hσ).1
  have hK : K.faces.Finite := by
    refine hKL.elim id fun hL => ?_
    -- a face not in the subdivision contains `σ` and lies in the union of the new star and `σ`
    refine (((hL.insert ∅).image fun u => σ ∪ u.erase a).union hL).subset fun t ht => ?_
    by_cases hσt : σ ⊆ t
    · refine Or.inl ?_
      obtain h0 | h0 := (t \ σ).eq_empty_or_nonempty
      · exact ⟨∅, Set.mem_insert _ _, by
          simp [(Finset.sdiff_eq_empty_iff_subset.1 h0).antisymm hσt]⟩
      · have hat : a ∉ t \ σ := fun h => ha t ht (Finset.mem_sdiff.1 h).1
        refine ⟨insert a (t \ σ), Or.inr (Or.inr ⟨t \ σ, ⟨?_, fun h => ?_⟩, rfl⟩), ?_⟩
        · rwa [Finset.union_sdiff_self_eq_union, Finset.union_eq_right.2 hσt]
        · obtain ⟨x, hx⟩ := hne
          exact (Finset.mem_sdiff.1 (h hx)).2 hx
        · simp [Finset.erase_insert hat, Finset.union_eq_right.2 hσt]
    · exact Or.inr (Or.inl ⟨ht, hσt⟩)
  have hL : (K.stellarSubdivision σ a).faces.Finite := by
    refine (hK.sep _).union (Set.Finite.image _ ?_)
    refine ((hK.toFinset.biUnion id).powerset.finite_toSet).subset fun u hu => ?_
    exact Finset.mem_powerset.2 (Finset.subset_union_right.trans
      (Finset.subset_biUnion_of_mem id (hK.mem_toFinset.2 hu.1)))
  have hfin := isFiniteComplex_augment hK
  have ha' : ∀ t ∈ augment K, a ∉ t := by
    rintro t (rfl | ht)
    · exact Finset.notMem_empty a
    · exact ha t ht
  refine ⟨hK, hL, ?_⟩
  rw [augment_stellarSubdivision hne ha (ha σ hσ)]
  exact Chain.of_exchange hfin (isExchange_singleton hne (Or.inr hσ) ha') fun d hd =>
    absurd hd (by simp)

/-- Stellar equivalence gives a chain of exchanges. -/
theorem chain_of_stellarEquivalent [Infinite V] {K L : PreAbstractSimplicialComplex V}
    (h : K.StellarEquivalent L) : L.faces.Finite ∧ Chain none (augment K) (augment L) := by
  obtain ⟨hK, h⟩ := h
  induction h with
  | refl => exact ⟨hK, .refl⟩
  | tail _ hstep ih =>
    rcases hstep with hs | hs
    · obtain ⟨-, hY, hch⟩ := finite_and_chain_of_isStellarSubdivision hs (Or.inl ih.1)
      exact ⟨hY, ih.2.trans hch⟩
    · obtain ⟨hY, -, hch⟩ := finite_and_chain_of_isStellarSubdivision hs (Or.inr ih.1)
      exact ⟨hY, ih.2.trans hch.symm⟩

/-- An admissible exchange on `n + 2` vertices is a bistellar move of dimension `n`. -/
theorem exists_isBistellarMoveOfDim {n : ℕ} {K : PreAbstractSimplicialComplex V} {A Q : Finset V}
    (hK : IsFiniteComplex (augment K)) (h : IsExchange (augment K) A Q)
    (hadm : IsAdmissible (some (n + 1)) (augment K) A Q) :
    ∃ L, IsBistellarMoveOfDim n K L ∧ augment L = exchange (augment K) A Q := by
  obtain ⟨hcard, hempty⟩ := hadm (n + 1) rfl
  have hA := (mem_augment_iff_of_nonempty h.nonempty_left).1 h.mem
  have hsub : ∀ t, A ∪ t \ Q ∈ augment K → t ⊆ A ∪ Q := by
    intro t ht x hx
    by_contra hn
    rw [Finset.mem_union, not_or] at hn
    have hw := hempty ((t \ A) \ Q) (Finset.disjoint_sdiff.mono_right Finset.sdiff_subset)
      Finset.disjoint_sdiff (hK.mem_of_subset ht (Finset.union_subset_union_right
        (Finset.sdiff_subset_sdiff Finset.sdiff_subset subset_rfl)))
    exact Finset.notMem_empty x (hw ▸ Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hx, hn.1⟩, hn.2⟩)
  have hA' : ∀ t, t ⊆ A ∪ Q → A ∪ t \ Q = A := fun t ht =>
    Finset.union_eq_left.2 fun x hx => (Finset.mem_union.1
      (ht (Finset.mem_sdiff.1 hx).1)).resolve_right (Finset.mem_sdiff.1 hx).2
  refine ⟨K.bistellarFlip A Q, isBistellarMoveOfDim_iff.2 ⟨A, Q, ⟨hA, h.nonempty_right, h.disjoint,
    fun hQ => h.not_mem (Or.inr hQ), fun t ht hdt => ?_⟩, by omega, rfl⟩, ?_⟩
  · rw [← mem_augment_iff_of_nonempty (h.nonempty_left.mono Finset.subset_union_left),
      h.union_mem_iff hK hdt]
    constructor
    · rintro ⟨hQ, hm⟩
      exact ⟨fun x hx => (Finset.mem_union.1 (hsub t hm hx)).resolve_left
        (Finset.disjoint_right.1 hdt hx), hQ⟩
    · rintro ⟨hsubQ, hQ⟩
      refine ⟨hQ, ?_⟩
      rw [hA' t (hsubQ.trans Finset.subset_union_right)]
      exact h.mem
  · ext t
    rw [mem_exchange, mem_augment, mem_augment]
    constructor
    · rintro (rfl | ⟨ht, hAt⟩ | ⟨-, hsubt, hAt⟩)
      · exact ⟨fun hs => h.nonempty_left.ne_empty (Finset.subset_empty.1 hs), Or.inl (Or.inl rfl)⟩
      · exact ⟨hAt, Or.inl (Or.inr ht)⟩
      · exact ⟨hAt, Or.inr (by rw [hA' t hsubt]; exact h.mem)⟩
    · rintro ⟨hAt, (rfl | ht) | ht⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ht, hAt⟩)
      · obtain rfl | hne := t.eq_empty_or_nonempty
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hne, hsub t ht, hAt⟩)

/-- A chain of admissible exchanges gives a chain of bistellar moves. -/
theorem exists_reflTransGen_isBistellarMoveOfDim {n : ℕ} {K : PreAbstractSimplicialComplex V}
    {K' : Set (Finset V)}
    (h : Relation.ReflTransGen (fun X Y => IsFiniteComplex X ∧ ∃ A Q, IsExchange X A Q ∧
      IsAdmissible (some (n + 1)) X A Q ∧ Y = exchange X A Q) (augment K) K') :
    ∃ L, Relation.ReflTransGen (IsBistellarMoveOfDim n) K L ∧ augment L = K' := by
  induction h with
  | refl => exact ⟨K, .refl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨X, hKX, rfl⟩ := ih
    obtain ⟨hfin, A, Q, hAQ, hadm, rfl⟩ := hstep
    obtain ⟨L, hL, hLe⟩ := exists_isBistellarMoveOfDim hfin hAQ hadm
    exact ⟨L, hKX.tail hL, hLe⟩

end Pachner
