/-
Bistellar moves exchange the two halves of the boundary of a simplex.
-/
import Canon.Lemmas.SimplicialComplex.BistellarLinkForm
import Canon.Lemmas.SimplicialComplex.FacetUnion

/-!
# Bistellar moves as exchanges of balls

The facets of a simplex with `n + 2` vertices fall into two balls with the same boundary. Two
complexes differ by a bistellar move of dimension `n` exactly when, for such a simplex, they are
glued along this boundary from one complex and the first, respectively the second, ball.

* `PreAbstractSimplicialComplex.isBistellarMoveOfDim_iff_sup`: the description of the moves.
-/

open Geometry.SimplicialComplex (omittingFaces)

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- A bistellar move of dimension `n` takes out a ball in the boundary of a simplex and glues in the
complementary ball. Let `S` be the vertices of a simplex of dimension `n + 1` and `B` a nonempty
proper part of them. The facets opposite to the points of `B` form one ball and the other facets
the complementary one, and they meet in their common boundary. Then `K` is the union of a complex
`C` and the first ball, `L` is the union of `C` and the second ball, and both times `C` meets the
ball exactly in that boundary. Nothing is asked of `K` and `L`, which may be manifolds with singular
points. -/
theorem isBistellarMoveOfDim_iff_sup {n : ℕ} {K L : PreAbstractSimplicialComplex V} :
    K.IsBistellarMoveOfDim n L ↔ ∃ (S B : Finset V) (C : PreAbstractSimplicialComplex V),
      S.card = n + 2 ∧ B.Nonempty ∧ B ⊂ S ∧
      K = C ⊔ omittingFaces S B ∧ L = C ⊔ omittingFaces S (S \ B) ∧
      C ⊓ omittingFaces S B = omittingFaces S B ⊓ omittingFaces S (S \ B) ∧
      C ⊓ omittingFaces S (S \ B) = omittingFaces S B ⊓ omittingFaces S (S \ B) := by
  have hmem (S B t : Finset V) : t ∈ (omittingFaces S B).faces ↔
      t.Nonempty ∧ t ⊆ S ∧ ¬ B ⊆ t := by
    rw [Finset.not_subset]; exact Iff.rfl
  have hinf (X Y : PreAbstractSimplicialComplex V) (t) :
      t ∈ (X ⊓ Y).faces ↔ t ∈ X.faces ∧ t ∈ Y.faces := Iff.rfl
  have hsup (X Y : PreAbstractSimplicialComplex V) (t) :
      t ∈ (X ⊔ Y).faces ↔ t ∈ X.faces ∨ t ∈ Y.faces := Iff.rfl
  have hne {X : PreAbstractSimplicialComplex V} {t} (ht : t ∈ X.faces) : t.Nonempty :=
    (X.isRelLowerSet_faces ht).1
  have hdown {X : PreAbstractSimplicialComplex V} {s t} (ht : t ∈ X.faces) (hs : s.Nonempty)
      (hst : s ⊆ t) : s ∈ X.faces := (X.isRelLowerSet_faces ht).2 hst hs
  rw [isBistellarMoveOfDim_iff]
  constructor
  · rintro ⟨A, B, ⟨hA, hB, hd, hBK, hlk⟩, hc, rfl⟩
    have hSB : (A ∪ B) \ B = A := by
      rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd]
    have hin (t : Finset V) (ht : t.Nonempty) (hts : t ⊆ A ∪ B) (htB : ¬ B ⊆ t) : t ∈ K.faces := by
      obtain h | h := (t \ A).eq_empty_or_nonempty
      · exact hdown hA ht (Finset.sdiff_eq_empty_iff_subset.1 h)
      · refine hdown ((hlk _ h Finset.disjoint_sdiff).2 ⟨?_, fun h' =>
          htB (h'.trans Finset.sdiff_subset)⟩) ht fun x hx => ?_
        · exact sdiff_le_iff.2 hts
        · rw [Finset.union_sdiff_self_eq_union]; exact Finset.mem_union_right _ hx
    have hout (t : Finset V) (ht : t ∈ K.faces) (hAt : A ⊆ t) : t ⊆ A ∪ B ∧ ¬ B ⊆ t := by
      refine ⟨?_, fun h => hBK (hdown ht hB h)⟩
      obtain h | h := (t \ A).eq_empty_or_nonempty
      · exact (Finset.sdiff_eq_empty_iff_subset.1 h).trans Finset.subset_union_left
      · exact sdiff_le_iff.1 ((hlk _ h Finset.disjoint_sdiff).1
          (by rwa [Finset.union_sdiff_of_subset hAt])).subset
    refine ⟨A ∪ B, B, ⟨{t | t ∈ K.faces ∧ ¬ A ⊆ t}, fun t ht => ⟨hne ht.1, fun u hu hun =>
      ⟨hdown ht.1 hun hu, fun h => ht.2 (h.trans hu)⟩⟩⟩,
      by rw [Finset.card_union_of_disjoint hd, hc], hB, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨Finset.subset_union_right, fun h => ?_⟩
      obtain ⟨a, ha⟩ := hne hA
      exact Finset.disjoint_left.1 hd ha (h (Finset.mem_union_left _ ha))
    all_goals
      refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
      simp only [hinf, hsup, hmem, hSB, Set.mem_ofPred_eq, bistellarFlip, Set.mem_union]
    · refine ⟨fun ht => ?_, ?_⟩
      · by_cases hAt : A ⊆ t
        · exact Or.inr ⟨hne ht, hout t ht hAt⟩
        · exact Or.inl ⟨ht, hAt⟩
      · rintro (h | h)
        exacts [h.1, hin t h.1 h.2.1 h.2.2]
    · exact ⟨fun h => ⟨h.2, h.2.1, h.2.2.1, h.1.2⟩,
        fun h => ⟨⟨hin t h.1.1 h.1.2.1 h.1.2.2, h.2.2.2⟩, h.1⟩⟩
    · exact ⟨fun h => ⟨⟨h.2.1, h.2.2.1, fun hBt => hBK (hdown h.1.1 hB hBt)⟩, h.2⟩,
        fun h => ⟨⟨hin t h.1.1 h.1.2.1 h.1.2.2, h.2.2.2⟩, h.2⟩⟩
  · rintro ⟨S, B, C, hS, hB, hBS, rfl, rfl, h₁, h₂⟩
    have hA : (S \ B).Nonempty := Finset.sdiff_nonempty.2 hBS.2
    have hBA : ¬ B ⊆ S \ B := fun h => by
      obtain ⟨b, hb⟩ := hB
      exact (Finset.mem_sdiff.1 (h hb)).2 hb
    have hAB : ¬ S \ B ⊆ B := fun h => by
      obtain ⟨a, ha⟩ := hA
      exact (Finset.mem_sdiff.1 ha).2 (h ha)
    have hCA (t) (ht : t ∈ C.faces) : ¬ S \ B ⊆ t := fun h => by
      have := (hinf _ _ _).2 ⟨hdown ht hA h, (hmem S B _).2 ⟨hA, Finset.sdiff_subset, hBA⟩⟩
      rw [h₁, hinf, hmem, hmem] at this
      exact this.2.2.2 subset_rfl
    have hCB (t) (ht : t ∈ C.faces) : ¬ B ⊆ t := fun h => by
      have := (hinf _ _ _).2 ⟨hdown ht hB h, (hmem S (S \ B) _).2 ⟨hB, hBS.subset, hAB⟩⟩
      rw [h₂, hinf, hmem, hmem] at this
      exact this.1.2.2 subset_rfl
    have hU : S \ B ∪ B = S := Finset.sdiff_union_of_subset hBS.subset
    refine ⟨S \ B, B, ⟨(hsup _ _ _).2 (Or.inr ((hmem _ _ _).2 ⟨hA, Finset.sdiff_subset, hBA⟩)), hB,
      Finset.sdiff_disjoint, ?_, fun t ht hd => ?_⟩, ?_, ?_⟩
    · rw [hsup, hmem]
      rintro (h | h)
      exacts [hCB _ h subset_rfl, h.2.2 subset_rfl]
    · rw [hsup, hmem]
      constructor
      · rintro (h | ⟨-, h, hn⟩)
        · exact (hCA _ h Finset.subset_union_left).elim
        · refine ⟨fun x hx => ?_, fun h' => hn (h'.trans Finset.subset_union_right)⟩
          by_contra hxB
          exact Finset.disjoint_right.1 hd hx
            (Finset.mem_sdiff.2 ⟨h (Finset.mem_union_right _ hx), hxB⟩)
      · refine fun h => Or.inr ⟨hA.mono Finset.subset_union_left, Finset.union_subset
          Finset.sdiff_subset (h.subset.trans hBS.subset), fun h' => h.2 fun x hx => ?_⟩
        exact (Finset.mem_union.1 (h' hx)).resolve_left fun h => (Finset.mem_sdiff.1 h).2 hx
    · rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, hU, hS]
    · refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
      simp only [hsup, hmem, Set.mem_ofPred_eq, bistellarFlip, Set.mem_union, hU]
      constructor
      · rintro (h | h)
        exacts [Or.inl ⟨Or.inl h, hCA t h⟩, Or.inr h]
      · rintro (⟨h | h, h'⟩ | h)
        exacts [Or.inl h, Or.inr ⟨h.1, h.2.1, h'⟩, Or.inr h]

end PreAbstractSimplicialComplex
