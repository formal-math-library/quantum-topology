/-
A connected Hausdorff space that is covered by finitely many open arcs is an open arc or a
circle.
-/
import Canon.Lemmas.Topology.OpenArcUnion

/-!
# Finitely many open arcs

A connected Hausdorff space that is covered by finitely many open arcs, ranges of open
embeddings of the real line, is itself an open arc or a circle, the range of an embedding of
`Circle`: `OpenArc.exists_isOpenEmbedding_or_circle_of_finite_cover`.  This is the
classification of the connected one-dimensional manifolds without boundary that have a finite
atlas.

The proof merges the arcs two at a time with `OpenArc.exists_isOpenEmbedding_union_or_circle`:
as long as one arc is not everything, connectedness gives a second arc that meets it, and their
union is an open arc, which replaces the two, or a circle, which is open and closed and hence
everything.

Without connectedness the same merging shows that the union of finitely many open arcs is the
union of finitely many pairwise disjoint open sets, each an open arc or a circle:
`OpenArc.exists_finite_pairwiseDisjoint_of_finite`.
-/

open Topology

namespace OpenArc

variable {X : Type*} [TopologicalSpace X]

/-- The statement of `exists_isOpenEmbedding_or_circle_of_finite_cover` for covers by a given
number of arcs. -/
private theorem exists_isOpenEmbedding_or_circle_of_ncard [T2Space X] [ConnectedSpace X]
    (n : ℕ) : ∀ F : Set (ℝ → X), F.Finite → F.ncard = n → (∀ φ ∈ F, IsOpenEmbedding φ) →
      ⋃ φ ∈ F, Set.range φ = Set.univ →
      (∃ χ : ℝ → X, IsOpenEmbedding χ ∧ Set.range χ = Set.univ) ∨
        ∃ γ : Circle → X, IsEmbedding γ ∧ Set.range γ = Set.univ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hF hn hφ hcover
    obtain ⟨x⟩ : Nonempty X := inferInstance
    obtain ⟨φ, hφF, -⟩ := Set.mem_iUnion₂.1 (hcover ▸ Set.mem_univ x)
    by_cases hone : ∀ ψ ∈ F, ψ = φ
    · -- the only arc is everything
      refine Or.inl ⟨φ, hφ φ hφF, ?_⟩
      rw [← hcover]
      refine Set.Subset.antisymm (Set.subset_biUnion_of_mem (u := fun ψ => Set.range ψ) hφF)
        (Set.iUnion₂_subset fun ψ hψ => ?_)
      rw [hone ψ hψ]
    · -- a second arc meets the first one
      obtain ⟨ψ₀, hψ₀F, hψ₀⟩ : ∃ ψ ∈ F, ψ ≠ φ := by
        by_contra hcon
        exact hone fun ψ hψ => by_contra fun h => hcon ⟨ψ, hψ, h⟩
      have hV : IsOpen (⋃ ψ ∈ F \ {φ}, Set.range ψ) :=
        isOpen_biUnion fun ψ hψ => (hφ ψ hψ.1).isOpen_range
      have hUV : (Set.univ : Set X) ⊆ Set.range φ ∪ ⋃ ψ ∈ F \ {φ}, Set.range ψ := by
        intro y _
        obtain ⟨ψ, hψF, hy⟩ := Set.mem_iUnion₂.1 (hcover ▸ Set.mem_univ y)
        by_cases hψφ : ψ = φ
        · exact Or.inl (hψφ ▸ hy)
        · exact Or.inr (Set.mem_iUnion₂.2 ⟨ψ, ⟨hψF, hψφ⟩, hy⟩)
      obtain ⟨y, -, hyφ, hyV⟩ := isPreconnected_univ (Set.range φ)
        (⋃ ψ ∈ F \ {φ}, Set.range ψ) (hφ φ hφF).isOpen_range hV hUV
        ⟨φ 0, Set.mem_univ _, Set.mem_range_self 0⟩
        ⟨ψ₀ 0, Set.mem_univ _, Set.mem_iUnion₂.2 ⟨ψ₀, ⟨hψ₀F, hψ₀⟩, Set.mem_range_self 0⟩⟩
      obtain ⟨ψ, ⟨hψF, hψφ⟩, hyψ⟩ := Set.mem_iUnion₂.1 hyV
      rcases exists_isOpenEmbedding_union_or_circle (hφ φ hφF) (hφ ψ hψF) ⟨y, hyφ, hyψ⟩ with
        ⟨χ, hχ, hχr⟩ | ⟨γ, hγ, hγr⟩
      · -- the two arcs are replaced by their union
        have h1 : (F \ {φ}).ncard + 1 = F.ncard := Set.ncard_sdiff_singleton_add_one hφF hF
        have h2 : ((F \ {φ}) \ {ψ}).ncard + 1 = (F \ {φ}).ncard :=
          Set.ncard_sdiff_singleton_add_one ⟨hψF, hψφ⟩ (hF.subset Set.sdiff_subset)
        have h3 : (insert χ ((F \ {φ}) \ {ψ})).ncard ≤ ((F \ {φ}) \ {ψ}).ncard + 1 :=
          Set.ncard_insert_le _ _
        refine ih (insert χ ((F \ {φ}) \ {ψ})).ncard (by omega) (insert χ ((F \ {φ}) \ {ψ}))
          (((hF.subset Set.sdiff_subset).subset Set.sdiff_subset).insert χ) rfl ?_ ?_
        · intro ω hω
          rcases Set.mem_insert_iff.1 hω with rfl | hω
          · exact hχ
          · exact hφ ω hω.1.1
        · refine Set.eq_univ_of_forall fun z => ?_
          obtain ⟨ω, hωF, hz⟩ := Set.mem_iUnion₂.1 (hcover ▸ Set.mem_univ z)
          by_cases hωφ : ω = φ
          · exact Set.mem_iUnion₂.2 ⟨χ, Set.mem_insert _ _, hχr ▸ Or.inl (hωφ ▸ hz)⟩
          · by_cases hωψ : ω = ψ
            · exact Set.mem_iUnion₂.2 ⟨χ, Set.mem_insert _ _, hχr ▸ Or.inr (hωψ ▸ hz)⟩
            · exact Set.mem_iUnion₂.2 ⟨ω, Set.mem_insert_of_mem _ ⟨⟨hωF, hωφ⟩, hωψ⟩, hz⟩
      · -- a circle is open and closed, hence everything
        refine Or.inr ⟨γ, hγ, ?_⟩
        have hopen : IsOpen (Set.range γ) :=
          hγr ▸ (hφ φ hφF).isOpen_range.union (hφ ψ hψF).isOpen_range
        have hclosed : IsClosed (Set.range γ) := (isCompact_range hγ.continuous).isClosed
        exact (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left (Set.range_nonempty γ).ne_empty

/-- A connected Hausdorff space that is covered by finitely many open arcs is an open arc or a
circle. -/
theorem exists_isOpenEmbedding_or_circle_of_finite_cover [T2Space X] [ConnectedSpace X]
    {F : Set (ℝ → X)} (hF : F.Finite) (hφ : ∀ φ ∈ F, IsOpenEmbedding φ)
    (hcover : ⋃ φ ∈ F, Set.range φ = Set.univ) :
    (∃ χ : ℝ → X, IsOpenEmbedding χ ∧ Set.range χ = Set.univ) ∨
      ∃ γ : Circle → X, IsEmbedding γ ∧ Set.range γ = Set.univ :=
  exists_isOpenEmbedding_or_circle_of_ncard F.ncard F hF rfl hφ hcover

/-- The statement of `exists_finite_pairwiseDisjoint_of_finite` for a given number of arcs. -/
private theorem exists_finite_pairwiseDisjoint_of_ncard [T2Space X] (n : ℕ) :
    ∀ F : Set (ℝ → X), F.Finite → F.ncard = n → (∀ φ ∈ F, IsOpenEmbedding φ) →
      ∃ 𝒞 : Set (Set X), 𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧
        ⋃₀ 𝒞 = ⋃ φ ∈ F, Set.range φ ∧
        ∀ Y ∈ 𝒞, IsOpen Y ∧ ((∃ χ : ℝ → X, IsOpenEmbedding χ ∧ Set.range χ = Y) ∨
          ∃ γ : Circle → X, IsEmbedding γ ∧ Set.range γ = Y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hF hn hφ
    rcases F.eq_empty_or_nonempty with rfl | ⟨φ, hφF⟩
    · exact ⟨∅, Set.finite_empty, Set.pairwiseDisjoint_empty, by simp, by simp⟩
    have h1 : (F \ {φ}).ncard + 1 = F.ncard := Set.ncard_sdiff_singleton_add_one hφF hF
    -- a family `G` of arcs off the open set `Z`, to which the induction hypothesis applies
    have key : ∀ (G : Set (ℝ → X)) (Z : Set X), G ⊆ F \ {φ} → IsOpen Z →
        ((∃ χ : ℝ → X, IsOpenEmbedding χ ∧ Set.range χ = Z) ∨
          ∃ γ : Circle → X, IsEmbedding γ ∧ Set.range γ = Z) →
        (∀ ω ∈ G, Disjoint (Set.range ω) Z) →
        Z ∪ ⋃ ω ∈ G, Set.range ω = ⋃ ω ∈ F, Set.range ω →
        ∃ 𝒞 : Set (Set X), 𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧
          ⋃₀ 𝒞 = ⋃ ω ∈ F, Set.range ω ∧
          ∀ Y ∈ 𝒞, IsOpen Y ∧ ((∃ χ : ℝ → X, IsOpenEmbedding χ ∧ Set.range χ = Y) ∨
            ∃ γ : Circle → X, IsEmbedding γ ∧ Set.range γ = Y) := by
      intro G Z hG hZ hZarc hdisj hunion
      have hGfin : G.Finite := (hF.subset Set.sdiff_subset).subset hG
      have hGcard : G.ncard ≤ (F \ {φ}).ncard :=
        Set.ncard_le_ncard hG (hF.subset Set.sdiff_subset)
      obtain ⟨𝒞, h𝒞fin, h𝒞dis, h𝒞un, h𝒞⟩ := ih G.ncard (by omega) G hGfin rfl
        fun ω hω => hφ ω (hG hω).1
      refine ⟨insert Z 𝒞, h𝒞fin.insert Z, h𝒞dis.insert fun Y hY _ => ?_, ?_, ?_⟩
      · refine Set.disjoint_left.2 fun x hxZ hxY => ?_
        have hx : x ∈ ⋃ ω ∈ G, Set.range ω := h𝒞un ▸ Set.mem_sUnion.2 ⟨Y, hY, hxY⟩
        obtain ⟨ω, hω, hxω⟩ := Set.mem_iUnion₂.1 hx
        exact Set.disjoint_left.1 (hdisj ω hω) hxω hxZ
      · rw [Set.sUnion_insert, h𝒞un, hunion]
      · intro Y hY
        rcases Set.mem_insert_iff.1 hY with rfl | hY
        · exact ⟨hZ, hZarc⟩
        · exact h𝒞 Y hY
    by_cases hmeet : ∃ ψ ∈ F \ {φ}, (Set.range φ ∩ Set.range ψ).Nonempty
    · obtain ⟨ψ, hψ, hφψ⟩ := hmeet
      rcases exists_isOpenEmbedding_union_or_circle (hφ φ hφF) (hφ ψ hψ.1) hφψ with
        ⟨χ, hχ, hχr⟩ | ⟨γ, hγ, hγr⟩
      · -- the two arcs are replaced by their union
        have h2 : ((F \ {φ}) \ {ψ}).ncard + 1 = (F \ {φ}).ncard :=
          Set.ncard_sdiff_singleton_add_one hψ (hF.subset Set.sdiff_subset)
        have h3 : (insert χ ((F \ {φ}) \ {ψ})).ncard ≤ ((F \ {φ}) \ {ψ}).ncard + 1 :=
          Set.ncard_insert_le _ _
        obtain ⟨𝒞, h𝒞fin, h𝒞dis, h𝒞un, h𝒞⟩ :=
          ih (insert χ ((F \ {φ}) \ {ψ})).ncard (by omega) (insert χ ((F \ {φ}) \ {ψ}))
            (((hF.subset Set.sdiff_subset).subset Set.sdiff_subset).insert χ) rfl
            fun ω hω => (Set.mem_insert_iff.1 hω).elim (fun h => h ▸ hχ) fun h => hφ ω h.1.1
        refine ⟨𝒞, h𝒞fin, h𝒞dis, ?_, h𝒞⟩
        rw [h𝒞un, Set.biUnion_insert, hχr]
        refine Set.Subset.antisymm (Set.union_subset (Set.union_subset
          (Set.subset_biUnion_of_mem (u := fun ω => Set.range ω) hφF)
          (Set.subset_biUnion_of_mem (u := fun ω => Set.range ω) hψ.1))
          (Set.biUnion_subset_biUnion_left fun ω hω => hω.1.1)) ?_
        refine Set.iUnion₂_subset fun ω hω => ?_
        by_cases hωφ : ω = φ
        · exact hωφ ▸ Set.subset_union_left.trans Set.subset_union_left
        · by_cases hωψ : ω = ψ
          · exact hωψ ▸ Set.subset_union_right.trans Set.subset_union_left
          · exact (Set.subset_biUnion_of_mem (u := fun ω => Set.range ω)
              (show ω ∈ (F \ {φ}) \ {ψ} from ⟨⟨hω, hωφ⟩, hωψ⟩)).trans Set.subset_union_right
      · -- a circle is open and closed: every other arc lies in it or misses it
        have hZo : IsOpen (Set.range γ) :=
          hγr ▸ (hφ φ hφF).isOpen_range.union (hφ ψ hψ.1).isOpen_range
        have hZc : IsClosed (Set.range γ) := (isCompact_range hγ.continuous).isClosed
        refine key {ω ∈ F \ {φ} | Disjoint (Set.range ω) (Set.range γ)} (Set.range γ)
          (fun ω hω => hω.1) hZo (Or.inr ⟨γ, hγ, rfl⟩) (fun ω hω => hω.2) ?_
        refine Set.Subset.antisymm (Set.union_subset ?_ (Set.iUnion₂_subset fun ω hω =>
          Set.subset_biUnion_of_mem (u := fun ω => Set.range ω) hω.1.1)) ?_
        · rw [hγr]
          exact Set.union_subset (Set.subset_biUnion_of_mem (u := fun ω => Set.range ω) hφF)
            (Set.subset_biUnion_of_mem (u := fun ω => Set.range ω) hψ.1)
        · refine Set.iUnion₂_subset fun ω hω => ?_
          by_cases hd : Disjoint (Set.range ω) (Set.range γ)
          · by_cases hωφ : ω = φ
            · exact (hωφ ▸ (hγr ▸ Set.subset_union_left : Set.range φ ⊆ Set.range γ)).trans
                Set.subset_union_left
            · exact (Set.subset_biUnion_of_mem (u := fun ω => Set.range ω)
                (show ω ∈ {ω ∈ F \ {φ} | Disjoint (Set.range ω) (Set.range γ)} from
                  ⟨⟨hω, hωφ⟩, hd⟩)).trans Set.subset_union_right
          · exact ((isPreconnected_range (hφ ω hω).continuous).subset_isClopen ⟨hZc, hZo⟩
              (Set.not_disjoint_iff_nonempty_inter.1 hd)).trans Set.subset_union_left
    · -- the first arc meets no other arc
      refine key (F \ {φ}) (Set.range φ) subset_rfl (hφ φ hφF).isOpen_range
        (Or.inl ⟨φ, hφ φ hφF, rfl⟩) (fun ω hω => Set.disjoint_iff_inter_eq_empty.2 ?_) ?_
      · rw [Set.inter_comm]
        exact Set.not_nonempty_iff_eq_empty.1 fun h => hmeet ⟨ω, hω, h⟩
      · refine Set.Subset.antisymm (Set.union_subset
          (Set.subset_biUnion_of_mem (u := fun ω => Set.range ω) hφF)
          (Set.biUnion_subset_biUnion_left Set.sdiff_subset)) ?_
        refine Set.iUnion₂_subset fun ω hω => ?_
        by_cases hωφ : ω = φ
        · exact hωφ ▸ Set.subset_union_left
        · exact (Set.subset_biUnion_of_mem (u := fun ω => Set.range ω)
            (show ω ∈ F \ {φ} from ⟨hω, hωφ⟩)).trans Set.subset_union_right

/-- The union of finitely many open arcs of a Hausdorff space is the union of finitely many
pairwise disjoint open sets, each of them an open arc or a circle. -/
theorem exists_finite_pairwiseDisjoint_of_finite [T2Space X] {F : Set (ℝ → X)} (hF : F.Finite)
    (hφ : ∀ φ ∈ F, IsOpenEmbedding φ) :
    ∃ 𝒞 : Set (Set X), 𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧
      ⋃₀ 𝒞 = ⋃ φ ∈ F, Set.range φ ∧
      ∀ Y ∈ 𝒞, IsOpen Y ∧ ((∃ χ : ℝ → X, IsOpenEmbedding χ ∧ Set.range χ = Y) ∨
        ∃ γ : Circle → X, IsEmbedding γ ∧ Set.range γ = Y) :=
  exists_finite_pairwiseDisjoint_of_ncard F.ncard F hF rfl hφ

end OpenArc
