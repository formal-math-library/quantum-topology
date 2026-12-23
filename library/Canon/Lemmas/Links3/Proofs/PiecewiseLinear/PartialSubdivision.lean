/-
Starring the faces of a complex gives its barycentric subdivision.
-/
import Canon.Bridge.Proofs.Stellar.StarFace
import Canon.DefectTQFT.Orbifold.DualStratification

/-!
# Partial subdivisions and the barycentric subdivision

The partial subdivision of a simplicial complex along a family `D` of its faces is the complex in
which the members of `D` have been starred.  It is the barycentric subdivision exactly when `D`
contains every face with at least two vertices.  The complexes of the two notions differ by the
empty face, which only the first one has.

## Main results

* `Published3.Links.partialSubdivision_eq_image_barycentricSubdivision`: for any names of the new
  vertices.
* `Published3.Links.partialSubdivision_eq_barycentricSubdivision_iff`: the families `D` which give
  the barycentric subdivision.
-/

open Set Canon.Stellar

namespace Published3.Links

variable {U V : Type*} [DecidableEq U]

/-- **Starring all faces.**  Let `D` be a family of faces of `K` that contains every face with at
least two vertices.  Starring the members of `D`, with the new vertex of a face `τ` named `f τ` and
the old vertex `v` named `f {v}`, gives the barycentric subdivision of `K`, with its vertices
renamed by `f`. -/
theorem partialSubdivision_eq_image_barycentricSubdivision (K : PreAbstractSimplicialComplex V)
    {base : V → U} {f : Finset V → U} (hf : ∀ v, f {v} = base v) {D : Set (Finset V)}
    (hD : D ⊆ K.faces) (hD' : ∀ τ ∈ K.faces, 2 ≤ τ.card → τ ∈ D) :
    partialSubdivision (insert ∅ K.faces) base f D =
      insert ∅ (Finset.image f '' (DefectTQFT.barycentricSubdivision K).faces) := by
  classical
  have hne : ∀ τ ∈ K.faces, τ.Nonempty := fun τ hτ => K.isRelLowerSet_faces.prop_of_mem hτ
  ext t
  constructor
  · rintro ⟨s, C, hs, hsD, hC, hcomp, hlt, rfl⟩
    rcases hs with rfl | hs
    · rcases C.eq_empty_or_nonempty with rfl | hC'
      · exact Or.inl (by simp)
      · exact Or.inr ⟨C, ⟨hC', fun τ hτ => hD (hC hτ), hcomp⟩, by simp⟩
    · have hcard : s.card = 1 := by
        have h1 := (hne s hs).card_pos
        have h2 : ¬ 2 ≤ s.card := fun h => hsD (hD' s hs h)
        omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard
      refine Or.inr ⟨insert {v} C, ⟨Finset.insert_nonempty _ _, ?_, ?_⟩, ?_⟩
      · intro τ hτ
        rcases Finset.mem_insert.1 hτ with rfl | hτ
        exacts [hs, hD (hC hτ)]
      · rw [Finset.coe_insert]
        exact IsChain.insert hcomp fun τ hτ _ => Or.inl (hlt τ hτ).1
      · rw [Finset.image_insert, hf, Finset.image_singleton, Finset.singleton_union]
  · rintro (rfl | ⟨c, ⟨-, hc, hchain⟩, rfl⟩)
    · exact ⟨∅, ∅, Or.inl rfl, fun h => (hne _ (hD h)).ne_empty rfl, by simp, by simp, by simp,
        by simp⟩
    · by_cases hall : ∀ τ ∈ c, τ ∈ D
      · exact ⟨∅, c, Or.inl rfl, fun h => (hne _ (hD h)).ne_empty rfl, hall, hchain,
          fun τ hτ => Finset.empty_ssubset.2 (hne τ (hc τ hτ)), by simp⟩
      · push Not at hall
        obtain ⟨s, hs, hsD⟩ := hall
        have hcard : s.card = 1 := by
          have h1 := (hne s (hc s hs)).card_pos
          have h2 : ¬ 2 ≤ s.card := fun h => hsD (hD' s (hc s hs) h)
          omega
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard
        have hlt : ∀ τ ∈ c.erase {v}, {v} ⊂ τ := fun τ hτ => by
          obtain ⟨hτv, hτ⟩ := Finset.mem_erase.1 hτ
          rcases hchain hs hτ hτv.symm with h | h
          · exact Finset.ssubset_iff_subset_ne.2 ⟨h, hτv.symm⟩
          · exact absurd ((Finset.subset_singleton_iff.1 h).resolve_left
              (hne τ (hc τ hτ)).ne_empty) hτv
        refine ⟨{v}, c.erase {v}, Or.inr (hc _ hs), hsD, fun τ hτ => ?_, ?_, hlt, ?_⟩
        · refine hD' τ (hc τ (Finset.mem_of_mem_erase hτ)) ?_
          have := Finset.card_lt_card (hlt τ hτ)
          rwa [Finset.card_singleton] at this
        · exact hchain.mono (by simp)
        · rw [Finset.image_singleton, ← hf, Finset.singleton_union, ← Finset.image_insert,
            Finset.insert_erase hs]

variable [DecidableEq V]

/-- **Which partial subdivisions are barycentric.**  For a family `D` of faces of `K`, the complex
with the members of `D` starred, every new vertex being named by its face, is the barycentric
subdivision of `K` exactly when `D` contains all faces with at least two vertices. -/
theorem partialSubdivision_eq_barycentricSubdivision_iff (K : PreAbstractSimplicialComplex V)
    {D : Set (Finset V)} (hD : D ⊆ K.faces) :
    partialSubdivision (insert ∅ K.faces) (fun v => {v}) id D =
        insert ∅ (DefectTQFT.barycentricSubdivision K).faces ↔
      ∀ τ ∈ K.faces, 2 ≤ τ.card → τ ∈ D := by
  constructor
  · intro h τ hτ hcard
    by_contra hτD
    have ht : τ.image (fun v => ({v} : Finset V)) ∈
        insert ∅ (DefectTQFT.barycentricSubdivision K).faces := by
      rw [← h]
      exact ⟨τ, ∅, Or.inr hτ, hτD, by simp, by simp, by simp, by simp⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    rcases ht with ht | ⟨-, -, ht⟩
    · exact Finset.notMem_empty _ (ht ▸ Finset.mem_image_of_mem _ ha)
    · rcases ht (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb)) (by simpa using hab) with h' | h'
      · exact hab (Finset.mem_singleton.1 (h' (Finset.mem_singleton_self a)))
      · exact hab (Finset.mem_singleton.1 (h' (Finset.mem_singleton_self b))).symm
  · intro hD'
    rw [partialSubdivision_eq_image_barycentricSubdivision K (base := fun v => {v}) (f := id)
      (fun _ => rfl) hD hD']
    simp

end Published3.Links
