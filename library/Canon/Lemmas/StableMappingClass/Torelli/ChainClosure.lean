/-
A normalised subgroup with one bounding pair map of genus one holds the word Torelli group.
-/
import Canon.Lemmas.StableMappingClass.Torelli.FirstHandles
import Canon.Lemmas.StableMappingClass.Torelli.NeighbourGeneration
import Canon.Lemmas.StableMappingClass.Torelli.NormalGeneration
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# From normalisers to the word Torelli group

If every twist on neighbouring handles is a product of checked stages and inverse stages, the
stages generate the stabiliser of the surface word, so a subgroup normalised by them that holds a
conjugate of the bounding pair map of genus one holds all its conjugates.  In genus three or more
these generate the word Torelli group, so such a subgroup contains it.

## Main results

* `StableMappingClass.WordTable.wordTorelli_le_of_normalizer`
* `StableMappingClass.WordTable.conj_mem_triples_of_le`
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

variable {k : ℕ}

/-- A subgroup normalised by stages that give every twist, with a conjugate of the bounding pair
map of genus one, holds the word Torelli group. -/
theorem wordTorelli_le_of_normalizer (hk : 3 ≤ k)
    {as : List (MulAut (FreeGroup (Fin k ⊕ Fin k)))}
    {M : Subgroup (MulAut (FreeGroup (Fin k ⊕ Fin k)))} {N : List (List ℕ)}
    (hN : ∀ s < N.length, program (withInverses as) (N.getD s []) ∈ Subgroup.normalizer (M : Set _))
    (htw : ∀ φ ∈ twistAuts k, ∃ γ : List ℕ, (∀ i ∈ γ, i < 2 * N.length) ∧
      program (withInverses as) (stageProduct N γ) = φ)
    {σ : MulAut (FreeGroup (Fin k ⊕ Fin k))} (hσ : σ ∈ wordStabilizer k)
    (hx : σ * (Torelli.bpMap 0 1 (by omega : 1 < k) : MulAut (Torelli.HandleFree k)) * σ⁻¹ ∈ M) :
    Johnson.wordTorelli k ≤ M := by
  have hΓ : wordStabilizer k ≤ Subgroup.normalizer (M : Set _) := by
    refine (Torelli.wordStabilizer_le_closure_neighbourExtensions (by omega)).trans
      ((Subgroup.closure_le _).2 fun φ hφ => ?_)
    obtain ⟨U, hU, β, hβ, rfl⟩ : ∃ U, Handles.IsNeighbours U ∧
        ∃ β ∈ twistPairs.map TablePair.aut, Handles.ext U β = φ := by
      simpa [Handles.neighbourExtensions] using hφ
    obtain ⟨γ, hγ, he⟩ := htw (Handles.ext U β)
      (List.mem_flatMap.2 ⟨U, mem_neighbourList hU, List.mem_map_of_mem hβ⟩)
    rw [← he]
    exact program_stageProduct_mem_normalizer hN hγ
  rw [← Torelli.closure_conjugates_bpMap_eq hk, Subgroup.closure_le]
  rintro _ ⟨τ, hτ, rfl⟩
  have hnorm := hΓ (mul_mem hτ (inv_mem hσ))
  have := (Subgroup.mem_normalizer_iff.1 hnorm _).1 hx
  simpa [mul_assoc] using this

/-- Conjugates of the seed along triples lie in the word Torelli group. -/
theorem triples_conjugateSet_le (W : List (List ℕ)) :
    Handles.triples k (conjugateSet W) ≤ Johnson.wordTorelli k := by
  rw [Handles.triples, Subgroup.closure_le]
  intro z hz
  obtain ⟨T, _, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩ := Set.mem_iUnion.1 hz
  have hk : 3 ≤ k := by
    have := Fintype.card_le_of_injective T T.injective
    simpa using this
  obtain ⟨σ, hσ, hext⟩ := Handles.exists_conj_ext_eq hk T
  rw [SetLike.mem_coe, hext, map_mul, map_mul, map_inv, seedPair_aut,
    Torelli.ext_firstHandles_bpMap hk (by omega : 1 < 3)]
  exact Johnson.conj_mem_wordTorelli hσ (Johnson.conj_mem_wordTorelli
    (Handles.ext_mem_wordStabilizer _ (program_mem withInverses_blockAuts_mem w))
    (Johnson.bpMap_mem_wordTorelli 0 1 _))

/-- When the triples generate the word Torelli group, they are invariant under the twists. -/
theorem conj_mem_triples_of_le {W : List (List ℕ)}
    (hle : Johnson.wordTorelli k ≤ Handles.triples k (conjugateSet W)) {U : Fin 2 ↪o Fin k}
    {β : MulAut (FreeGroup (Fin 2 ⊕ Fin 2))} (hβ : β ∈ twistPairs.map TablePair.aut)
    {y : MulAut (FreeGroup (Fin k ⊕ Fin k))} (hy : y ∈ Handles.triples k (conjugateSet W)) :
    Handles.ext U β * y * (Handles.ext U β)⁻¹ ∈ Handles.triples k (conjugateSet W) ∧
      (Handles.ext U β)⁻¹ * y * Handles.ext U β ∈ Handles.triples k (conjugateSet W) := by
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hβ
  have hU := Handles.ext_mem_wordStabilizer U (twistPairs_mem hP)
  have hy' := triples_conjugateSet_le W hy
  refine ⟨hle (Johnson.conj_mem_wordTorelli hU hy'), hle ?_⟩
  simpa using Johnson.conj_mem_wordTorelli (inv_mem hU) hy'

end StableMappingClass.WordTable
