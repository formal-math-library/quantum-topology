/-
Nested blobs.
-/
import Canon.Lemmas.StatementNotions.PLBlobs.Coarsening

/-!
# Nested blobs

Blobs that are pairwise nested are components of stages of one gluing decomposition.

## Main results

* `PLBlob.exists_hasPart_of_isChain`: a gluing decomposition for nested blobs.
-/

open Set PLTopology

namespace PLBlob

variable {k : ℕ} {X : Manifold (k + 1)}

/-- A gluing decomposition can be refined inside its smallest blob. -/
theorem GluingSequence.exists_insert {M : Manifold (k + 1)} (h : GluingSequence M X) {a c : Blob X}
    {P : Finset (Blob X)} (hP : ∀ b ∈ P, h.HasPart b.map) (ha : a ∈ P) (hab : ∀ b ∈ P, a ≤ b)
    (hca : c ≤ a) : ∃ (N : Manifold (k + 1)) (s : GluingSequence N X), s.HasPart c.map ∧
      ∀ b ∈ P, s.HasPart b.map := by
  obtain ⟨r⟩ := exists_coarsening (hP a ha)
  obtain ⟨t, ⟨A, u, ht⟩, htc⟩ := hca
  obtain ⟨N, -, -, s, -, -, -, hs, hs', -⟩ := exists_refinement u r.isSum r.rest
  refine ⟨N, s, ?_, fun b hb => ?_⟩
  · rw [← htc, ← r.rest_comp_i]
    exact hs t ht
  · obtain ⟨d, hd, hdb⟩ | hb' := r.parts b.map (hP b hb)
    · obtain rfl := (hab b hb).antisymm ⟨d, ⟨_, _, hd⟩, hdb⟩
      exact hs' _ (.first r.isSum r.rest_comp_i)
    · exact hs' _ hb'

/-- **Nested blobs** are components of stages of one gluing decomposition. -/
theorem exists_hasPart_of_isChain (Q : Finset (Blob X))
    (hQ : IsChain (· ≤ ·) (Q : Set (Blob X))) :
    ∃ (M : Manifold (k + 1)) (h : GluingSequence M X), ∀ b ∈ Q, h.HasPart b.map := by
  classical
  induction hn : Q.card generalizing Q with
  | zero => exact ⟨X, .homeo (.refl _), by simp [Finset.card_eq_zero.1 hn]⟩
  | succ n ih =>
    have key (P : Finset (Blob X)) (hP : IsChain (· ≤ ·) (P : Set (Blob X))) (h : P.Nonempty) :
        ∃ a ∈ P, ∀ b ∈ P, a ≤ b := by
      obtain ⟨a, ha⟩ := P.exists_minimal h
      exact ⟨a, ha.1, fun b hb => (hP.total ha.1 hb).elim id fun h => (ha.2 hb h)⟩
    obtain ⟨c, hc, hcQ⟩ := key Q hQ (Finset.card_pos.1 (by omega))
    have hP : IsChain (· ≤ ·) (Q.erase c : Set (Blob X)) :=
      hQ.mono (Finset.coe_subset.2 (Finset.erase_subset c Q))
    obtain ⟨M, h, hM⟩ := ih (Q.erase c) hP (by rw [Finset.card_erase_of_mem hc, hn]; rfl)
    obtain h0 | h0 := (Q.erase c).eq_empty_or_nonempty
    · obtain ⟨M, h, hM⟩ := c.isPart_map
      refine ⟨M, h, fun b hb => ?_⟩
      obtain rfl : b = c := by_contra fun hbc => by
        simpa [h0] using Finset.mem_erase.2 ⟨hbc, hb⟩
      exact hM
    · obtain ⟨a, ha, haP⟩ := key _ hP h0
      obtain ⟨N, s, hs, hs'⟩ := h.exists_insert hM ha haP (hcQ a (Finset.mem_of_mem_erase ha))
      refine ⟨N, s, fun b hb => ?_⟩
      obtain rfl | hbc := eq_or_ne b c
      exacts [hs, hs' b (Finset.mem_erase.2 ⟨hbc, hb⟩)]

end PLBlob
