import Canon.Lemmas.Triangulation.Kuhn
import Canon.Published3.Topology.KuhnTriangulation

/-!
# The Kuhn triangulation of a box

## Main results

* `Published3.Links.kuhnComplex_eq`: the triangulation of the box `[0, N]ⁿ` of the proofs is the
  official one.
-/

namespace Published3.Links

/-- **The Kuhn triangulation of a box.** The two simplicial complexes are equal. -/
theorem kuhnComplex_eq (n N : ℕ) : Kuhn.complex n N = kuhnBox (Fin n) N := by
  ext s
  have hle (v w : Fin n → Fin (N + 1)) :
      (Fin.valEmbedding.trans (Nat.castEmbedding (R := ℤ))).arrowCongrRight v ≤
        (Fin.valEmbedding.trans Nat.castEmbedding).arrowCongrRight w ↔ v ≤ w := by
    simp [Pi.le_def]
  simp only [Kuhn.complex, kuhnBox, kuhnTriangulation, Set.mem_ofPred_eq, Finset.map_nonempty,
    Finset.forall_mem_map, hle, forall_and]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h v hv w hw i => ?_,
    fun h v hv w hw i => ?_⟩
  · have h₁ := h v hv w hw i
    have h₂ := h w hw v hv i
    simp only [Function.Embedding.arrowCongrRight_apply, Function.Embedding.trans_apply,
      Function.comp_apply, Fin.valEmbedding_apply, Nat.castEmbedding_apply]
    rw [abs_le]
    omega
  · have h₁ := h v hv w hw i
    simp only [Function.Embedding.arrowCongrRight_apply, Function.Embedding.trans_apply,
      Function.comp_apply, Fin.valEmbedding_apply, Nat.castEmbedding_apply, abs_le] at h₁
    omega

end Published3.Links
