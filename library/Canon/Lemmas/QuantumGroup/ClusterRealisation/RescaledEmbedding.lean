/-
Maps of the Drinfeld double with the rescaled Schrader–Shapiro values are embeddings.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingAssembly
import Canon.QuantumGroup.ClusterRealisation.Embedding.Rescaled

/-!
# Recognising rescaled Schrader–Shapiro embeddings
-/

namespace QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- A map with the signs `1` and `-1` in front of the path sums is the embedding rescaled by `1`,
where `v` is no root of unity. -/
theorem isRescaledEmbedding_one_of_values [NeZero n] (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = -pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i) : IsRescaledEmbedding v 1 ι := by
  have h : ∀ j : ℕ, 0 < j → ((v ^ 2 : kˣ) : k) ^ j ≠ 1 := fun j hj => by
    rw [Units.val_pow_eq_pow_val, ← pow_mul]; exact hv _ (by omega)
  refine ⟨(embedding_of_hom (h 2 two_pos) (fun e => h 4 (by norm_num) ?_) ι hι).1, fun i => ?_⟩
  · linear_combination (((v ^ 2 : kˣ) : k) ^ 2 - 1) * e
  · obtain ⟨hE, hF, hK⟩ := image_values ι hι i
    exact ⟨by simp [hE], by simp [hF], hK⟩

end QuantumGroup.ClusterRealisation
