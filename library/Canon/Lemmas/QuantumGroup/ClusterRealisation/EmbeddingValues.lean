/-
The values of the Schrader–Shapiro embedding and of its tensor square.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingAssembly
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix

/-!
# Values of the embedding of `D_q(𝔟)` in `D_n`
-/

namespace QuantumGroup.ClusterRealisation

open TensorProduct

variable {k : Type*} [Field k] (v : kˣ) (I : {I : k // I * I = -1}) {n : ℕ}

/-- The embedding on a generator. -/
theorem embedding_mk (x : BorelDouble.Gen n) :
    (embedding v I).1 (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) = embeddingGen v I x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ x)

/-- The values of the embedding on the four families of generators. -/
theorem embedding_values (i : Fin n) :
    (embedding v I).1 (BorelDouble.E k (v ^ 2) n i) = imageE v I i ∧
      (embedding v I).1 (BorelDouble.F k (v ^ 2) n i) = imageF v I i ∧
      (embedding v I).1 (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      (embedding v I).1 (BorelDouble.K' k (v ^ 2) n i) = imageK' v i :=
  ⟨embedding_mk v I (.E i), embedding_mk v I (.F i), embedding_mk v I (.K i),
    embedding_mk v I (.K' i)⟩

/-- The embedding is injective where `q = v ^ 2` has `q ^ 4 ≠ 1`. -/
theorem embedding_injective_of_ne (hv : ((v ^ 2 : kˣ) : k) ^ 4 ≠ 1) :
    Function.Injective (embedding (n := n) v I).1 :=
  injective_of_values_of_ne v I.2 hv _ fun i => embedding_values v I i

/-- The embedding is injective where `v` is no root of unity. -/
theorem embedding_injective_of_generic (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    Function.Injective (embedding (n := n) v I).1 :=
  embedding_injective_of_ne v I (by
    rw [Units.val_pow_eq_pow_val, ← pow_mul]
    exact hv _ (by norm_num))

/-- The values of the map with signs for the two `√(-1)` on the four families of generators. -/
theorem signedHom_values (i : Fin n) :
    signedHom v (BorelDouble.E k (v ^ 2) n i) = (1 : k) • pathImage v false i ∧
      signedHom v (BorelDouble.F k (v ^ 2) n i) = (-1 : k) • pathImage v true i.rev ∧
      signedHom v (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      signedHom v (BorelDouble.K' k (v ^ 2) n i) = imageK' v i := by
  have h : ∀ x, signedHom v (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) = signedGen v x :=
    fun x => (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ x)
  exact ⟨(h (.E i)).trans (one_smul k _).symm, (h (.F i)).trans (neg_one_smul k _).symm,
    h (.K i), h (.K' i)⟩

/-- The tensor square of a map on a negated pair: minus the product of the two images in their
factors. -/
theorem toCompletion_tensorEmbedding_neg_tmul (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (x y : BorelDouble k (v ^ 2) n) :
    toCompletion v (tensorEmbedding v ι (-(x ⊗ₜ[k] y))) =
      toCompletion v (-(firstFactor v (ι x) * secondFactor v (ι y))) := by
  rw [map_neg (tensorEmbedding v ι)]
  rfl

end QuantumGroup.ClusterRealisation
