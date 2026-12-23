/-
The rescaled Schrader–Shapiro embeddings and the embedding of the source.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RescaledUnique
import Mathlib.Tactic.Module

/-!
# The rescaled embeddings are the embedding after a rescaling

The generators `E i`, `F i` of the double of a quantum Borel subalgebra can be multiplied by
inverse factors.  A rescaled Schrader–Shapiro embedding is the embedding of the source after such
an automorphism.

## Main results

* `QuantumGroup.BorelDouble.exists_rescaling`: the automorphisms.
* `QuantumGroup.ClusterRealisation.isRescaledEmbedding_iff_embedding`: the comparison.
-/

namespace QuantumGroup

variable {k : Type*} [Field k] {n : ℕ}

namespace BorelDouble

/-- The algebra map that multiplies the `E i` by a unit and the `F i` by its inverse. -/
private theorem exists_rescalingHom (q a : kˣ) : ∃ φ : BorelDouble k q n →ₐ[k] BorelDouble k q n,
    ∀ i, φ (E k q n i) = (a : k) • E k q n i ∧ φ (F k q n i) = ((a⁻¹ : kˣ) : k) • F k q n i ∧
      φ (K k q n i) = K k q n i ∧ φ (K' k q n i) = K' k q n i := by
  let g : Gen n → BorelDouble k q n := fun x => match x with
    | .E i => (a : k) • E k q n i
    | .F i => ((a⁻¹ : kˣ) : k) • F k q n i
    | x => mk k q n (FreeAlgebra.ι k x)
  have hg ⦃x y⦄ (h : Rel k q n x y) : FreeAlgebra.lift k g x = FreeAlgebra.lift k g y := by
    have hm : mk k q n x = mk k q n y := RingQuot.mkAlgHom_rel k h
    cases h <;>
      simp only [map_mul, map_add, map_sub, map_smul, map_pow, map_one, FreeAlgebra.lift_ι_apply, g,
        E, F, smul_mul_assoc, mul_smul_comm, smul_pow, smul_smul, Units.mul_inv, Units.inv_mul,
        one_smul] at hm ⊢
    all_goals first
      | exact hm
      | linear_combination (norm := module) (a : k) • hm
      | linear_combination (norm := module) (a : k) ^ 2 • hm
      | linear_combination (norm := module) (a : k) ^ 3 • hm
      | linear_combination (norm := module) ((a⁻¹ : kˣ) : k) • hm
      | linear_combination (norm := module) ((a⁻¹ : kˣ) : k) ^ 2 • hm
      | linear_combination (norm := module) ((a⁻¹ : kˣ) : k) ^ 3 • hm
  have h (x : Gen n) : RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, hg⟩
      (mk k q n (FreeAlgebra.ι k x)) = g x :=
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply g x)
  exact ⟨_, fun i => ⟨h (.E i), h (.F i), h (.K i), h (.K' i)⟩⟩

/-- **Rescaling of the generators** `E i` by a unit and of the `F i` by its inverse is an
automorphism of the double. -/
theorem exists_rescaling (q a : kˣ) : ∃ φ : BorelDouble k q n ≃ₐ[k] BorelDouble k q n,
    ∀ i, φ (E k q n i) = (a : k) • E k q n i ∧ φ (F k q n i) = ((a⁻¹ : kˣ) : k) • F k q n i ∧
      φ (K k q n i) = K k q n i ∧ φ (K' k q n i) = K' k q n i := by
  have hcomp (a b : kˣ) (h : b * a = 1) {φ ψ : BorelDouble k q n →ₐ[k] BorelDouble k q n}
      (hφ : ∀ i, φ (E k q n i) = (a : k) • E k q n i ∧
        φ (F k q n i) = ((a⁻¹ : kˣ) : k) • F k q n i ∧
          φ (K k q n i) = K k q n i ∧ φ (K' k q n i) = K' k q n i)
      (hψ : ∀ i, ψ (E k q n i) = (b : k) • E k q n i ∧
        ψ (F k q n i) = ((b⁻¹ : kˣ) : k) • F k q n i ∧
          ψ (K k q n i) = K k q n i ∧ ψ (K' k q n i) = K' k q n i) :
      φ.comp ψ = AlgHom.id k _ := by
    obtain rfl := eq_inv_of_mul_eq_one_left h
    refine algHom_ext_of_EFK fun i => ?_
    simp [hφ i, hψ i, smul_smul]
  obtain ⟨φ, hφ⟩ := exists_rescalingHom (n := n) q a
  obtain ⟨ψ, hψ⟩ := exists_rescalingHom (n := n) q a⁻¹
  exact ⟨.ofAlgHom φ ψ (hcomp a a⁻¹ (by simp) hφ hψ) (hcomp a⁻¹ a (by simp) hψ hφ), hφ⟩

end BorelDouble

/-- **The rescaled embeddings are the Schrader–Shapiro embedding after a rescaling** of the
generators: with a square root `I` of `-1` in the field, those with the factor `c` are the embedding
after the automorphism that multiplies the `E i` by `c / I` and the `F i` by `I / c`. -/
theorem ClusterRealisation.isRescaledEmbedding_iff_embedding {v c : kˣ}
    (hv : ((v ^ 2 : kˣ) : k) ^ 4 ≠ 1) (I : {I : k // I * I = -1})
    {ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n} :
    IsRescaledEmbedding v c ι ↔ ∃ φ : BorelDouble k (v ^ 2) n ≃ₐ[k] BorelDouble k (v ^ 2) n,
      (∀ i, φ (BorelDouble.E k (v ^ 2) n i) = ((c : k) / I) • BorelDouble.E k (v ^ 2) n i ∧
        φ (BorelDouble.F k (v ^ 2) n i) = ((I : k) / c) • BorelDouble.F k (v ^ 2) n i ∧
        φ (BorelDouble.K k (v ^ 2) n i) = BorelDouble.K k (v ^ 2) n i ∧
        φ (BorelDouble.K' k (v ^ 2) n i) = BorelDouble.K' k (v ^ 2) n i) ∧
      ι = (embedding v I).1.comp φ := by
  have hI : (I : k) ≠ 0 := fun h => by simpa [h] using I.2
  have hc := c.ne_zero
  have key {φ : BorelDouble k (v ^ 2) n ≃ₐ[k] BorelDouble k (v ^ 2) n}
      (hφ : ∀ i, φ (BorelDouble.E k (v ^ 2) n i) = ((c : k) / I) • BorelDouble.E k (v ^ 2) n i ∧
        φ (BorelDouble.F k (v ^ 2) n i) = ((I : k) / c) • BorelDouble.F k (v ^ 2) n i ∧
        φ (BorelDouble.K k (v ^ 2) n i) = BorelDouble.K k (v ^ 2) n i ∧
        φ (BorelDouble.K' k (v ^ 2) n i) = BorelDouble.K' k (v ^ 2) n i) :
      IsRescaledEmbedding v c ((embedding v I).1.comp φ.toAlgHom) := by
    refine ⟨(embedding_injective_of_ne v I hv).comp φ.injective, fun i => ?_⟩
    obtain ⟨hE, -, hK, hK'⟩ := embedding_values v I i
    obtain ⟨-, hF, -⟩ := embedding_values v I i.rev
    have hI' : (I : k) * I = -1 := I.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (embedding v I).1 (φ _) = _
      rw [(hφ i).1, map_smul, hE, imageE, smul_smul, div_mul_cancel₀ _ hI]
    · change (embedding v I).1 (φ _) = _
      rw [(hφ i.rev).2.1, map_smul, hF, imageF, smul_smul, Fin.rev_rev]
      congr 1
      rw [Units.val_inv_eq_inv_val]
      field_simp
      linear_combination hI'
    · exact (congrArg (embedding v I).1 (hφ i).2.2.1).trans hK
    · exact (congrArg (embedding v I).1 (hφ i).2.2.2).trans hK'
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := BorelDouble.exists_rescaling (n := n) (v ^ 2) (c / Units.mk0 (I : k) hI)
    have hφ' (i : Fin n) :
        φ (BorelDouble.E k (v ^ 2) n i) = ((c : k) / I) • BorelDouble.E k (v ^ 2) n i ∧
          φ (BorelDouble.F k (v ^ 2) n i) = ((I : k) / c) • BorelDouble.F k (v ^ 2) n i ∧
          φ (BorelDouble.K k (v ^ 2) n i) = BorelDouble.K k (v ^ 2) n i ∧
          φ (BorelDouble.K' k (v ^ 2) n i) = BorelDouble.K' k (v ^ 2) n i := by
      simpa [div_eq_mul_inv] using hφ i
    exact ⟨φ, hφ', (existsUnique_isRescaledEmbedding v c hv).unique h (key hφ')⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact key hφ

end QuantumGroup
