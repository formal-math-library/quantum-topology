import Canon.Lemmas.SatakeTheory.Braiding.Flip

/-!
# Exchanges of a simple comodule with itself

An exchange of the factors of tensor products of comodules exchanges the factors of the square of a
simple comodule, perhaps with a sign.

## Main results

* `SatakeTheory.IsExchange.lin_eq_or_neg`
-/

open CategoryTheory MonoidalCategory FDComod
open scoped TensorProduct

universe u

namespace SatakeTheory.IsExchange

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [HopfAlgebra k A]
  {c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M}

/-- **An exchange of a simple comodule with itself** is the exchange of vectors up to a sign. -/
theorem lin_eq_or_neg (hc : IsExchange c) (hA : ∀ M : FDComod k A, IsActSemisimple M)
    (V : FDComod k A) [Simple V] : (∀ v w : V, lin c V V (v ⊗ₜ[k] w) = w ⊗ₜ[k] v) ∨
      ∀ v w : V, lin c V V (v ⊗ₜ[k] w) = -(w ⊗ₜ[k] v) := by
  have : Nontrivial V := Module.finrank_pos_iff.1 (finrank_ne_zero_of_simple V).bot_lt
  obtain ⟨χ, hχ⟩ := hc.exists_part_ne_bot V
  obtain ⟨z, rfl⟩ := hc.exists_centralPoint hχ
  let z' : hc.degrees hA := ⟨z, V, hχ⟩
  have htop (v : V) : v ∈ part c (form z) V :=
    ((eq_bot_or_eq_top_of_simple V _ fun θ m hm => act_mem_part hm θ).resolve_left hχ).symm ▸
      Submodule.mem_top
  have h (v w : V) : lin c V V (v ⊗ₜ[k] w) = (hc.pair hA z' z' : k) • w ⊗ₜ[k] v := by
    rw [htop v V w, hc.act_eq_pair_smul hA z' z' (htop w), TensorProduct.smul_tmul']
  have h' := congrArg Units.val (hc.pair_mul_pair hA z' z')
  rcases mul_self_eq_one_iff.1 h' with e | e
  · exact Or.inl fun v w => by rw [h, e, one_smul]
  · exact Or.inr fun v w => by rw [h, e, neg_one_smul]

end SatakeTheory.IsExchange
