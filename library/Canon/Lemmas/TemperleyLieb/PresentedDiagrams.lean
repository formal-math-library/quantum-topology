/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Lemmas.TemperleyLieb.PresentedAlgebra

/-!
# The algebra of diagrams and the presented Temperley–Lieb algebra

## Main results

* `TemperleyLiebB.PresentedTL.exists_algEquiv_TL`: the algebra given by generators and relations is
  the algebra of planar diagrams on `n` strands.
-/

namespace TemperleyLiebB.PresentedTL

universe u

/-- **The presented algebra is the algebra of diagrams.**  Generators correspond to the diagrams
that join two neighbouring points on either side. -/
theorem exists_algEquiv_TL (k : Type u) [CommRing k] (τ : k) (n : ℕ) :
    ∃ φ : PresentedTL k τ n ≃ₐ[k] TL k τ n,
      ∀ i : Fin (n - 1), φ (gen k τ n i) = TL.gen k τ (i : ℕ) (Nat.add_lt_of_lt_sub i.2) := by
  obtain ⟨f, hf⟩ := exists_algHom (k := k) (τ := τ) (n := n)
    (fun i : Fin (n - 1) ↦ TL.gen k τ (i : ℕ) (Nat.add_lt_of_lt_sub i.2))
    (fun i ↦ TL.gen_mul_self _ _)
    (fun i j h ↦ TL.gen_mul_gen_mul_gen _ _ _ _ (h.imp Eq.symm Eq.symm))
    fun i j h ↦ TL.gen_mul_gen_comm _ _ _ h
  let a (i : ℕ) : PresentedTL k τ n := if hi : i < n - 1 then gen k τ n ⟨i, hi⟩ else 0
  have ha {i : ℕ} (hi : i + 1 < n) : a i = gen k τ n ⟨i, Nat.lt_sub_of_add_lt hi⟩ := dif_pos _
  obtain ⟨g, hg⟩ := TL.exists_algHom_of_relations (k := k) (δ := τ) (n := n) a
    (fun i hi ↦ by rw [ha hi, gen_mul_self])
    (fun i j hi hj h ↦ by
      rw [ha hi, ha hj, gen_mul_gen_mul_gen _ _ (h.symm.imp Eq.symm Eq.symm)])
    fun i j hi hj h ↦ by rw [ha hi, ha hj, gen_mul_gen_comm _ _ h]
  refine ⟨.ofAlgHom f g ?_ ?_, hf⟩
  · refine AlgHom.ext_of_adjoin_eq_top TL.adjoin_gen_eq_top ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [AlgHom.comp_apply, hg i hi, ha hi, hf, AlgHom.id_apply]
  · refine algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, hf, hg _ _, ha (Nat.add_lt_of_lt_sub i.2), AlgHom.id_apply]

end TemperleyLiebB.PresentedTL
