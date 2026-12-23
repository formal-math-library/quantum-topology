/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.AutProduct

/-!
# Products of connections of automorphisms

The product of the connections of two automorphisms `θ`, `η` of a string graph is isomorphic, in
the category of connections, to the connection of their composite.

## Main statements

* `SmallIndexSubfactors.nonempty_ofAut_tensor_ofAut_iso`: the isomorphism.
-/

open Matrix CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

variable {K : StringGraph}

/-- The product of the connections of `θ` and `η` is isomorphic to that of an automorphism `ξ`
equal to `θ` followed by `η`. -/
theorem nonempty_ofAut_tensor_ofAut_iso (θ η ξ : K.V ≃ K.V)
    (hθ : ∀ a b, K.adj (θ a) (θ b) ↔ K.adj a b) (hθs : ∀ a, K.start (θ a) ↔ K.start a)
    (hθμ : ∀ a, K.μ (θ a) = K.μ a) (hη : ∀ a b, K.adj (η a) (η b) ↔ K.adj a b)
    (hηs : ∀ a, K.start (η a) ↔ K.start a) (hημ : ∀ a, K.μ (η a) = K.μ a)
    (hξ : ∀ a b, K.adj (ξ a) (ξ b) ↔ K.adj a b) (hξs : ∀ a, K.start (ξ a) ↔ K.start a)
    (hξμ : ∀ a, K.μ (ξ a) = K.μ a) (hcomp : ∀ a, η (θ a) = ξ a) :
    Nonempty (MonoidalCategoryStruct.tensorObj (C := ConnCat K)
      (Connection.ofAut θ hθ hθs hθμ) (Connection.ofAut η hη hηs hημ) ≅
        (Connection.ofAut ξ hξ hξs hξμ : ConnCat K)) := by
  set γ := (Connection.ofAut θ hθ hθs hθμ).comp (Connection.ofAut η hη hηs hημ) with hγ
  set γ' := Connection.ofAut ξ hξ hξs hξμ with hγ'
  have hmid : ∀ p : γ.E, θ p.1.1 = p.1.2 := fun p => p.2
  let edge : K.V → γ.E := fun a => ⟨(a, θ a), rfl⟩
  have hedge : ∀ p : γ.E, edge p.1.1 = p := fun p => Subtype.ext (Prod.ext rfl (hmid p))
  have hW : ∀ p q : γ.E, γ.W p q = γ'.W p.1.1 q.1.1 := fun p q => by
    change (if K.adj p.1.1 q.1.1 then (1 : ℂ) else 0) * (if K.adj p.1.2 q.1.2 then 1 else 0) =
      if K.adj p.1.1 q.1.1 then 1 else 0
    rw [← hmid p, ← hmid q]
    by_cases h : K.adj p.1.1 q.1.1
    · rw [if_pos h, if_pos ((hθ _ _).2 h), mul_one]
    · rw [if_neg h, zero_mul]
  let e : K.V ≃ γ.E :=
    { toFun := edge, invFun := fun p => p.1.1, left_inv := fun _ => rfl, right_inv := hedge }
  let c : Matrix γ'.E γ.E ℂ := Matrix.of fun (v : K.V) p => if p.1.1 = v then 1 else 0
  let c' : Matrix γ.E γ'.E ℂ := Matrix.of fun p (v : K.V) => if p.1.1 = v then 1 else 0
  have ht : ∀ p : γ.E, γ'.t p.1.1 = γ.t p := fun p => by
    change ξ p.1.1 = η p.1.2
    rw [← hmid p, hcomp]
  have hsum : ∀ (v : K.V) (F : γ.E → ℂ), (∑ p, if p.1.1 = v then F p else 0) = F (edge v) := by
    intro v F
    rw [← e.sum_comp]
    exact (Finset.sum_congr rfl fun w _ => rfl).trans (Finset.sum_ite_eq' Finset.univ v _ |>.trans
      (if_pos (Finset.mem_univ _)))
  have hc : c ∈ Connection.Flat γ γ' := by
    refine ⟨fun v p h => if_neg fun hv : p.1.1 = v => h ⟨hv.symm, hv ▸ ht p⟩,
      Matrix.ext fun v q => ?_⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [c, Matrix.of_apply, hW, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [hsum v fun p => γ'.W p.1.1 q.1.1]
    exact (Finset.sum_ite_eq Finset.univ q.1.1 fun w => γ'.W v w).trans
      (if_pos (Finset.mem_univ _)) |>.symm
  have hc' : c' ∈ Connection.Flat γ' γ := by
    refine ⟨fun p v h => if_neg fun hv : p.1.1 = v => h ⟨hv, hv ▸ (ht p).symm⟩,
      Matrix.ext fun p w => ?_⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [c', Matrix.of_apply, hW, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [hsum w fun q => γ'.W p.1.1 q.1.1]
    exact (Finset.sum_ite_eq Finset.univ p.1.1 fun v => γ'.W v w).trans
      (if_pos (Finset.mem_univ _))
  have hcc' : c * c' = 1 := Matrix.ext fun v w => by
    rw [Matrix.mul_apply]
    simp only [c, c', Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [hsum v fun p => if p.1.1 = w then 1 else 0, Matrix.one_apply]
  have hc'c : c' * c = 1 := Matrix.ext fun p q => by
    rw [Matrix.mul_apply]
    simp only [c, c', Matrix.of_apply, ite_mul, one_mul, zero_mul]
    refine (Finset.sum_ite_eq Finset.univ p.1.1 fun v => if q.1.1 = v then (1 : ℂ) else 0).trans ?_
    rw [if_pos (Finset.mem_univ _), Matrix.one_apply]
    by_cases h : p = q
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg fun h' => h (by rw [← hedge p, ← hedge q, h'])]
  exact ⟨InducedCategory.isoMk (Connection.toSectIsoOfFlat hc hc' hc'c hcc')⟩

end SmallIndexSubfactors
