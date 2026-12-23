/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorNetwork.Network

/-!
# Networks with free legs

In a network with boundary some triangles are used once only, and the other end of such a leg
carries a fixed weight of the states.

* `TensorNetwork.prodFactors`, `TensorNetwork.sum_prod_factors_eq`: a product of factors in
  which, for every triangle, one factor is linear in the vector and one in the covector, the
  others being constant in them, has the same contraction in every dual pair of families.
* `TensorNetwork.sum_mul_prod_congr`: the weights of the states at the free legs may be exchanged
  one leg at a time.
-/

open scoped BigOperators

namespace TensorNetwork

section Factors

variable {k : Type*} [CommRing k] {T N : Type*} {X Y : T → Type*}
  [∀ t, AddCommGroup (X t)] [∀ t, Module k (X t)] [∀ t, AddCommGroup (Y t)] [∀ t, Module k (Y t)]
  [Fintype T] [hT : DecidableEq T] [Fintype N]

/-- The product of a family of factors of which, for every triangle, one is linear in the vector
and one in the covector, the others being constant in them, as a multilinear map. -/
def prodFactors (g : N → (∀ t, X t) → (∀ t, Y t) → k)
    (hX : ∀ t, ∃ n, (∀ x y, IsLinearMap k fun v => g n (Function.update x t v) y) ∧
      ∀ m, m ≠ n → ∀ x y v, g m (Function.update x t v) y = g m x y)
    (hY : ∀ t, ∃ n, (∀ x y, IsLinearMap k fun w => g n x (Function.update y t w)) ∧
      ∀ m, m ≠ n → ∀ x y w, g m x (Function.update y t w) = g m x y) :
    MultilinearMap k X (MultilinearMap k Y k) where
  toFun x :=
    { toFun := fun y => ∏ n, g n x y
      map_update_add' := by
        intro inst y t a b
        cases Subsingleton.elim inst hT
        let := Classical.decEq N
        obtain ⟨n, hn, hm⟩ := hY t
        exact (isLinearMap_prod_of_unique (fun m w => g m x (Function.update y t w)) n (hn x y)
          fun m h w w' => by rw [hm m h, hm m h]).map_add a b
      map_update_smul' := by
        intro inst y t c a
        cases Subsingleton.elim inst hT
        let := Classical.decEq N
        obtain ⟨n, hn, hm⟩ := hY t
        exact (isLinearMap_prod_of_unique (fun m w => g m x (Function.update y t w)) n (hn x y)
          fun m h w w' => by rw [hm m h, hm m h]).map_smul c a }
  map_update_add' := by
    intro inst x t a b
    cases Subsingleton.elim inst hT
    let := Classical.decEq N
    ext y
    obtain ⟨n, hn, hm⟩ := hX t
    exact (isLinearMap_prod_of_unique (fun m v => g m (Function.update x t v) y) n (hn x y)
      fun m h v v' => by rw [hm m h, hm m h]).map_add a b
  map_update_smul' := by
    intro inst x t c a
    cases Subsingleton.elim inst hT
    let := Classical.decEq N
    ext y
    obtain ⟨n, hn, hm⟩ := hX t
    exact (isLinearMap_prod_of_unique (fun m v => g m (Function.update x t v) y) n (hn x y)
      fun m h v v' => by rw [hm m h, hm m h]).map_smul c a

/-- The contraction of such a product does not depend on the dual pairs of families. -/
theorem sum_prod_factors_eq (g : N → (∀ t, X t) → (∀ t, Y t) → k)
    (hX : ∀ t, ∃ n, (∀ x y, IsLinearMap k fun v => g n (Function.update x t v) y) ∧
      ∀ m, m ≠ n → ∀ x y v, g m (Function.update x t v) y = g m x y)
    (hY : ∀ t, ∃ n, (∀ x y, IsLinearMap k fun w => g n x (Function.update y t w)) ∧
      ∀ m, m ≠ n → ∀ x y w, g m x (Function.update y t w) = g m x y)
    (p : ∀ t, X t →ₗ[k] Y t →ₗ[k] k)
    {ι ι' : T → Type*} [∀ t, Fintype (ι t)] [∀ t, Fintype (ι' t)]
    (b : ∀ t, ι t → X t) (b' : ∀ t, ι t → Y t) (c : ∀ t, ι' t → X t) (c' : ∀ t, ι' t → Y t)
    (hb : ∀ t, IsDualPair (p t) (b t) (b' t)) (hc : ∀ t, IsDualPair (p t) (c t) (c' t)) :
    ∑ s : ∀ t, ι t, ∏ n, g n (fun t => b t (s t)) (fun t => b' t (s t)) =
      ∑ m : ∀ t, ι' t, ∏ n, g n (fun t => c t (m t)) (fun t => c' t (m t)) :=
  sum_dualPair_eq p (prodFactors g hX hY) b b' c c' hb hc

end Factors

section Exchange

variable {k : Type*} [CommRing k] {T : Type*} [Fintype T] [DecidableEq T]
  {ι : T → Type*} [∀ t, Fintype (ι t)]

/-- The weights of the states at single triangles may be exchanged when, for each triangle and
all states of the others, the weighted sum over the states of that triangle is kept. -/
theorem sum_mul_prod_congr (G : (∀ t, ι t) → k) (h h' : ∀ t, ι t → k)
    (H : ∀ t s, ∑ i, h t i * G (Function.update s t i) =
      ∑ i, h' t i * G (Function.update s t i)) :
    ∑ s : ∀ t, ι t, G s * ∏ t, h t (s t) = ∑ s : ∀ t, ι t, G s * ∏ t, h' t (s t) := by
  suffices key : ∀ A : Finset T, ∑ s : ∀ t, ι t, G s * ∏ t, h t (s t) =
      ∑ s : ∀ t, ι t, G s * ∏ t, (if t ∈ A then h' t (s t) else h t (s t)) by
    simpa using key Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert t₀ A ht₀ ih =>
    rw [ih]
    have hsplit : ∀ (w : ι t₀ → k) (s : ∀ t, ι t),
        ∏ t, (if t = t₀ then w (s t₀) else if t ∈ A then h' t (s t) else h t (s t)) =
          w (s t₀) * ∏ t ∈ Finset.univ.erase t₀, if t ∈ A then h' t (s t) else h t (s t) := by
      intro w s
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀), if_pos rfl]
      exact congrArg _ (Finset.prod_congr rfl fun t ht => if_neg (Finset.ne_of_mem_erase ht))
    have e1 : ∀ s : ∀ t, ι t, ∏ t, (if t ∈ A then h' t (s t) else h t (s t)) =
        h t₀ (s t₀) * ∏ t ∈ Finset.univ.erase t₀, if t ∈ A then h' t (s t) else h t (s t) := by
      intro s
      rw [← hsplit]
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases htt : t = t₀
      · subst htt
        rw [if_neg ht₀, if_pos rfl]
      · rw [if_neg htt]
    have e2 : ∀ s : ∀ t, ι t, ∏ t, (if t ∈ insert t₀ A then h' t (s t) else h t (s t)) =
        h' t₀ (s t₀) * ∏ t ∈ Finset.univ.erase t₀, if t ∈ A then h' t (s t) else h t (s t) := by
      intro s
      rw [← hsplit]
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases htt : t = t₀
      · subst htt
        rw [if_pos (Finset.mem_insert_self _ _), if_pos rfl]
      · rw [if_neg htt]
        simp [Finset.mem_insert, htt]
    simp only [e1, e2]
    set R : (∀ t, ι t) → k := fun s => ∏ t ∈ Finset.univ.erase t₀,
      if t ∈ A then h' t (s t) else h t (s t) with hR
    let ρ : (∀ t : {t // t ≠ t₀}, ι t) → ι t₀ → ∀ t, ι t :=
      fun r i => (Equiv.piSplitAt t₀ ι).symm (i, r)
    have hsum : ∀ F : (∀ t, ι t) → k, ∑ s, F s = ∑ r, ∑ i, F (ρ r i) := by
      intro F
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact (Equiv.sum_comp (Equiv.piSplitAt t₀ ι).symm F).symm
    rw [hsum, hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases isEmpty_or_nonempty (ι t₀) with hι | ⟨⟨i₀⟩⟩
    · simp
    · have hρ : ∀ i, ρ r i = Function.update (ρ r i₀) t₀ i := by
        intro i
        funext t
        by_cases htt : t = t₀
        · subst htt
          simp [ρ, Equiv.piSplitAt]
        · simp [ρ, Equiv.piSplitAt, htt]
      have hval : ∀ i, ρ r i t₀ = i := fun i => by simp [ρ, Equiv.piSplitAt]
      have hconst : ∀ i, R (ρ r i) = R (ρ r i₀) := by
        intro i
        simp only [hR]
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [hρ i, Function.update_of_ne (Finset.ne_of_mem_erase ht)]
      have hre : ∀ w : ι t₀ → k, ∑ i, G (ρ r i) * (w (ρ r i t₀) * R (ρ r i)) =
          (∑ i, w i * G (Function.update (ρ r i₀) t₀ i)) * R (ρ r i₀) := by
        intro w
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hval, hconst, ← hρ]
        ring
      show ∑ i, G (ρ r i) * (h t₀ (ρ r i t₀) * R (ρ r i)) =
        ∑ i, G (ρ r i) * (h' t₀ (ρ r i t₀) * R (ρ r i))
      rw [hre, hre, H]

end Exchange

end TensorNetwork
