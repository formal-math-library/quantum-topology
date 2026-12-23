import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRFactorisation

/-!
# Expansion of the dilogarithms of sums into one dilogarithm per term

If the terms of a list `q`-commute, each earlier one past each later one by `q⁻²`, the quantum
dilogarithm of their sum is the product of their dilogarithms, in the order of the list. With
each raising generator a sum of such terms, the factor of each letter in
`QuasiRFactorisation.wordProd` splits into one factor for each pair of a term and the letter.
-/

open PowerSeries NoncommutativeDilog

namespace QuasiRFactorisation

variable {k : Type*} [Field k] {q : k} {A : Type*} [Ring A] [Algebra k A]

/-- The sum of a list that each member `q`-commutes past is passed with the same scalar. -/
theorem sum_mul_of_comm {R : Type*} [Ring R] [Algebra k R] {u : R} {c : k} :
    ∀ {l : List R}, (∀ v ∈ l, v * u = c • (u * v)) → l.sum * u = c • (u * l.sum) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons v l ih =>
    intro h
    rw [List.sum_cons, add_mul, mul_add, smul_add, h v List.mem_cons_self,
      ih fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- The quantum dilogarithm of the sum of a `q`-commuting list is the product of the quantum
dilogarithms of its members. -/
theorem dilog_list_sum (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) :
    ∀ {l : List A⟦X⟧}, (∀ u ∈ l, constantCoeff u = 0) →
      (l.Pairwise fun u v => v * u = q ^ 2 • (u * v)) →
      dilog q l.sum = (l.map (dilog q)).prod := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons u l ih =>
    intro h0 hp
    have hl0 : ∀ v ∈ l, constantCoeff v = 0 := fun v hv => h0 v (List.mem_cons_of_mem _ hv)
    rw [List.pairwise_cons] at hp
    rw [List.sum_cons, List.map_cons, List.prod_cons, ← ih hl0 hp.2,
      dilog_add hq (h0 u List.mem_cons_self)
        (by rw [map_list_sum]; exact List.sum_eq_zero (by simpa using hl0))
        (sum_mul_of_comm hp.1)]

/-- If each raising generator is the sum of a list of terms, each earlier one of which passes
each later one by `q⁻²`, the product over the letters of a word splits into one factor for each
term of the generator of a letter. -/
theorem wordProd_expand (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) {E : ℕ → A⟦X⟧}
    {W : ℕ → List A⟦X⟧} (hE : ∀ i, E i = (W i).sum) {l : List (ℕ × A⟦X⟧)}
    (hl : ∀ p ∈ l, constantCoeff p.2 = 0)
    (hc : ∀ p ∈ l, ∀ w ∈ W p.1, Commute p.2 w)
    (hyy : ∀ p ∈ l, (W p.1).Pairwise fun u v => v * u = q ^ 2 • (u * v)) :
    wordProd q E l = (l.flatMap fun p => (W p.1).map fun w => dilog q (-(w * p.2))).prod := by
  induction l with
  | nil => simp [wordProd]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    rw [wordProd, List.map_cons, List.prod_cons, ← wordProd, List.flatMap_cons, List.prod_append,
      ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
        (fun r hr => hc r (List.mem_cons_of_mem _ hr))
        (fun r hr => hyy r (List.mem_cons_of_mem _ hr))]
    congr 1
    have e : -(E p.1 * p.2) = ((W p.1).map fun w => -(w * p.2)).sum := by
      rw [hE]
      induction W p.1 with
      | nil => simp
      | cons w ws ihw =>
        rw [List.sum_cons, List.map_cons, List.sum_cons, ← ihw, add_mul, neg_add]
    rw [e, dilog_list_sum hq, List.map_map]
    · rfl
    · intro u hu
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hu
      rw [map_neg, map_mul, hp, mul_zero, neg_zero]
    · rw [List.pairwise_map]
      refine (hyy p List.mem_cons_self).imp_of_mem fun {u v} hu hv huv => ?_
      rw [neg_mul_neg_of_comm (k := k) (hc p List.mem_cons_self v hv).symm
        (hc p List.mem_cons_self u hu).symm huv (b := 1) (by rw [one_smul]), mul_one]

end QuasiRFactorisation
