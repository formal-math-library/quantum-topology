/-
Characters of the weight modules of quantum `sl₂` and the Clebsch–Gordan rule.
-/
import Canon.Lemmas.QuantumSl2.Semisimple

/-!
# Characters and the Clebsch–Gordan rule for quantum `sl₂`

In a decomposition of a weight module into modules `V_n`, the number of basis vectors of each
weight is the sum of these numbers for the summands.  Hence the number of summands `V_N` is the
number of basis vectors of weight `N` minus the number of basis vectors of weight `N + 2`: the
weights determine the decomposition.  Counting the weights of `V_i ⊗ V_j` gives the
Clebsch–Gordan rule `V_i ⊗ V_j = ⨁_{l = 0}^{min(i, j)} V_{i + j - 2 l}` when `q` is not a root of
unity.

## Main statements

* `QuantumSl2.WeightModuleB.card_wt_eq_of_decomposition`: the character of a direct sum of
  modules `V_n`.
* `QuantumSl2.WeightModuleB.card_wt_eq_add_of_decomposition`: the multiplicities of a
  decomposition in terms of the weights.
* `QuantumSl2.WeightModuleB.exists_clebschGordan_decomposition`: the Clebsch–Gordan rule.
-/

namespace QuantumSl2

open CategoryTheory QuantumGroup MonoidalCategory

universe u

variable {k : Type u} [Field k] {q : kˣ}

namespace WeightModuleB

/-- If a matrix `B` that preserves integer degrees of the indices has a right inverse, there are
at most as many row indices as column indices in every degree. -/
theorem card_le_of_mul_eq_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (wα : α → ℤ) (wβ : β → ℤ) (A : Matrix β α k) (B : Matrix α β k)
    (hB : ∀ a b, B a b ≠ 0 → wα a = wβ b) (hBA : B * A = 1) (μ : ℤ) :
    Fintype.card {a // wα a = μ} ≤ Fintype.card {b // wβ b = μ} := by
  classical
  let A' : Matrix {b // wβ b = μ} {a // wα a = μ} k := A.submatrix Subtype.val Subtype.val
  let B' : Matrix {a // wα a = μ} {b // wβ b = μ} k := B.submatrix Subtype.val Subtype.val
  have h1 : B' * A' = 1 := by
    ext a a'
    rw [Matrix.mul_apply]
    have h2 : ∑ b : {b // wβ b = μ}, B' a b * A' b a' = ∑ b : β, B a b * A b a' := by
      change ∑ b : {b // wβ b = μ}, B a b * A b a' = _
      have h3 := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun b => wβ b = μ)
        (p := fun b => wβ b = μ) (by simp) (fun b => B a b * A b a')
      refine h3.symm.trans (Finset.sum_filter_of_ne fun b _ hb => ?_)
      rw [← hB a b (left_ne_zero_of_mul hb)]
      exact a.2
    rw [h2, ← Matrix.mul_apply, hBA, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  calc Fintype.card {a // wα a = μ}
      = (1 : Matrix {a // wα a = μ} {a // wα a = μ} k).rank := Matrix.rank_one.symm
    _ = (B' * A').rank := by rw [h1]
    _ ≤ A'.rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card {b // wβ b = μ} := Matrix.rank_le_card_height _

/-- In a decomposition of a weight module into modules `V_n`, the basis vectors of weight `μ`
are as many as the pairs `(j, a)` with `n j - 2 a = μ`: the character of the module is the sum
of the characters of the summands. -/
theorem card_wt_eq_of_decomposition {X : WeightModuleB q} {J : Type} [Fintype J] (n : J → ℕ)
    (u : ∀ j, X ⟶ weylModule q (n j)) (v : ∀ j, weylModule q (n j) ⟶ X)
    (hvu : ∀ j, v j ≫ u j = 𝟙 _) (horth : ∀ i j, i ≠ j → v i ≫ u j = 0)
    (hsum : ∑ j, u j ≫ v j = 𝟙 X) (μ : ℤ) :
    Fintype.card {i // X.wt i = μ} =
      Fintype.card {t : (j : J) × Fin (n j + 1) // (n t.1 : ℤ) - 2 * ((t.2 : ℕ) : ℤ) = μ} := by
  classical
  let A : Matrix ((j : J) × Fin (n j + 1)) X.ι k := fun t i => (u t.1).1 t.2 i
  let B : Matrix X.ι ((j : J) × Fin (n j + 1)) k := fun i t => (v t.1).1 i t.2
  have hA : ∀ t i, A t i ≠ 0 → (n t.1 : ℤ) - 2 * ((t.2 : ℕ) : ℤ) = X.wt i :=
    fun t i h => (u t.1).2.2.2 t.2 i h
  have hB : ∀ i t, B i t ≠ 0 → X.wt i = (n t.1 : ℤ) - 2 * ((t.2 : ℕ) : ℤ) :=
    fun i t h => (v t.1).2.2.2 i t.2 h
  have hBA : B * A = 1 := by
    ext i i'
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    have h1 : (1 : Matrix X.ι X.ι k) = ∑ j, (v j).1 * (u j).1 := by
      have := congrArg Subtype.val hsum
      rw [id_val] at this
      rw [← this]
      change ((∑ j, u j ≫ v j : X ⟶ X) : homSubmodule X X).1 = _
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [h1, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    rfl
  have hAB : A * B = 1 := by
    ext ⟨j, a⟩ ⟨j', a'⟩
    have h1 : (A * B) ⟨j, a⟩ ⟨j', a'⟩ = ((u j).1 * (v j').1) a a' := rfl
    rw [h1]
    by_cases hj : j' = j
    · subst hj
      have h2 : ((u j').1 * (v j').1) a a' = if a = a' then 1 else 0 :=
        (congrFun (congrFun (congrArg Subtype.val (hvu j')) a) a').trans (Matrix.one_apply ..)
      rw [h2, Matrix.one_apply]
      simp
    · have h2 : ((u j).1 * (v j').1) a a' = 0 :=
        congrFun (congrFun (congrArg Subtype.val (horth j' j hj)) a) a'
      rw [h2, Matrix.one_apply_ne]
      intro h
      exact hj (congrArg Sigma.fst h).symm
  exact le_antisymm (card_le_of_mul_eq_one _ _ A B hB hBA μ)
    (card_le_of_mul_eq_one _ _ B A hA hAB μ)

/-- The module `V_m` has one basis vector of weight `N ≥ 0` when `N ≤ m` and `m - N` is even,
and none otherwise. -/
theorem card_weyl_wt (m N : ℕ) :
    Fintype.card {a : Fin (m + 1) // (m : ℤ) - 2 * ((a : ℕ) : ℤ) = N} =
      if N ≤ m ∧ 2 ∣ m - N then 1 else 0 := by
  split_ifs with h
  · obtain ⟨h1, c, hc⟩ := h
    refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨c, by omega⟩, by simp only; omega⟩, ?_⟩
    rintro ⟨a, ha⟩
    refine Subtype.ext (Fin.ext ?_)
    simp only
    omega
  · refine Fintype.card_eq_zero_iff.mpr ⟨?_⟩
    rintro ⟨a, ha⟩
    refine h ⟨by omega, (m - N) / 2, ?_⟩
    have := a.2
    omega

/-- The number of indices of a dependent pair type that satisfy a condition is the sum over the
first components of the numbers of second components that satisfy it. -/
theorem card_subtype_sigma {J : Type} [Fintype J] {β : J → Type} [∀ j, Fintype (β j)]
    (P : ∀ j, β j → Prop) [∀ j, DecidablePred (P j)] :
    Fintype.card {t : (j : J) × β j // P t.1 t.2} = ∑ j, Fintype.card {b : β j // P j b} := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.card_subtype, Finset.card_filter]

/-- In a decomposition of a weight module into modules `V_n`, the number of summands `V_N` is
the number of basis vectors of weight `N` minus the number of basis vectors of weight
`N + 2`. -/
theorem card_wt_eq_add_of_decomposition {X : WeightModuleB q} {J : Type} [Fintype J]
    [DecidableEq J] (n : J → ℕ)
    (u : ∀ j, X ⟶ weylModule q (n j)) (v : ∀ j, weylModule q (n j) ⟶ X)
    (hvu : ∀ j, v j ≫ u j = 𝟙 _) (horth : ∀ i j, i ≠ j → v i ≫ u j = 0)
    (hsum : ∑ j, u j ≫ v j = 𝟙 X) (N : ℕ) :
    Fintype.card {i // X.wt i = (N : ℤ)} =
      Fintype.card {j // n j = N} + Fintype.card {i // X.wt i = (N : ℤ) + 2} := by
  classical
  have e : (N : ℤ) + 2 = ((N + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [card_wt_eq_of_decomposition n u v hvu horth hsum, e,
    card_wt_eq_of_decomposition n u v hvu horth hsum,
    card_subtype_sigma (fun j (a : Fin (n j + 1)) => (n j : ℤ) - 2 * ((a : ℕ) : ℤ) = (N : ℕ)),
    card_subtype_sigma
      (fun j (a : Fin (n j + 1)) => (n j : ℤ) - 2 * ((a : ℕ) : ℤ) = ((N + 2 : ℕ) : ℤ)),
    Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [card_weyl_wt, card_weyl_wt]
  split_ifs <;> omega

/-- The number of basis vectors `v_a ⊗ v_b` of weight `N ≥ 0` in `V_i ⊗ V_j`: the number of
`a` with `a ≤ i`, `a ≤ s` and `s - a ≤ j`, where `2 s = i + j - N`. -/
theorem card_tensor_weyl_wt (i j N : ℕ) :
    Fintype.card {p : Fin (i + 1) × Fin (j + 1) //
      ((i : ℤ) - 2 * ((p.1 : ℕ) : ℤ)) + ((j : ℤ) - 2 * ((p.2 : ℕ) : ℤ)) = (N : ℤ)} =
      if N ≤ i + j ∧ 2 ∣ i + j - N then
        min i ((i + j - N) / 2) + 1 - ((i + j - N) / 2 - j) else 0 := by
  classical
  rw [Fintype.card_subtype]
  split_ifs with h
  · obtain ⟨h1, c, hc⟩ := h
    have hs : (i + j - N) / 2 = c := by omega
    rw [hs, ← Nat.card_Icc]
    refine Finset.card_bij (fun p _ => (p.1 : ℕ)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_Icc]
      have := p.1.2
      have := p.2.2
      omega
    · intro p hp p' hp' hpp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
      refine Prod.ext (Fin.ext hpp) (Fin.ext ?_)
      omega
    · intro a ha
      rw [Finset.mem_Icc] at ha
      refine ⟨(⟨a, by omega⟩, ⟨c - a, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := p.1.2
    have := p.2.2
    exact h ⟨by omega, (p.1 : ℕ) + p.2, by omega⟩

/-- A decomposition into modules `V_n` can be reindexed along a bijection. -/
theorem exists_decomposition_of_equiv {X : WeightModuleB q} {J L : Type} [Fintype J] [Fintype L]
    (n : J → ℕ) (u : ∀ j, X ⟶ weylModule q (n j)) (v : ∀ j, weylModule q (n j) ⟶ X)
    (hvu : ∀ j, v j ≫ u j = 𝟙 _) (horth : ∀ i j, i ≠ j → v i ≫ u j = 0)
    (hsum : ∑ j, u j ≫ v j = 𝟙 X) (e : L ≃ J) (m : L → ℕ) (hm : ∀ l, n (e l) = m l) :
    ∃ (u' : ∀ l, X ⟶ weylModule q (m l)) (v' : ∀ l, weylModule q (m l) ⟶ X),
      (∀ l, v' l ≫ u' l = 𝟙 _) ∧ (∀ l l', l ≠ l' → v' l ≫ u' l' = 0) ∧
        ∑ l, u' l ≫ v' l = 𝟙 X := by
  obtain rfl : m = fun l => n (e l) := funext fun l => (hm l).symm
  refine ⟨fun l => u (e l), fun l => v (e l), fun l => hvu _,
    fun l l' h => horth _ _ (e.injective.ne h), ?_⟩
  rw [← hsum]
  exact Equiv.sum_comp e fun j => u j ≫ v j

/-- For `q` not a root of unity, in a decomposition of `V_i ⊗ V_j` into modules `V_n` the module
`V_N` occurs once when `N = i + j - 2 l` with `l ≤ min i j`, and does not occur otherwise. -/
theorem card_eq_of_decomposition_tensor_weyl {i j : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (n : J → ℕ) (u : ∀ t, weylModule q i ⊗ weylModule q j ⟶ weylModule q (n t))
    (v : ∀ t, weylModule q (n t) ⟶ weylModule q i ⊗ weylModule q j)
    (hvu : ∀ t, v t ≫ u t = 𝟙 _) (horth : ∀ t t', t ≠ t' → v t ≫ u t' = 0)
    (hsum : ∑ t, u t ≫ v t = 𝟙 _) (N : ℕ) :
    Fintype.card {t // n t = N} =
      if N ≤ i + j ∧ 2 ∣ i + j - N ∧ (i + j - N) / 2 ≤ min i j then 1 else 0 := by
  have h := card_wt_eq_add_of_decomposition n u v hvu horth hsum N
  have e : (N : ℤ) + 2 = ((N + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [e] at h
  have h1 := card_tensor_weyl_wt i j N
  have h2 := card_tensor_weyl_wt i j (N + 2)
  have h3 : Fintype.card {p : (weylModule q i ⊗ weylModule q j).ι //
      (weylModule q i ⊗ weylModule q j).wt p = (N : ℤ)} =
      if N ≤ i + j ∧ 2 ∣ i + j - N then
        min i ((i + j - N) / 2) + 1 - ((i + j - N) / 2 - j) else 0 := h1
  have h4 : Fintype.card {p : (weylModule q i ⊗ weylModule q j).ι //
      (weylModule q i ⊗ weylModule q j).wt p = ((N + 2 : ℕ) : ℤ)} =
      if N + 2 ≤ i + j ∧ 2 ∣ i + j - (N + 2) then
        min i ((i + j - (N + 2)) / 2) + 1 - ((i + j - (N + 2)) / 2 - j) else 0 := h2
  rw [h3, h4] at h
  split_ifs at h ⊢ <;> omega

/-- **The Clebsch–Gordan rule.** For `q` not a root of unity,
`V_i ⊗ V_j = ⨁_{l = 0}^{min(i, j)} V_{i + j - 2 l}`: inclusions `v l` of and projections `u l`
onto the summands, with the relations of a direct sum. -/
theorem exists_clebschGordan_decomposition (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0)
    (i j : ℕ) :
    ∃ (u : ∀ l : Fin (min i j + 1),
        weylModule q i ⊗ weylModule q j ⟶ weylModule q (i + j - 2 * (l : ℕ)))
      (v : ∀ l : Fin (min i j + 1),
        weylModule q (i + j - 2 * (l : ℕ)) ⟶ weylModule q i ⊗ weylModule q j),
      (∀ l, v l ≫ u l = 𝟙 _) ∧ (∀ l l', l ≠ l' → v l ≫ u l' = 0) ∧ ∑ l, u l ≫ v l = 𝟙 _ := by
  classical
  obtain ⟨J, _, n, u, v, hvu, horth, hsum⟩ :=
    exists_weylModule_decomposition hq (weylModule q i ⊗ weylModule q j)
  have hcard := card_eq_of_decomposition_tensor_weyl n u v hvu horth hsum
  have hone : ∀ l : Fin (min i j + 1), ∃ t, n t = i + j - 2 * (l : ℕ) := by
    intro l
    have h := hcard (i + j - 2 * (l : ℕ))
    have hl := l.2
    rw [if_pos ⟨by omega, ⟨l, by omega⟩, by omega⟩] at h
    obtain ⟨⟨t, ht⟩, -⟩ := Fintype.card_eq_one_iff.mp h
    exact ⟨t, ht⟩
  choose f hf using hone
  have huniq : ∀ t t', n t = n t' → t = t' := by
    intro t t' htt
    have h := hcard (n t)
    have hle : Fintype.card {t'' // n t'' = n t} ≤ 1 := by
      rw [h]
      split_ifs <;> omega
    have := Fintype.card_le_one_iff.mp hle ⟨t, rfl⟩ ⟨t', htt.symm⟩
    exact congrArg Subtype.val this
  have hinj : Function.Injective f := by
    intro l l' hll
    have h1 := hf l
    have h2 := hf l'
    rw [hll] at h1
    have hl := l.2
    have hl' := l'.2
    exact Fin.ext (by omega)
  have hsurj : Function.Surjective f := by
    intro t
    have h := hcard (n t)
    have hpos : 0 < Fintype.card {t'' // n t'' = n t} := Fintype.card_pos_iff.mpr ⟨⟨t, rfl⟩⟩
    rw [h] at hpos
    split_ifs at hpos with hc
    · obtain ⟨h1, ⟨c, hc2⟩, h3⟩ := hc
      refine ⟨⟨(i + j - n t) / 2, by omega⟩, huniq _ _ ?_⟩
      rw [hf]
      simp only
      omega
    · omega
  exact exists_decomposition_of_equiv n u v hvu horth hsum (Equiv.ofBijective f ⟨hinj, hsurj⟩)
    (fun l => i + j - 2 * (l : ℕ)) hf

end WeightModuleB

end QuantumSl2
