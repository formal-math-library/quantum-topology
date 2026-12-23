/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.TruncationValues
import Canon.Lemmas.Cluster.ResidueRank.Move.Complement
import Canon.Lemmas.Cluster.ResidueRank.Move.Rules
import Canon.Lemmas.Cluster.ResidueRank.Reindex
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Monomials
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Exponents

/-!
# The residue ranks of a Dynkin diagram with a bipartition

The ranks of the residue pairings of the diagram, on the exchangeable labels of the seed of
Hernandez and Leclerc, obey the rules of expansions and of reflections, and the ranks with the
geometric weight, which count truncated weight spaces, are those of the reflected exponents.

## Main definitions

* `QuantumGroup.QuantumAffine.bipartiteRank`.

## Main statements

* `QuantumGroup.QuantumAffine.isExpansionRule_bipartiteRank`,
  `QuantumGroup.QuantumAffine.isReflectionRule_bipartiteRank`.
* `QuantumGroup.QuantumAffine.rank_geometric_eq_bipartiteRank`,
  `QuantumGroup.QuantumAffine.rank_geometric_eq_zero`.
-/

noncomputable section

open Finset

namespace QuantumGroup.QuantumAffine

open Cluster

variable {n : ℕ} (C : CartanDatum (Fin n)) (I₀ : Finset (Fin n))

/-- The residue ranks of the diagram, on the exchangeable labels. -/
def bipartiteRank : (mutableLabels n → ℤ) → (mutableLabels n → ℕ) → ℕ :=
  ResidueRank.graphRank ℂ
    ((bipartiteEdges C I₀).map ((mutableEquiv n).prodCongr (mutableEquiv n)).toEmbedding)

variable {C I₀}

/-- The labels of an edge. -/
theorem mem_map_bipartiteEdges {k l : mutableLabels n} :
    (k, l) ∈ (bipartiteEdges C I₀).map ((mutableEquiv n).prodCongr (mutableEquiv n)).toEmbedding ↔
      mutableVertex k ∈ I₀ ∧ C.cartan (mutableVertex k) (mutableVertex l) < 0 := by
  rw [Finset.mem_map_equiv]
  exact mem_bipartiteEdges

/-- The multiplicities are the edges either way. -/
theorem bipartiteAdjacency_eq (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (k l : mutableLabels n) :
    bipartiteAdjacency C.cartan k l =
      (if (k, l) ∈ (bipartiteEdges C I₀).map
        ((mutableEquiv n).prodCongr (mutableEquiv n)).toEmbedding then 1 else 0) +
      (if (l, k) ∈ (bipartiteEdges C I₀).map
        ((mutableEquiv n).prodCongr (mutableEquiv n)).toEmbedding then 1 else 0) := by
  have h := C.symm (mutableVertex k) (mutableVertex l)
  rw [hd _, hd _, Nat.cast_one, one_mul, one_mul] at h
  simp only [bipartiteAdjacency, mem_map_bipartiteEdges, ← h]
  by_cases hlt : C.cartan (mutableVertex k) (mutableVertex l) < 0
  · have := hI₀ _ _ hlt
    by_cases hk : mutableVertex k ∈ I₀ <;> simp_all
  · simp [hlt]

/-- The rule of expansions. -/
theorem isExpansionRule_bipartiteRank (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    IsExpansionRule (bipartiteAdjacency C.cartan) (bipartiteRank C I₀) :=
  ResidueRank.isExpansionRule_graphRank (bipartiteAdjacency_eq hd hI₀)

/-- The rule of reflections. -/
theorem isReflectionRule_bipartiteRank (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    IsReflectionRule (bipartiteAdjacency C.cartan) (bipartiteSign I₀) (bipartiteRank C I₀) := by
  refine ResidueRank.isReflectionRule_graphRank (bipartiteAdjacency_eq hd hI₀) fun e he => ?_
  obtain ⟨h1, h2⟩ := mem_map_bipartiteEdges.1 (show (e.1, e.2) ∈ _ from he)
  simp [bipartiteSign, h1, (hI₀ _ _ h2).1 h1]


/-- The edges go from `I₀` to the other vertices. -/
theorem endpoints_mem_of_mem_bipartiteEdges (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (e : Fin n × Fin n) (he : e ∈ bipartiteEdges C I₀) :
    e.1 ∉ Finset.univ \ I₀ ∧ e.2 ∈ Finset.univ \ I₀ := by
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 he
  simp [h1, (hI₀ _ _ h2).1 h1]

/-- The reflection at the second part, on the vertices. -/
theorem signedReflect_comp (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (γ : Fin n → ℤ) :
    signedReflect (bipartiteAdjacency C.cartan) (bipartiteSign I₀) (γ ∘ mutableVertex) ∘
        mutableEquiv n =
      ResidueRank.reflect (bipartiteEdges C I₀) (Finset.univ \ I₀) γ := by
  funext j
  by_cases hj : j ∈ I₀
  · simp [signedReflect, ResidueRank.reflect, bipartiteSign, hj]
  · simp only [Function.comp_apply, signedReflect, ResidueRank.reflect, bipartiteSign,
      mutableVertex_mutableEquiv, hj, if_false, if_true, Finset.mem_sdiff, Finset.mem_univ,
      not_false_eq_true, and_self]
    congr 1
    rw [← (mutableEquiv n).sum_comp]
    simp only [bipartiteAdjacency, mutableVertex_mutableEquiv]
    rw [Finset.sum_filter, bipartiteEdges, Finset.sum_filter, ← Finset.univ_product_univ,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    by_cases h : C.cartan i j < 0
    · simp [h, (hI₀ i j h).2 hj]
    · simp [h]

/-- The complements, on the vertices. -/
theorem complementAt_comp (γ : Fin n → ℤ) (β : mutableLabels n → ℕ) :
    complementAt (bipartiteSign I₀) (γ ∘ mutableVertex) β ∘ mutableEquiv n =
      fun k => if k ∈ Finset.univ \ I₀ then β (mutableEquiv n k)
        else (γ k).toNat - β (mutableEquiv n k) := by
  funext k
  by_cases hk : k ∈ I₀ <;> simp [complementAt, bipartiteSign, hk]

/-- The geometric ranks are the residue ranks of the reflected exponents, inside the box. -/
theorem rank_geometric_eq_bipartiteRank (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (γ : Fin n → ℤ) {β : mutableLabels n → ℕ}
    (hβ : β ∈ expansionBox univ
      (signedReflect (bipartiteAdjacency C.cartan) (bipartiteSign I₀) (γ ∘ mutableVertex))) :
    ResidueRank.rank ℂ (ResidueRank.geometricExponent (bipartiteEdges C I₀) (Finset.univ \ I₀) γ
          (β ∘ mutableEquiv n)) (β ∘ mutableEquiv n)
        (ResidueRank.geometricWeight ℂ γ (bipartiteEdges C I₀) (β ∘ mutableEquiv n)) =
      bipartiteRank C I₀
        (signedReflect (bipartiteAdjacency C.cartan) (bipartiteSign I₀) (γ ∘ mutableVertex))
        (complementAt (bipartiteSign I₀) (γ ∘ mutableVertex) β) := by
  rw [bipartiteRank, ResidueRank.graphRank_reindex, signedReflect_comp hI₀, complementAt_comp]
  refine ResidueRank.rank_geometricWeight (endpoints_mem_of_mem_bipartiteEdges hI₀) γ fun k hk => ?_
  have h := mem_expansionBox.1 hβ (mutableEquiv n k)
  have hk' : k ∈ I₀ := by simpa using hk
  simpa [signedReflect, bipartiteSign, hk'] using h

/-- The geometric ranks vanish outside the box. -/
theorem rank_geometric_eq_zero (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (γ : Fin n → ℤ) {β : mutableLabels n → ℕ}
    (hβ : β ∉ expansionBox univ
      (signedReflect (bipartiteAdjacency C.cartan) (bipartiteSign I₀) (γ ∘ mutableVertex))) :
    ResidueRank.rank ℂ (ResidueRank.geometricExponent (bipartiteEdges C I₀) (Finset.univ \ I₀) γ
          (β ∘ mutableEquiv n)) (β ∘ mutableEquiv n)
        (ResidueRank.geometricWeight ℂ γ (bipartiteEdges C I₀) (β ∘ mutableEquiv n)) = 0 := by
  simp only [mem_expansionBox, Finset.mem_univ, if_true, not_forall, not_le] at hβ
  obtain ⟨l, hl⟩ := hβ
  obtain ⟨k, rfl⟩ := (mutableEquiv n).surjective l
  by_cases hI : ∀ i ∉ Finset.univ \ I₀, β (mutableEquiv n i) ≤ (γ i).toNat
  · rw [ResidueRank.rank_geometricWeight (endpoints_mem_of_mem_bipartiteEdges hI₀) γ (β := β ∘ mutableEquiv n) hI]
    by_cases hk : k ∈ I₀
    · have := hI k (by simp [hk])
      simp [signedReflect, bipartiteSign, hk] at hl
      omega
    · refine ResidueRank.graphRank_eq_zero_of_lt (k := k) ?_
      rw [← signedReflect_comp hI₀]
      simpa [hk] using hl
  · push Not at hI
    obtain ⟨i, hi, hi'⟩ := hI
    refine ResidueRank.rank_eq_zero_of_lt (k := i) ?_ _
    rw [ResidueRank.geometricExponent, if_neg hi]
    exact hi'

/-- The block of all exchangeable labels is definite in finite type. -/
theorem isDefiniteBlock_bipartiteAdjacency (hfin : C.IsFiniteType) (hd : C.IsSymmetric) :
    IsDefiniteBlock (bipartiteAdjacency C.cartan) (univ : Finset (mutableLabels n)) := by
  intro v hv
  obtain ⟨k, -, hk⟩ := hv
  have h := hfin (v ∘ mutableEquiv n) fun h0 => hk (by
    obtain ⟨i, rfl⟩ := (mutableEquiv n).surjective k
    exact congrFun h0 i)
  refine h.trans_eq ?_
  rw [blockForm, ← (mutableEquiv n).sum_comp, CartanDatum.rootNorm, CartanDatum.form]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd i, Nat.cast_one, one_mul, CartanDatum.toWeight, Finset.sum_apply,
    ← (mutableEquiv n).sum_comp]
  congr 1
  have h2 : ∀ j, (v (mutableEquiv n j)) * C.cartan i j =
      (if j = i then 2 * v (mutableEquiv n i) else 0) -
        (bipartiteAdjacency C.cartan (mutableEquiv n j) (mutableEquiv n i) : ℤ) *
          v (mutableEquiv n j) := fun j => by
    rcases eq_or_ne j i with rfl | hji
    · simp [bipartiteAdjacency, C.cartan_diag, mul_comm]
    · have h1 := neg_one_le_cartan_of_isSymmetric hfin hd hji
      have h2 := C.cartan_nonpos j i hji
      have h3 := C.symm i j
      rw [hd i, hd j, Nat.cast_one, one_mul, one_mul] at h3
      rw [if_neg hji]
      simp only [bipartiteAdjacency, mutableVertex_mutableEquiv]
      rcases (show C.cartan j i = -1 ∨ C.cartan j i = 0 by omega) with h | h <;>
        simp [h3, h]
  simp only [Pi.smul_apply, smul_eq_mul, CartanDatum.simpleRoot, Function.comp_apply, h2,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end QuantumGroup.QuantumAffine
