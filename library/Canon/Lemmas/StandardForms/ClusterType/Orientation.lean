/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.FiniteType.Counterpart
import Canon.RingTheory.ClusterAlgebra.Geometric

/-!
# Orientations of a finite type Cartan matrix

Two skew-symmetrizable matrices with entries of the same absolute values, whose Cartan
counterpart has finite type, are joined by mutations at sinks: the graph of the counterpart is a
forest, so each matrix has a height function that rises by one along every arrow, and lowering
the greatest height where the two differ is a mutation at a sink.

## Main results

* `StandardForms.ClusterType.reach_of_abs_eq`: the orientations are joined by mutations.
* `StandardForms.ClusterType.sameExchangeType_of_sameCartanKillingType`: counterparts of finite
  type of one Cartan–Killing type come from matrices of one exchange type.
-/

namespace StandardForms.ClusterType

open Matrix Cluster Cluster.FiniteType

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d d' : ι → ℤ} {B B' : Matrix ι ι ℤ}

omit [Fintype ι] in
/-- The Cartan counterpart commutes with renumbering. -/
theorem cartanCounterpart_reindex {κ : Type*} [DecidableEq κ] (e : ι ≃ κ) (B : Matrix ι ι ℤ) :
    (reindex e e B).cartanCounterpart = reindex e e B.cartanCounterpart := by
  ext i j
  simp [cartanCounterpart]

/-- The matrices `B` and `B'` on the forest of a finite type Cartan counterpart have height
functions that rise by one along arrows, of the same parity, the second below the first. -/
theorem exists_heights (hB : Symmetrizes d B) (hB' : Symmetrizes d' B')
    (habs : ∀ i j, |B i j| = |B' i j|) (hA : CartanMatrix.IsFiniteType B.cartanCounterpart) :
    ∃ g h : ι → ℤ, (∀ i j, 0 < B i j → g j = g i + 1) ∧ (∀ i j, 0 < B' i j → h j = h i + 1) ∧
      (∀ i, 2 ∣ g i - h i) ∧ ∀ i, h i ≤ g i := by
  suffices H : ∀ s : Finset ι, ∃ g h : ι → ℤ,
      (∀ i ∈ s, ∀ j ∈ s, (0 < B i j → g j = g i + 1) ∧ (0 < B' i j → h j = h i + 1)) ∧
        ∀ i ∈ s, 2 ∣ g i - h i by
    obtain ⟨g, h, hgh, hpar⟩ := H Finset.univ
    refine ⟨g, fun i => h i - 2 * ∑ k, |h k - g k|,
      fun i j hij => (hgh i (by simp) j (by simp)).1 hij, fun i j hij => ?_, fun i => ?_,
      fun i => ?_⟩
    · have := (hgh i (by simp) j (by simp)).2 hij
      dsimp only
      omega
    · have := hpar i (by simp)
      dsimp only
      omega
    · have hle : |h i - g i| ≤ ∑ k, |h k - g k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (h k - g k)) (Finset.mem_univ i)
      have := le_abs_self (h i - g i)
      have := abs_nonneg (h i - g i)
      dsimp only
      omega
  intro s
  induction s using Finset.strongInduction with
  | _ s ih => ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, 0, by simp, by simp⟩
  obtain ⟨v, hv, hcase⟩ := exists_leaf_of_isFiniteType hA hs
  obtain ⟨g, h, hgh, hpar⟩ := ih _ (Finset.erase_ssubset hv)
  have hzero : ∀ j, j ≠ v → B.cartanCounterpart v j = 0 →
      B v j = 0 ∧ B j v = 0 ∧ B' v j = 0 ∧ B' j v = 0 := fun j hj h0 => by
    rw [cartanCounterpart_of_ne B hj.symm, neg_eq_zero, abs_eq_zero] at h0
    have h1 := (hB.eq_zero_iff v j).1 h0
    have h2 : B' v j = 0 := by simpa [h0] using (habs v j).symm
    exact ⟨h0, h1, h2, (hB'.eq_zero_iff v j).1 h2⟩
  -- the new heights `a` and `b` of the leaf
  suffices H : ∃ a b : ℤ, 2 ∣ a - b ∧ ∀ j ∈ s, j ≠ v →
      (0 < B v j → g j = a + 1) ∧ (0 < B j v → a = g j + 1) ∧
        (0 < B' v j → h j = b + 1) ∧ (0 < B' j v → b = h j + 1) by
    obtain ⟨a, b, hab, hnew⟩ := H
    refine ⟨Function.update g v a, Function.update h v b, fun i hi j hj => ?_, fun i hi => ?_⟩
    · by_cases hiv : i = v <;> by_cases hjv : j = v
      · subst hiv hjv
        simp [hB.diag, hB'.diag]
      · subst hiv
        simp only [Function.update_self, Function.update_of_ne hjv]
        exact ⟨(hnew j hj hjv).1, (hnew j hj hjv).2.2.1⟩
      · subst hjv
        simp only [Function.update_self, Function.update_of_ne hiv]
        exact ⟨(hnew i hi hiv).2.1, (hnew i hi hiv).2.2.2⟩
      · simp only [Function.update_of_ne hiv, Function.update_of_ne hjv]
        exact hgh i (by simp [hi, hiv]) j (by simp [hj, hjv])
    · by_cases hiv : i = v
      · subst hiv
        simpa using hab
      · simpa [Function.update_of_ne hiv] using hpar i (by simp [hi, hiv])
  rcases hcase with hiso | ⟨q, hq, hqv, -, hiso⟩
  · refine ⟨0, 0, by simp, fun j hj hjv => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hzero j hjv (hiso j hj hjv)
    simp [h1, h2, h3, h4]
  · refine ⟨if 0 < B q v then g q + 1 else g q - 1, if 0 < B' q v then h q + 1 else h q - 1,
      ?_, fun j hj hjv => ?_⟩
    · have := hpar q (by simp [hq, hqv])
      split_ifs <;> omega
    · by_cases hjq : j = q
      · subst hjq
        have h1 := hB.pos_iff v j
        have h2 := hB'.pos_iff v j
        refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;> split_ifs <;> omega
      · obtain ⟨h1, h2, h3, h4⟩ := hzero j hjv (hiso j hj hjv hjq)
        simp [h1, h2, h3, h4]

/-- Two matrices with height functions rising by one along arrows, of equal parity, and entries
of equal absolute values are joined by mutations at sinks. -/
theorem reach_of_heights (hB' : Symmetrizes d' B') {h : ι → ℤ}
    (hh : ∀ i j, 0 < B' i j → h j = h i + 1) :
    ∀ (n : ℕ) {B : Matrix ι ι ℤ} (g : ι → ℤ), Symmetrizes d B → (∀ i j, |B i j| = |B' i j|) →
      (∀ i j, 0 < B i j → g j = g i + 1) → (∀ i, 2 ∣ g i - h i) → (∀ i, h i ≤ g i) →
      ∑ i, (g i - h i).toNat = n → Quiv.Reach B B' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro B g hB habs hg hpar hle hn
  by_cases hgh : ∀ i, g i = h i
  · suffices B = B' from this ▸ Quiv.Reach.refl B
    ext i j
    rcases abs_eq_abs.1 (habs i j) with e | e
    · exact e
    · rcases lt_trichotomy (B i j) 0 with hlt | heq | hgt
      · have h1 := hg j i ((hB.pos_iff j i).2 hlt)
        have h2 := hh i j (by omega)
        have := hgh i
        have := hgh j
        omega
      · omega
      · have h1 := hg i j hgt
        have h2 := hh j i ((hB'.pos_iff j i).2 (by omega))
        have := hgh i
        have := hgh j
        omega
  push Not at hgh
  obtain ⟨i₀, hi₀⟩ := hgh
  obtain ⟨v, hvS, hmax⟩ := (Finset.univ.filter fun i => h i < g i).exists_max_image g
    ⟨i₀, by simpa using lt_of_le_of_ne (hle i₀) hi₀.symm⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvS hmax
  have hv2 : h v + 2 ≤ g v := by
    have := hpar v
    omega
  have hrow : ∀ u, B v u ≤ 0 := by
    intro u
    by_contra hpos
    push Not at hpos
    have h1 := hg v u hpos
    have h2 : h u = g u := by
      by_contra hne
      have := hmax u (lt_of_le_of_ne (hle u) hne)
      omega
    have h3 : B' v u ≠ 0 := fun h0 => by
      have := habs v u
      rw [h0, abs_zero, abs_eq_zero] at this
      omega
    rcases lt_or_gt_of_ne h3 with hlt | hgt
    · have := hh u v ((hB'.pos_iff u v).2 hlt)
      omega
    · have := hh v u hgt
      omega
  have hcol : ∀ u, 0 ≤ B u v := fun u => (hB.nonneg_iff u v).2 (hrow u)
  have hstep : ∀ i j, matrixMutation id B v i j = if i = v ∨ j = v then -B i j else B i j := by
    intro i j
    simp only [matrixMutation, Matrix.of_apply, id_eq]
    split_ifs
    · rfl
    · rw [abs_of_nonneg (hcol i), abs_of_nonpos (hrow j)]
      simp
  refine (Quiv.Reach.step B v).trans (ih _ ?_ (Function.update g v (g v - 2)) (hB.mutate v)
    (fun i j => ?_) (fun i j hij => ?_) (fun i => ?_) (fun i => ?_) rfl)
  · rw [← hn]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩
    · rcases eq_or_ne i v with rfl | hi
      · rw [Function.update_self]
        omega
      · simp [Function.update_of_ne hi]
    · rw [Function.update_self]
      omega
  · rw [hstep]
    split_ifs <;> simp [habs]
  · rw [hstep] at hij
    by_cases hiv : i = v <;> by_cases hjv : j = v
    · subst hiv hjv
      simp [hB.diag] at hij
    · subst hiv
      rw [if_pos (Or.inl rfl)] at hij
      have := hg j i ((hB.pos_iff j i).2 (by omega))
      rw [Function.update_self, Function.update_of_ne hjv]
      omega
    · subst hjv
      rw [if_pos (Or.inr rfl)] at hij
      have := hcol i
      omega
    · rw [if_neg (by simp [hiv, hjv])] at hij
      rw [Function.update_of_ne hiv, Function.update_of_ne hjv]
      exact hg i j hij
  · rcases eq_or_ne i v with rfl | hi
    · rw [Function.update_self]
      have := hpar i
      omega
    · simpa [Function.update_of_ne hi] using hpar i
  · rcases eq_or_ne i v with rfl | hi
    · rw [Function.update_self]
      omega
    · simpa [Function.update_of_ne hi] using hle i

/-- Skew-symmetrizable matrices with entries of the same absolute values and a Cartan counterpart
of finite type are joined by mutations. -/
theorem reach_of_abs_eq (hB : Symmetrizes d B) (hB' : Symmetrizes d' B')
    (habs : ∀ i j, |B i j| = |B' i j|) (hA : CartanMatrix.IsFiniteType B.cartanCounterpart) :
    Quiv.Reach B B' := by
  obtain ⟨g, h, hg, hh, hpar, hle⟩ := exists_heights hB hB' habs hA
  exact reach_of_heights hB' hh _ g hB habs hg hpar hle rfl

/-- Skew-symmetrizable matrices with Cartan counterparts of finite type of the same
Cartan–Killing type have the same exchange type. -/
theorem sameExchangeType_of_sameCartanKillingType {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℤ} (hB : B.IsSkewSymmetrizable) (hC : C.IsSkewSymmetrizable)
    (hA : B.cartanCounterpart.IsFiniteTypeCartan)
    (hAC : B.cartanCounterpart.SameCartanKillingType C.cartanCounterpart) :
    SameExchangeType B C := by
  obtain ⟨e, he⟩ := hAC
  obtain ⟨d₁, hd₁, hskew₁⟩ := hB
  obtain ⟨d₂, hd₂, hskew₂⟩ := hC
  have hS₁ : Symmetrizes (d₁ ∘ e.symm) (reindex e e B) :=
    ⟨fun i => hd₁ _, fun i j => hskew₁ _ _⟩
  have hS₂ : Symmetrizes d₂ C := ⟨hd₂, hskew₂⟩
  have hcc := cartanCounterpart_reindex e B
  have hfin : CartanMatrix.IsFiniteType (reindex e e B).cartanCounterpart := by
    rw [hcc]
    exact (Symmetrizes.cartanMatrix_isFiniteType (d := d₁) ⟨hd₁, hskew₁⟩ hA).submatrix
      e.symm.injective
  have habs : ∀ i j, |reindex e e B i j| = |C i j| := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [hS₁.diag, hS₂.diag]
    · have h := congrFun (congrFun (hcc.trans he) i) j
      rw [cartanCounterpart_of_ne _ hij, cartanCounterpart_of_ne _ hij] at h
      exact neg_injective h
  exact ⟨e, reach_of_abs_eq hS₁ hS₂ habs hfin⟩

end StandardForms.ClusterType
