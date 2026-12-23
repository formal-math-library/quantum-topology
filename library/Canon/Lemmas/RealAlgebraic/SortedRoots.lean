/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Sorted real parts of roots and piecewise linear matchings

The real parts of the roots of a monic complex polynomial, listed increasingly with multiplicity,
are continuous functions of the coefficients: the map from root tuples to coefficients is proper
and surjective.  The piecewise linear map of the line carrying one increasing list to another is
continuous in both lists as long as they have the same repetitions.

## Main results

* `RealAlgebraic.exists_continuous_sortedRe`: the continuous lists of real parts.
* `RealAlgebraic.stretch`: the piecewise linear matching, with
  `RealAlgebraic.stretch_node`, `RealAlgebraic.stretch_stretch` and
  `RealAlgebraic.continuous_stretch`.
-/

open Polynomial Set Topology Filter

namespace RealAlgebraic

/-- The coefficients of the monic polynomial with the roots `v`. -/
noncomputable def rootCoeffs {n : ℕ} (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (∏ k, (X - C (v k))).coeff i

/-- The coefficients depend continuously on the roots. -/
theorem continuous_rootCoeffs (n : ℕ) : Continuous (rootCoeffs (n := n)) := by
  classical
  refine continuous_pi fun i => ?_
  show Continuous fun v : Fin n → ℂ => (∏ k, (X - C (v k))).coeff i
  have : ∀ (s : Finset (Fin n)) (m : ℕ),
      Continuous fun v : Fin n → ℂ => (∏ k ∈ s, (X - C (v k))).coeff m := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun m => by simpa using continuous_const
    | insert a t ha ih =>
      intro m
      simp only [Finset.prod_insert ha, coeff_mul, coeff_sub, coeff_C]
      refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ (ih p.2)
      split_ifs <;> fun_prop
  exact this _ _

/-- The monic polynomial with roots `v` from its coefficients. -/
theorem prod_eq_of_rootCoeffs_eq {n : ℕ} {v : Fin n → ℂ} {P : ℂ[X]} (hP : P.Monic)
    (hd : P.natDegree = n) (h : ∀ i : Fin n, rootCoeffs v i = P.coeff i) :
    ∏ k, (X - C (v k)) = P := by
  have hm : (∏ k, (X - C (v k))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdeg : (∏ k, (X - C (v k))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp
  ext m
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact h ⟨m, hmn⟩
  · have h1 := hm.coeff_natDegree
    have h2 := hP.coeff_natDegree
    rw [hdeg] at h1
    rw [hd] at h2
    rw [h1, h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Every monic polynomial is the product of the linear factors of a tuple of roots. -/
theorem exists_prod_eq {n : ℕ} {P : ℂ[X]} (hP : P.Monic) (hd : P.natDegree = n) :
    ∃ v : Fin n → ℂ, ∏ k, (X - C (v k)) = P := by
  have hs : P.Splits := IsAlgClosed.splits P
  have hlen : P.roots.toList.length = n := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, hd]
  subst hlen
  refine ⟨fun k => P.roots.toList[k], ?_⟩
  show ∏ k : Fin P.roots.toList.length, (fun z => X - C z) P.roots.toList[k.1] = P
  rw [Fin.prod_univ_fun_getElem P.roots.toList fun z => X - C z, ← Multiset.prod_coe,
    ← Multiset.map_coe, Multiset.coe_toList]
  exact (hs.eq_prod_roots_of_monic hP).symm

/-- A root is bounded by one plus the sum of the absolute values of the coefficients. -/
theorem norm_le_of_rootCoeffs {n : ℕ} (v : Fin n → ℂ) (k : Fin n) :
    ‖v k‖ ≤ 1 + ∑ i, ‖rootCoeffs v i‖ := by
  set P := ∏ k, (X - C (v k)) with hPdef
  have hm : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdeg : P.natDegree = n := by
    rw [hPdef, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp
  have hroot : P.eval (v k) = 0 := by
    rw [hPdef, eval_prod, Finset.prod_eq_zero (Finset.mem_univ k)]
    simp
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ,
    show P.coeff n = 1 from hdeg ▸ hm.coeff_natDegree, one_mul,
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i * v k ^ i)] at hroot
  by_contra hlt
  rw [not_le] at hlt
  set A := ∑ i, ‖rootCoeffs v i‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => norm_nonneg _
  have h1 : 1 ≤ ‖v k‖ := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.2; omega⟩
  have hle : ‖v k‖ ^ (m + 1) ≤ A * ‖v k‖ ^ m := by
    calc ‖v k‖ ^ (m + 1) = ‖∑ i : Fin (m + 1), P.coeff i * v k ^ (i : ℕ)‖ := by
          rw [← norm_pow, eq_neg_of_add_eq_zero_right hroot, norm_neg]
      _ ≤ ∑ i : Fin (m + 1), ‖P.coeff i * v k ^ (i : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (m + 1), ‖rootCoeffs v i‖ * ‖v k‖ ^ m := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ i.2)) (norm_nonneg _)
      _ = A * ‖v k‖ ^ m := by rw [hA, Finset.sum_mul]
  rw [pow_succ'] at hle
  have := le_of_mul_le_mul_right hle (pow_pos (by linarith) m)
  linarith

/-- The map from root tuples to coefficients is proper. -/
theorem isProperMap_rootCoeffs (n : ℕ) : IsProperMap (rootCoeffs (n := n)) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_rootCoeffs n, fun K hK => ?_⟩
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun c : Fin n → ℂ => ∑ i, ‖c i‖)
    (by fun_prop)
  refine (isCompact_closedBall (0 : Fin n → ℂ) (1 + max B 0)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_rootCoeffs n)) fun v hv => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  refine fun k => (norm_le_of_rootCoeffs v k).trans ?_
  have := hB ⟨_, hv, rfl⟩
  simp only at this
  linarith [le_max_left B 0]

/-- The `j`-th smallest value of a tuple, for `j` at most the last index. -/
noncomputable def sortedEntry {N : ℕ} (a : Fin (N + 1) → ℝ) (j : ℕ) : ℝ :=
  a (Tuple.sort a ⟨min j N, by omega⟩)

/-- The `j`-th smallest value is below `c` iff more than `j` values are. -/
theorem sortedEntry_lt_iff {N : ℕ} (a : Fin (N + 1) → ℝ) {j : ℕ} (hj : j ≤ N) (c : ℝ) :
    sortedEntry a j < c ↔ j < (Finset.univ.filter fun i => a i < c).card := by
  set σ := Tuple.sort a with hσ
  have hcard : (Finset.univ.filter fun i => a i < c).card =
      (Finset.univ.filter fun i => a (σ i) < c).card := by
    refine Finset.card_bij (fun i _ => σ.symm i) (fun i hi => by simpa using hi)
      (fun i _ i' _ h => σ.symm.injective h) fun i hi => ⟨σ i, by simpa using hi, by simp⟩
  have hmono : Monotone fun i => a (σ i) := Tuple.monotone_sort a
  simp only [sortedEntry, min_eq_left hj]
  rw [hcard]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Nat.lt_of_lt_of_le (lt_add_one j) ((Fin.card_Iic _).symm.trans_le
      (Finset.card_le_card (s := Finset.Iic (⟨j, by omega⟩ : Fin (N + 1))) fun i hi => ?_))
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, lt_of_le_of_lt (hmono (Finset.mem_Iic.1 hi)) h⟩
  · by_contra hc
    rw [not_lt] at hc
    have h2 := Finset.card_le_card (t := Finset.Iio (⟨j, by omega⟩ : Fin (N + 1)))
      (s := Finset.univ.filter fun i => a (σ i) < c) fun i hi => by
        refine Finset.mem_Iio.2 (not_le.1 fun hji => ?_)
        exact absurd (lt_of_le_of_lt (hmono hji) (Finset.mem_filter.1 hi).2) (not_lt.2 hc)
    rw [Fin.card_Iio] at h2
    exact absurd h (not_lt.2 h2)

/-- The increasing list of values is monotone. -/
theorem monotone_sortedEntry {N : ℕ} (a : Fin (N + 1) → ℝ) : Monotone (sortedEntry a) :=
  fun _ _ h => Tuple.monotone_sort a (Fin.mk_le_mk.2 (min_le_min_right N h))

/-- A translate of a tuple bounds its increasing list. -/
theorem sortedEntry_le {N : ℕ} {a b : Fin (N + 1) → ℝ} {ε : ℝ} (h : ∀ i, a i ≤ b i + ε) {j : ℕ}
    (hj : j ≤ N) : sortedEntry a j ≤ sortedEntry b j + ε := by
  refine le_of_forall_pos_lt_add fun η hη => (sortedEntry_lt_iff a hj _).2 (lt_of_lt_of_le
    ((sortedEntry_lt_iff b hj (sortedEntry b j + η)).1 (by linarith))
    (Finset.card_le_card fun i hi => ?_))
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    linarith [h i, (Finset.mem_filter.1 hi).2]⟩

/-- The sorted entries are continuous. -/
theorem continuous_sortedEntry (N j : ℕ) :
    Continuous fun a : Fin (N + 1) → ℝ => sortedEntry a j := by
  have hj : ∀ a : Fin (N + 1) → ℝ, sortedEntry a j = sortedEntry a (min j N) := fun a => by
    simp [sortedEntry]
  refine (LipschitzWith.of_le_add fun a b => ?_).continuous
  rw [hj a, hj b]
  refine sortedEntry_le (fun i => ?_) (min_le_right _ _)
  have h := dist_le_pi_dist a b i
  rw [Real.dist_eq] at h
  linarith [le_abs_self (a i - b i)]

/-- **The real parts of the roots, listed increasingly, are continuous.** -/
theorem exists_continuous_sortedRe {X : Type*} [TopologicalSpace X] {Q : X → ℂ[X]} {N : ℕ}
    (hm : ∀ x, (Q x).Monic) (hd : ∀ x, (Q x).natDegree = N + 1)
    (hQ : ∀ k, Continuous fun x => (Q x).coeff k) :
    ∃ α : X → ℕ → ℝ, (∀ j, Continuous fun x => α x j) ∧ (∀ x, Monotone (α x)) ∧
      ∀ x u, (∃ j ≤ N, α x j = u) ↔ ∃ z, (Q x).IsRoot z ∧ z.re = u := by
  classical
  have hsurj : Function.Surjective (rootCoeffs (n := N + 1)) := fun c => by
    set P : ℂ[X] := Polynomial.X ^ (N + 1) + ∑ i : Fin (N + 1), C (c i) * Polynomial.X ^ (i : ℕ) with hP
    have hlt : (∑ i : Fin (N + 1), C (c i) * Polynomial.X ^ (i : ℕ)).degree < ((N + 1 : ℕ) : WithBot ℕ) :=
      degree_sum_fin_lt _
    obtain ⟨v, hv⟩ := exists_prod_eq (n := N + 1) (monic_X_pow_add hlt) (natDegree_eq_of_degree_eq_some
      (by rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])]; exact degree_X_pow _))
    refine ⟨v, funext fun i => ?_⟩
    show (∏ k, (Polynomial.X - C (v k))).coeff i = c i
    rw [hv, coeff_add, coeff_X_pow, if_neg i.2.ne, zero_add, finsetSum_coeff,
      Finset.sum_eq_single i (fun k _ hk => by simp [coeff_C_mul, coeff_X_pow, Fin.val_inj, Ne.symm hk])
        (fun h => absurd (Finset.mem_univ i) h)]
    simp
  have hquot := (isProperMap_rootCoeffs (N + 1)).isClosedMap.isQuotientMap
    (continuous_rootCoeffs _) hsurj
  set F : ℕ → (Fin (N + 1) → ℂ) → ℝ := fun j v => sortedEntry (fun i => (v i).re) j with hF
  have hinv : ∀ j v w, rootCoeffs v = rootCoeffs w → F j v = F j w := fun j v w h => by
    have hd' : ∀ v : Fin (N + 1) → ℂ, (∏ k, (Polynomial.X - C (v k))).natDegree = N + 1 :=
      fun v => by
        rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
        simp
    have hprod := prod_eq_of_rootCoeffs_eq (v := v)
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) (hd' w) fun i => congrFun h i
    have hmult : ∀ v : Fin (N + 1) → ℂ,
        (∏ k, (Polynomial.X - C (v k))).roots = Finset.univ.val.map v := fun v => by
      rw [Finset.prod_eq_multiset_prod, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map v),
        Multiset.map_map]
      rfl
    have hm' := congrArg Polynomial.roots hprod
    rw [hmult, hmult] at hm'
    have hcount : ∀ c, (Finset.univ.filter fun i => (v i).re < c).card =
        (Finset.univ.filter fun i => (w i).re < c).card := fun c => by
      have := congrArg (fun m => Multiset.card (m.filter fun z : ℂ => z.re < c)) hm'
      simp only [Multiset.filter_map, Multiset.card_map] at this
      exact this
    have hle : ∀ v w : Fin (N + 1) → ℂ, (∀ c, (Finset.univ.filter fun i => (v i).re < c).card =
        (Finset.univ.filter fun i => (w i).re < c).card) →
          sortedEntry (fun i => (v i).re) (min j N) ≤ sortedEntry (fun i => (w i).re) (min j N) :=
      fun v w hc => le_of_forall_gt_imp_ge_of_dense fun c hc' => le_of_lt <|
        (sortedEntry_lt_iff _ (min_le_right _ _) c).2 (by
          rw [hc c]; exact (sortedEntry_lt_iff _ (min_le_right _ _) c).1 hc')
    have := le_antisymm (hle v w hcount) (hle w v fun c => (hcount c).symm)
    simpa [hF, sortedEntry, min_assoc] using this
  set G : ℕ → (Fin (N + 1) → ℂ) → ℝ := fun j c => F j (Function.surjInv hsurj c) with hG
  have hGc : ∀ j, G j ∘ rootCoeffs = F j := fun j => funext fun v =>
    hinv j _ v (Function.surjInv_eq hsurj _)
  have hGcont : ∀ j, Continuous (G j) := fun j => hquot.continuous_iff.2 (by
    rw [hGc]
    exact (continuous_sortedEntry N j).comp (continuous_pi fun i =>
      Complex.continuous_re.comp (continuous_apply i)))
  refine ⟨fun x j => G j fun i => (Q x).coeff i, fun j => (hGcont j).comp (continuous_pi fun i => hQ i),
    fun x => monotone_sortedEntry _, fun x u => ?_⟩
  set c : Fin (N + 1) → ℂ := fun i => (Q x).coeff i
  set v := Function.surjInv hsurj c
  have hv : ∏ k, (Polynomial.X - C (v k)) = Q x :=
    prod_eq_of_rootCoeffs_eq (hm x) (hd x) fun i => congrFun (Function.surjInv_eq hsurj c) i
  have hroot : ∀ z, (Q x).IsRoot z ↔ ∃ i, v i = z := fun z => by
    rw [← hv, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm (a := z)]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact ⟨_, (hroot _).2 ⟨_, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, rfl⟩ := (hroot z).1 hz
    set σ := Tuple.sort fun i => (v i).re with hσ
    refine ⟨(σ.symm i : ℕ), Nat.le_of_lt_succ (σ.symm i).2, ?_⟩
    show sortedEntry (fun i => (v i).re) _ = _
    simp only [sortedEntry, min_eq_left (Nat.le_of_lt_succ (σ.symm i).2), Fin.eta, ← hσ,
      Equiv.apply_symm_apply]

/-- The piecewise linear map that carries the nodes `α` to the nodes `β`, of slope one outside. -/
noncomputable def stretch (N : ℕ) (α β : ℕ → ℝ) (w : ℝ) : ℝ :=
  β 0 + min (w - α 0) 0 + max (w - α N) 0 +
    ∑ j ∈ Finset.range N,
      (β (j + 1) - β j) * max 0 (min 1 ((w - α j) / (α (j + 1) - α j)))

variable {N : ℕ} {α β : ℕ → ℝ}

/-- The ramp of a segment is linear in the clamped variable. -/
theorem sub_mul_ramp {a b : ℝ} (h : a ≤ b) (w : ℝ) :
    (b - a) * max 0 (min 1 ((w - a) / (b - a))) = min w b - min w a := by
  rcases h.eq_or_lt with rfl | hab
  · simp
  have hba : 0 < b - a := sub_pos.2 hab
  rw [mul_max_of_nonneg _ _ hba.le, mul_min_of_nonneg _ _ hba.le, mul_zero, mul_one,
    mul_div_cancel₀ _ hba.ne']
  rcases le_total w a with hwa | hwa
  · rw [min_eq_left hwa, min_eq_left (hwa.trans h), min_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring
  rcases le_total w b with hwb | hwb
  · rw [min_eq_left hwb, min_eq_right hwa, min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right hwb, min_eq_right hwa, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- Matching a list with itself is the identity. -/
theorem stretch_self (hα : Monotone α) (w : ℝ) : stretch N α α w = w := by
  have hs : ∑ j ∈ Finset.range N,
      (α (j + 1) - α j) * max 0 (min 1 ((w - α j) / (α (j + 1) - α j))) =
        min w (α N) - min w (α 0) := by
    rw [← Finset.sum_range_sub (fun j => min w (α j))]
    exact Finset.sum_congr rfl fun j _ => sub_mul_ramp (hα j.le_succ) w
  have h0N : α 0 ≤ α N := hα N.zero_le
  rw [stretch, hs]
  rcases le_total w (α 0) with h0 | h0 <;> rcases le_total w (α N) with hN | hN <;>
    simp [h0, hN] <;> linarith

/-- The matching is monotone. -/
theorem monotone_stretch (hα : Monotone α) (hβ : Monotone β) : Monotone (stretch N α β) := by
  intro u w h
  unfold stretch
  refine add_le_add (add_le_add (add_le_add le_rfl (min_le_min_right _ (by linarith)))
    (max_le_max_right _ (by linarith))) (Finset.sum_le_sum fun j _ => ?_)
  refine mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 (hα j.le_succ)))))
    (sub_nonneg.2 (hβ j.le_succ))

/-- The matching carries each node to the node with the same index. -/
theorem stretch_node (hα : Monotone α)
    (hpat : ∀ j < N, α (j + 1) = α j ↔ β (j + 1) = β j) {i : ℕ} (hi : i ≤ N) :
    stretch N α β (α i) = β i := by
  have hterm : ∀ j ∈ Finset.range N, (β (j + 1) - β j) *
      max 0 (min 1 ((α i - α j) / (α (j + 1) - α j))) =
        if j < i then β (j + 1) - β j else 0 := fun j hj => by
    by_cases he : α (j + 1) = α j
    · simp [(hpat j (Finset.mem_range.1 hj)).1 he]
    have hlt : α j < α (j + 1) := lt_of_le_of_ne (hα j.le_succ) (Ne.symm he)
    split_ifs with hji
    · rw [min_eq_left ((le_div_iff₀ (sub_pos.2 hlt)).2 (by linarith [hα (Nat.succ_le_iff.2 hji)])),
        max_eq_right zero_le_one, mul_one]
    · have : (α i - α j) / (α (j + 1) - α j) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hα (not_lt.1 hji)]) (sub_pos.2 hlt).le
      rw [max_eq_left (le_trans (min_le_right _ _) this), mul_zero]
  rw [stretch, Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show (Finset.range N).filter (fun j => j < i) = Finset.range i by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    Finset.sum_range_sub β, min_eq_right (sub_nonneg.2 (hα i.zero_le)),
    max_eq_right (sub_nonpos.2 (hα hi))]
  ring

/-- **The inverse of the matching is the matching the other way.** -/
theorem stretch_stretch (hα : Monotone α) (hβ : Monotone β)
    (hpat : ∀ j < N, α (j + 1) = α j ↔ β (j + 1) = β j) (w : ℝ) :
    stretch N β α (stretch N α β w) = w := by
  set φ := stretch N α β w with hφ
  have hramp : ∀ j ∈ Finset.range N,
      (α (j + 1) - α j) * max 0 (min 1 ((φ - β j) / (β (j + 1) - β j))) =
      (α (j + 1) - α j) * max 0 (min 1 ((w - α j) / (α (j + 1) - α j))) := fun j hj => by
    have hjN := Finset.mem_range.1 hj
    by_cases he : α (j + 1) = α j
    · simp [he]
    have hlt : α j < α (j + 1) := lt_of_le_of_ne (hα j.le_succ) (Ne.symm he)
    have hlt' : β j < β (j + 1) := lt_of_le_of_ne (hβ j.le_succ)
      fun h => he ((hpat j hjN).2 h.symm)
    have hl := stretch_node (i := j) hα hpat hjN.le
    have hr := stretch_node (i := j + 1) hα hpat hjN
    congr 1
    rcases le_total w (α j) with hw | hw
    · have h := monotone_stretch (N := N) hα hβ hw
      rw [hl] at h
      rw [max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))),
        max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))]
    rcases le_total (α (j + 1)) w with hw' | hw'
    · have h := monotone_stretch (N := N) hα hβ hw'
      rw [hr] at h
      rw [min_eq_left ((le_div_iff₀ (by linarith)).2 (by linarith)),
        min_eq_left ((le_div_iff₀ (by linarith)).2 (by linarith))]
    have hd : φ - β j = (β (j + 1) - β j) * ((w - α j) / (α (j + 1) - α j)) := by
      have h0 : ∀ i ∈ Finset.range N, i ≠ j →
          (β (i + 1) - β i) * max 0 (min 1 ((w - α i) / (α (i + 1) - α i))) =
          (β (i + 1) - β i) * max 0 (min 1 ((α j - α i) / (α (i + 1) - α i))) := fun i hi hne => by
        by_cases he : α (i + 1) = α i
        · simp [(hpat i (Finset.mem_range.1 hi)).1 he]
        have hlt : α i < α (i + 1) := lt_of_le_of_ne (hα i.le_succ) (Ne.symm he)
        congr 1
        rcases lt_or_gt_of_ne hne with h | h
        · have := hα (Nat.succ_le_iff.2 h)
          rw [min_eq_left ((le_div_iff₀ (by linarith)).2 (by linarith)),
            min_eq_left ((le_div_iff₀ (by linarith)).2 (by linarith))]
        · have := hα (Nat.succ_le_iff.2 h)
          rw [max_eq_left ((min_le_right _ _).trans
            (div_nonpos_of_nonpos_of_nonneg (by linarith [hw']) (by linarith))),
            max_eq_left ((min_le_right _ _).trans
            (div_nonpos_of_nonpos_of_nonneg (by linarith [hα h.le]) (by linarith)))]
      have hsum := Finset.sum_eq_single (f := fun i =>
        (β (i + 1) - β i) * max 0 (min 1 ((w - α i) / (α (i + 1) - α i))) -
        (β (i + 1) - β i) * max 0 (min 1 ((α j - α i) / (α (i + 1) - α i)))) (s := Finset.range N) j
        (fun i hi hne => sub_eq_zero.2 (h0 i hi hne)) (fun h => absurd hj h)
      rw [Finset.sum_sub_distrib, sub_self, zero_div, min_eq_right zero_le_one, max_self, mul_zero,
        sub_zero, min_eq_right ((div_le_one (by linarith)).2 (by linarith)),
        max_eq_right (div_nonneg (by linarith) (by linarith))] at hsum
      rw [← hsum, ← hl, hφ, stretch, stretch, min_eq_right (sub_nonneg.2 (le_trans (hα j.zero_le) hw)),
        min_eq_right (sub_nonneg.2 (hα j.zero_le)),
        max_eq_right (sub_nonpos.2 (hw'.trans (hα (Nat.succ_le_iff.2 hjN)))),
        max_eq_right (sub_nonpos.2 (hα hjN.le))]
      ring
    rw [hd, mul_div_cancel_left₀ _ (sub_ne_zero.2 hlt'.ne')]
  have h0 : min (φ - β 0) 0 = min (w - α 0) 0 := by
    have hn := stretch_node (i := 0) hα hpat N.zero_le
    rcases le_total w (α 0) with h | h
    · have : φ - β 0 = w - α 0 := by
        rw [hφ, stretch, min_eq_left (sub_nonpos.2 h),
          max_eq_right (sub_nonpos.2 (h.trans (hα N.zero_le))), Finset.sum_eq_zero fun j hj => ?_]
        · ring
        by_cases he : α (j + 1) = α j
        · simp [(hpat j (Finset.mem_range.1 hj)).1 he]
        rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
          (by linarith [hα j.zero_le]) (sub_nonneg.2 (hα j.le_succ)))), mul_zero]
      rw [this]
    · have := monotone_stretch (N := N) hα hβ h
      rw [hn] at this
      rw [min_eq_right (sub_nonneg.2 this), min_eq_right (sub_nonneg.2 h)]
  have hN : max (φ - β N) 0 = max (w - α N) 0 := by
    have hn := stretch_node (i := N) hα hpat le_rfl
    rcases le_total (α N) w with h | h
    · have : φ - β N = w - α N := by
        rw [hφ, stretch, min_eq_right (sub_nonneg.2 ((hα N.zero_le).trans h)),
          max_eq_left (sub_nonneg.2 h),
          Finset.sum_congr rfl (g := fun j => β (j + 1) - β j) fun j hj => ?_,
          Finset.sum_range_sub β]
        · ring
        by_cases he : α (j + 1) = α j
        · simp [(hpat j (Finset.mem_range.1 hj)).1 he]
        rw [min_eq_left ((le_div_iff₀ (sub_pos.2 (lt_of_le_of_ne (hα j.le_succ) (Ne.symm he)))).2
          (by linarith [hα (Nat.succ_le_iff.2 (Finset.mem_range.1 hj))])), max_eq_right zero_le_one,
          mul_one]
      rw [this]
    · have := monotone_stretch (N := N) hα hβ h
      rw [hn] at this
      rw [max_eq_right (sub_nonpos.2 this), max_eq_right (sub_nonpos.2 h)]
  show α 0 + min (φ - β 0) 0 + max (φ - β N) 0 + _ = w
  rw [Finset.sum_congr rfl hramp, h0, hN]
  exact stretch_self hα w

/-- The matching is jointly continuous in the lists and the point where the two lists have the
same repetitions. -/
theorem continuous_stretch {Y : Type*} [TopologicalSpace Y] {a b : Y → ℕ → ℝ} {w : Y → ℝ}
    (ha : ∀ j, Continuous fun y => a y j) (hb : ∀ j, Continuous fun y => b y j)
    (hw : Continuous w) (hpat : ∀ y, ∀ j < N, a y (j + 1) = a y j → b y (j + 1) = b y j) :
    Continuous fun y => stretch N (a y) (b y) (w y) := by
  unfold stretch
  refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun j hj => ?_)
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases he : a y (j + 1) = a y j
  · have hb0 : b y (j + 1) - b y j = 0 := sub_eq_zero.2 (hpat y j (Finset.mem_range.1 hj) he)
    rw [ContinuousAt, hb0, zero_mul]
    refine squeeze_zero_norm' (a := fun z => ‖b z (j + 1) - b z j‖) (Eventually.of_forall fun z => ?_)
      (by simpa [hb0] using ((hb (j + 1)).sub (hb j)).norm.tendsto y)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · exact ((hb (j + 1)).sub (hb j)).continuousAt.mul (continuousAt_const.max
      (continuousAt_const.min ((hw.sub (ha j)).continuousAt.div
        ((ha (j + 1)).sub (ha j)).continuousAt (sub_ne_zero.2 he))))

end RealAlgebraic
