import Canon.Cluster.LogCanonical
import Canon.Lemmas.Cluster.UpperBound

/-!
# The Laurent phenomenon for pairs of a family and an exchange matrix

The quantum seeds of Berenstein and Zelevinsky at `q = 1` are seeds in a field. A pair of a family
and an exchange matrix that has a compatible skew-symmetric matrix gives one such seed with a single
exchangeable label for every column, all with the same toric frame. The invariance of their upper
bounds under mutation is the Laurent phenomenon for `Cluster.SkewSymmetrizableSeed.mutationAt`.

## Main results

* `SharedLemmas.IsColumnFamily.exists_mutationAt`: the seeds of the columns of a mutated pair.
* `SharedLemmas.IsColumnFamily.mem_torus`: the members of a family reached by mutations are Laurent
  polynomials in the first family.
-/

namespace SharedLemmas

open Cluster SkewSymmetrizableSeed QuantumSeed Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- At `q = 1` a monomial of a quantum seed is a product of powers of its variables. -/
theorem M_eq_prod_zpow {ex : Finset (Fin m)} (S : QuantumSeed (1 : ℤˣ) K ex) (α : Fin m → ℤ) :
    S.M α = ∏ l, S.M (Pi.single l 1) ^ α l := by
  let φ : Multiplicative (Fin m → ℤ) →* K :=
    { toFun := fun a => S.M a.toAdd
      map_one' := S.M_zero
      map_mul' := fun a b => by simp [S.M_mul] }
  have h : Multiplicative.ofAdd α = ∏ l, Multiplicative.ofAdd (Pi.single l (α l)) := by
    rw [← ofAdd_sum, Finset.univ_sum_single]
  calc S.M α = φ (Multiplicative.ofAdd α) := rfl
    _ = ∏ l, S.M (Pi.single l (α l)) := by rw [h, map_prod]; rfl
    _ = _ := Finset.prod_congr rfl fun l _ => by
      rw [S.M_zpow, ← Pi.single_smul, smul_eq_mul, mul_one]

variable {ex : Finset (Fin m)}

/-- The only exchangeable label of a seed of one column. -/
abbrev onlyLabel (j : ex) : ({(j : Fin m)} : Finset (Fin m)) := ⟨j, Finset.mem_singleton_self _⟩

/-- The seeds `S j` have one toric frame, whose variables are the family of the pair `T`, and
the columns of the exchange matrix of `T` as exchange matrices. -/
structure IsColumnFamily (T : (Fin m → K) × Matrix (Fin m) ex ℤ)
    (S : ∀ j : ex, QuantumSeed (1 : ℤˣ) K ({(j : Fin m)} : Finset (Fin m))) : Prop where
  /-- The toric frames agree. -/
  sameFrame : ∀ i j, (S i).SameFrame (S j)
  /-- The variables are the members of the family. -/
  variable_eq : ∀ j l, (S j).M (Pi.single l 1) = T.1 l
  /-- The exchange matrices are the columns. -/
  column_eq : ∀ j l, (S j).B l (onlyLabel j) = T.2 l j

namespace IsColumnFamily

variable {T : (Fin m → K) × Matrix (Fin m) ex ℤ}
  {S : ∀ j : ex, QuantumSeed (1 : ℤˣ) K ({(j : Fin m)} : Finset (Fin m))} (h : IsColumnFamily T S)

include h

/-- The form of the common toric frame pairs the vectors with a column of the exchange matrix to
positive multiples of their entries, also after a mutation. -/
theorem exists_form_mutE (k j : ex) : ∃ D : ℤ, 0 < D ∧ ∀ α : Fin m → ℤ,
    (S k).form ((S k).mutE (onlyLabel k) α) ((S k).mutE (onlyLabel k)
      fun l => matrixMutation (fun i : ex => (i : Fin m)) T.2 k l j) = α j * D := by
  obtain ⟨D, hD₀, hD⟩ := (S k).exists_form_col
  obtain ⟨D', hD'₀, hD'⟩ := (S j).exists_form_col
  have hk : (S k).col (onlyLabel k) = fun l => T.2 l k := funext (h.column_eq k)
  have hj : (S j).col (onlyLabel j) = fun l => T.2 l j := funext (h.column_eq j)
  have hB : T.2 k k = 0 := by rw [← h.column_eq k k]; exact (S k).B_self (onlyLabel k)
  replace hD : ∀ α, (S k).form α (fun l => T.2 l k) = α k * D k := fun α => hk ▸ hD α (onlyLabel k)
  replace hD' : ∀ α, (S k).form α (fun l => T.2 l j) = α j * D' j := fun α => by
    rw [← (h.sameFrame k j).form_eq, ← hj]
    exact hD' α (onlyLabel j)
  have hself : ∀ α, (S k).mutE (onlyLabel k) α k = -α k := (S k).mutE_apply_self (onlyLabel k)
  have hne : ∀ (α : Fin m → ℤ) {l : Fin m}, l ≠ k →
      (S k).mutE (onlyLabel k) α l = α l + α k * max (T.2 l k) 0 := fun α l hl => by
    rw [← h.column_eq k l]
    exact (S k).mutE_apply_of_ne (onlyLabel k) α hl
  by_cases hkj : j = k
  · subst hkj
    refine ⟨D j, hD₀ j, fun α => ?_⟩
    have e : (S j).mutE (onlyLabel j)
        (fun l => matrixMutation (fun i : ex => (i : Fin m)) T.2 j l j) = -fun l => T.2 l j := by
      funext l
      rcases eq_or_ne l j with rfl | hl
      · rw [hself, matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl), Pi.neg_apply, hB]
        simp
      · rw [hne _ hl, matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl),
          matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl), hB]
        simp
    rw [e, form_neg_right, hD, hself, neg_mul, neg_neg]
  · refine ⟨D' j, hD'₀ j, fun α => ?_⟩
    have hkj' : (j : Fin m) ≠ k := fun e => hkj (Subtype.ext e)
    have e : (S k).mutE (onlyLabel k)
        (fun l => matrixMutation (fun i : ex => (i : Fin m)) T.2 k l j) =
          (fun l => T.2 l j) + max (-T.2 k j) 0 • fun l => T.2 l k := by
      funext l
      have hkk := matrixMutation_of_eq (fun i : ex => (i : Fin m)) T.2 k k j (Or.inl rfl)
      rcases eq_or_ne l k with rfl | hl
      · rw [hself, hkk]
        simp [hB]
      · rw [hne _ hl, hkk, matrixMutation_of_ne _ _ _ _ _ hl hkj]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have hsym : T.2 k j * D k = -(T.2 j k * D' j) := by
      rw [← hD fun l => T.2 l j, form_skew, hD']
    have hmax : max (T.2 j k) 0 * D' j = max (-T.2 k j) 0 * D k := by
      rw [max_mul_of_nonneg _ _ (hD'₀ j).le, max_mul_of_nonneg _ _ (hD₀ k).le, neg_mul, hsym,
        neg_neg, zero_mul, zero_mul]
    rw [e, form_add_right, form_smul_right, hD, hD', hself, hne _ hkj']
    linear_combination α k * hmax

/-- The mutation of a pair has seeds of its columns: their toric frame is that of the mutation of
the seed of the column of the direction. -/
theorem exists_mutationAt (k : ex) :
    ∃ S' : ∀ j : ex, QuantumSeed (1 : ℤˣ) K ({(j : Fin m)} : Finset (Fin m)),
      IsColumnFamily (mutationAt k T.1 T.2) S' ∧ S' k = (S k).mutate (onlyLabel k) := by
  have hdiag : ∀ j : ex, matrixMutation (fun i : ex => (i : Fin m)) T.2 k j j = 0 := fun j => by
    obtain ⟨D, hD, hform⟩ := h.exists_form_mutE k j
    exact (mul_eq_zero.1 ((hform _).symm.trans ((S k).form_self _))).resolve_right hD.ne'
  let S' : ∀ j : ex, QuantumSeed (1 : ℤˣ) K ({(j : Fin m)} : Finset (Fin m)) := fun j =>
    { (S k).mutate (onlyLabel k) with
      B := Matrix.of fun l _ => matrixMutation (fun i : ex => (i : Fin m)) T.2 k l j
      principal_skew := fun a b => by
        rw [Matrix.of_apply, Matrix.of_apply, Finset.mem_singleton.1 a.2,
          Finset.mem_singleton.1 b.2, hdiag, neg_zero]
      compatible := by
        obtain ⟨D, hD, hform⟩ := h.exists_form_mutE k j
        refine ⟨fun _ => D, fun _ => hD, (compatible_iff_form _ _ _).2 fun α l => ?_⟩
        rw [Finset.mem_singleton.1 l.2, ← hform α]
        exact (S k).dotProduct_mutationE (onlyLabel k) α _ }
  refine ⟨S', ⟨fun i j => ⟨rfl, rfl⟩, fun j l => ?_, fun j l => rfl⟩,
    QuantumSeed.ext (Matrix.ext fun l a => ?_) rfl rfl⟩
  · change (S k).mutM (onlyLabel k) (Pi.single l 1) = _
    rcases eq_or_ne l k with rfl | hl
    · have hx : ∀ i, T.1 i ≠ 0 := fun i => h.variable_eq k i ▸ (S k).M_ne_zero _
      have hM : ∀ e : Fin m → ℤ, (S k).M (fun i => max (e i) 0 - (Pi.single (k : Fin m) 1 :
          Fin m → ℤ) i) = (∏ i, T.1 i ^ (e i).toNat) / T.1 k := fun e => by
        rw [M_eq_prod_zpow]
        simp only [h.variable_eq, zpow_sub₀ (hx _), Finset.prod_div_distrib,
          ← Int.toNat_eq_max, zpow_natCast]
        congr 1
        rw [Fintype.prod_eq_single (k : Fin m) fun i hi => by rw [Pi.single_eq_of_ne hi, zpow_zero],
          Pi.single_eq_same, zpow_one]
      simp only [mutationAt, Function.update_self, add_div, ← hM, ← h.column_eq k]
      exact (S k).mutM_single (onlyLabel k)
    · have h0 : (Pi.single l 1 : Fin m → ℤ) (onlyLabel k) = 0 := Pi.single_eq_of_ne hl.symm _
      rw [(S k).mutM_of_eq_zero (onlyLabel k) h0, h.variable_eq]
      exact (Function.update_of_ne hl _ _).symm
  · obtain rfl : a = onlyLabel k := Subtype.ext (Finset.mem_singleton.1 a.2)
    change matrixMutation _ T.2 k l k = matrixMutation _ (S k).B (onlyLabel k) l (onlyLabel k)
    rw [matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl), matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl),
      h.column_eq]

omit h in
/-- **The Laurent phenomenon.** The members of a family reached by mutations lie in the torus of the
first family. -/
theorem mem_torus {T' : (Fin m → K) × Matrix (Fin m) ex ℤ} (hT : LabelledReachable T T')
    (h : IsColumnFamily T S) (j : ex) (l : Fin m) : T'.1 l ∈ (S j).torus := by
  refine (S j).upperBound_le_torus ?_
  induction hT using Relation.ReflTransGen.head_induction_on generalizing S j with
  | refl =>
    rw [← h.variable_eq j l]
    exact (S j).M_mem_upperBound fun i _ => by
      rcases eq_or_ne i l with rfl | hi <;> simp [*]
  | @head T U hstep _ ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨S', h', hk⟩ := h.exists_mutationAt k
    have hy : T'.1 l ∈ (S k).upperBound := by
      rw [← upperBound_mutate _ (onlyLabel k), ← hk]
      exact ih h' k
    by_cases hkj : j = k
    · exact hkj ▸ hy
    have hy' := (S k).mem_upperBound.1 hy
    refine (S j).mem_upperBound.2 ⟨(h.sameFrame k j).torus_eq ▸ hy'.1, fun i => ?_⟩
    obtain rfl : i = onlyLabel j := Subtype.ext (Finset.mem_singleton.1 i.2)
    refine (S k).mem_torus_mutate_of_mem_torus_mutate (h.sameFrame k j) (i := onlyLabel k)
      (fun e => hkj (Subtype.ext e.symm)) (hk ▸ h'.sameFrame k j) ?_ (fun i hi => ?_) hy'.1
      (hy'.2 _) (((S' j).mem_upperBound.1 (ih h' j)).2 _)
    · rw [h'.column_eq, h.column_eq]
      exact matrixMutation_of_eq _ _ _ _ _ (Or.inl rfl)
    · rw [h'.column_eq, h.column_eq, h.column_eq, h.column_eq]
      exact matrixMutation_of_ne _ _ _ _ _ hi hkj

end IsColumnFamily

end SharedLemmas
