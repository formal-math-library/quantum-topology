/-
The form on weights and the Casimir numbers of type A in coordinates.
-/
import Canon.Lemmas.RootSystem.TypeASchur
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.TypeACabling.Weights

/-!
# The form on the weights of type `A`

* `CartanDatum.scaledWeightForm_typeAWeight`: in coordinates `f`, `g` the form on weights, times
  `n + 1`, is `(n + 1) ∑ f g - (∑ f) (∑ g)`.
* `CartanDatum.form_twoRho_typeAWeight_single`: `(2ρ, ε_j) = n - 2 j`.
* `CartanDatum.scaledWeightForm_typeAWeight_casimir`: the Casimir number of a weight through the
  content sum `∑ i, a i (a i - 1 - 2 i)` of its sequence.
-/

namespace QuantumGroup

namespace CartanDatum

open Finset

variable {n : ℕ}

/-- The partial sums `i ↦ f 0 + ⋯ + f i` of a vector of coordinates. -/
def typeAPartialSum (f : Fin (n + 1) → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ univ.filter (fun j : Fin (n + 1) => (j : ℕ) < k), f j

/-- One more term. -/
theorem typeAPartialSum_succ (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    typeAPartialSum f ((j : ℕ) + 1) = typeAPartialSum f j + f j := by
  rw [typeAPartialSum, typeAPartialSum, add_comm _ (f j), ← sum_insert (by simp)]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp [le_iff_eq_or_lt, Fin.ext_iff]

/-- All the terms. -/
theorem typeAPartialSum_top (f : Fin (n + 1) → ℤ) :
    typeAPartialSum f (n + 1) = ∑ j, f j := by
  rw [typeAPartialSum, filter_true_of_mem fun j _ => j.isLt]

/-- The simple roots are the weights of `e_i - e_(i+1)`. -/
theorem simpleRoot_typeA (i : Fin n) :
    (typeA n).simpleRoot i = typeAWeight n (Pi.single i.castSucc 1 - Pi.single i.succ 1) := by
  have h := simpleReflection_typeAWeight i (Pi.single i.castSucc 1)
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [Pi.single_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left, simpleReflection,
    typeAWeight_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, sub_zero, one_smul] at h
  rw [map_sub, ← h, sub_sub_cancel]

/-- A vector of coordinates of sum zero gives a weight of the root lattice, with the partial
sums as coefficients. -/
theorem toWeight_typeAPartialSum {f : Fin (n + 1) → ℤ} (hf : ∑ j, f j = 0) :
    (typeA n).toWeight (fun i : Fin n => typeAPartialSum f ((i : ℕ) + 1)) = typeAWeight n f := by
  have h : (∑ i : Fin n, typeAPartialSum f ((i : ℕ) + 1) •
      ((Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (n + 1) → ℤ))) = f := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      sum_sub_distrib]
    have e1 : (∑ i : Fin n, typeAPartialSum f ((i : ℕ) + 1) *
        (Pi.single i.castSucc 1 : Fin (n + 1) → ℤ) j) = typeAPartialSum f ((j : ℕ) + 1) := by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · rw [sum_eq_single i (fun k _ hk => by
          rw [Pi.single_eq_of_ne (fun e => hk (Fin.castSucc_injective _ e).symm), mul_zero])
          (fun h => absurd (mem_univ i) h), Pi.single_eq_same, mul_one, Fin.val_castSucc]
      · rw [Fin.val_last, typeAPartialSum_top, hf]
        exact sum_eq_zero fun k _ => by
          rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne', mul_zero]
    have e2 : (∑ i : Fin n, typeAPartialSum f ((i : ℕ) + 1) *
        (Pi.single i.succ 1 : Fin (n + 1) → ℤ) j) = typeAPartialSum f (j : ℕ) := by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · rw [sum_eq_zero fun k _ => by
          rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm, mul_zero]]
        simp [typeAPartialSum]
      · rw [sum_eq_single i (fun k _ hk => by
          rw [Pi.single_eq_of_ne (fun e => hk (Fin.succ_injective _ e).symm), mul_zero])
          (fun h => absurd (mem_univ i) h), Pi.single_eq_same, mul_one, Fin.val_succ]
    rw [e1, e2, typeAPartialSum_succ]
    ring
  conv_rhs => rw [← h, map_sum]
  rw [toWeight]
  exact sum_congr rfl fun i _ => by rw [map_zsmul, simpleRoot_typeA]

/-- Summation by parts. -/
theorem sum_typeAPartialSum_mul (f g : Fin (n + 1) → ℤ) (hf : ∑ j, f j = 0) :
    ∑ i : Fin n, typeAPartialSum f ((i : ℕ) + 1) * (g i.castSucc - g i.succ) =
      ∑ j, f j * g j := by
  have h1 : ∑ j : Fin (n + 1), f j * g j = ∑ j : Fin (n + 1),
      (typeAPartialSum f ((j : ℕ) + 1) - typeAPartialSum f j) * g j :=
    sum_congr rfl fun j _ => by rw [typeAPartialSum_succ, add_sub_cancel_left]
  simp only [h1, sub_mul, mul_sub, sum_sub_distrib]
  rw [Fin.sum_univ_castSucc fun j : Fin (n + 1) => typeAPartialSum f ((j : ℕ) + 1) * g j,
    Fin.sum_univ_succ fun j : Fin (n + 1) => typeAPartialSum f (j : ℕ) * g j, Fin.val_last,
    typeAPartialSum_top, hf, zero_mul, add_zero]
  simp [typeAPartialSum]

/-- The coordinates `i ↦ w i + ⋯ + w (n-1)` have the weight `w`. -/
theorem exists_typeAWeight_eq (w : Fin n → ℤ) :
    ∃ f : Fin (n + 1) → ℤ, typeAWeight n f = w ∧
      ∑ j, f j = ∑ i : Fin n, ((i : ℤ) + 1) * w i := by
  refine ⟨fun j => ∑ i : Fin n, if (j : ℕ) ≤ i then w i else 0, funext fun k => ?_, ?_⟩
  · rw [typeAWeight_apply, ← sum_sub_distrib, sum_eq_single k]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ k := fun e => hi (Fin.ext e)
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · intro h
      exact absurd (mem_univ k) h
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have h : (univ.filter fun j : Fin (n + 1) => (j : ℕ) ≤ i) = Finset.Iic i.castSucc := by
      ext j
      simp [Fin.le_def]
    rw [h, Fin.card_Iic, Fin.val_castSucc]
    push_cast
    ring

/-- **The form on weights in coordinates.**  Its integer numerator at the weights of `f` and `g`
is `(n + 1) ∑ f g - (∑ f) (∑ g)`. -/
theorem scaledWeightForm_typeAWeight (f g : Fin (n + 1) → ℤ) :
    (typeA n).scaledWeightForm (typeAWeight n f) (typeAWeight n g) =
      ((n : ℤ) + 1) * ∑ j, f j * g j - (∑ j, f j) * ∑ j, g j := by
  have hN : ((n : ℤ) + 1) ≠ 0 := by omega
  set F : Fin (n + 1) → ℤ := fun j => ((n : ℤ) + 1) * f j - ∑ k, f k with hF
  have hF0 : ∑ j, F j = 0 := by
    simp [hF, sum_sub_distrib, ← mul_sum]
  have hFw : typeAWeight n F = ((n : ℤ) + 1) • typeAWeight n f := by
    funext k
    simp only [hF, typeAWeight_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine mul_left_cancel₀ hN ?_
  rw [← scaledWeightForm_smul_left, ← hFw, ← toWeight_typeAPartialSum hF0,
    scaledWeightForm_toWeight_left, index_typeA, form]
  congr 1
  have h := sum_typeAPartialSum_mul F g hF0
  refine (sum_congr rfl fun i _ => ?_).trans (h.trans ?_)
  · rw [typeAWeight_apply]
    simp [typeA, ofSymm]
  · simp only [hF, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]

/-- The pairing of the sum of the positive roots with the weight of a coordinate vector:
`(2ρ, ε_j) = n - 2 j`. -/
theorem form_twoRho_typeAWeight_single (j : Fin (n + 1)) :
    (typeA n).form (⇑(typeA n).twoRho) (typeAWeight n (Pi.single j 1)) =
      (n : ℤ) - 2 * (j : ℕ) := by
  set D : Fin (n + 1) → ℤ := fun i => (n : ℤ) - 2 * (i : ℕ) with hD
  have hD0 : ∑ i, D i = 0 := by
    have h := Equiv.sum_comp Fin.revPerm D
    have h2 : ∀ i, D (Fin.revPerm i) = -D i := fun i => by
      have := i.isLt
      simp only [hD, Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [h2, sum_neg_distrib] at h
    omega
  have h2ρ : typeAWeight n D = (typeA n).toWeight (⇑(typeA n).twoRho) := by
    rw [(isFiniteType_typeA n).toWeight_twoRho]
    funext i
    simp only [hD, typeAWeight_apply, rho, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ,
      nsmul_eq_mul]
    push_cast
    ring
  rw [← toWeight_typeAPartialSum hD0] at h2ρ
  rw [← (isFiniteType_typeA n).toWeight_injective h2ρ, form]
  refine (sum_congr rfl fun i _ => ?_).trans
    ((sum_typeAPartialSum_mul D (Pi.single j 1) hD0).trans ?_)
  · rw [typeAWeight_apply]
    simp [typeA, ofSymm]
  · rw [sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero])
      (fun h => absurd (mem_univ _) h), Pi.single_eq_same, mul_one]

/-- **The Casimir number in coordinates.**  With `S = ∑ a` and `κ = ∑ i, a i (a i - 1 - 2 i)`,
twice the content sum, it is `(n + 1) (κ + (n + 1) S) - S ^ 2`. -/
theorem scaledWeightForm_typeAWeight_casimir (a : Fin (n + 1) → ℤ) :
    (typeA n).scaledWeightForm (typeAWeight n a)
        (typeAWeight n a + 2 • (typeA n).rho) =
      ((n : ℤ) + 1) * (∑ i, a i * (a i - 1 - 2 * (i : ℕ)) + ((n : ℤ) + 1) * ∑ i, a i) -
        (∑ i, a i) ^ 2 := by
  set g : Fin (n + 1) → ℤ := fun i => a i + ((n : ℤ) - 2 * (i : ℕ)) with hg
  have hgw : typeAWeight n g = typeAWeight n a + 2 • (typeA n).rho := by
    funext i
    simp only [hg, typeAWeight_apply, Pi.add_apply, Pi.smul_apply, Fin.val_castSucc,
      Fin.val_succ]
    simp only [rho, nsmul_eq_mul]
    push_cast
    ring
  have h0 : ∑ i : Fin (n + 1), ((n : ℤ) - 2 * (i : ℕ)) = 0 := by
    have h := Equiv.sum_comp Fin.revPerm fun i : Fin (n + 1) => (n : ℤ) - 2 * (i : ℕ)
    have h2 : ∀ i : Fin (n + 1), ((n : ℤ) - 2 * ((Fin.revPerm i : Fin (n + 1)) : ℕ)) =
        -((n : ℤ) - 2 * (i : ℕ)) := fun i => by
      have := i.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [h2, sum_neg_distrib] at h
    omega
  have hS : ∑ i, g i = ∑ i, a i := by rw [hg, sum_add_distrib, h0, add_zero]
  rw [← hgw, scaledWeightForm_typeAWeight, hS]
  simp only [hg, mul_sum, ← sum_add_distrib, ← pow_two]
  congr 1
  exact sum_congr rfl fun i _ => by ring

end CartanDatum

end QuantumGroup
