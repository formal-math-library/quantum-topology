/-
Comarks of a Cartan datum: the expansion of the coroot of the highest root, and the dual Coxeter
number as one more than their sum.
-/
import Canon.RootSystem.Comark
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.TypeAHighest

/-!
# Comarks

For a Cartan datum `C` with highest root `θ`, the pairing `x ↦ ⟨x, θ^∨⟩` is additive in the
weight `x`, so it is determined by its values `a_i^∨ = ⟨ϖ_i, θ^∨⟩` on the fundamental weights,
the comarks:

* `CartanDatum.corootPairing_highestRoot_eq_sum_comark`: `⟨x, θ^∨⟩ = ∑ i, a_i^∨ ⟨x, α_i^∨⟩`,
  that is `θ^∨ = ∑ i, a_i^∨ α_i^∨`, and the comarks are the only coefficients with this property
  (`CartanDatum.eq_comark_of_forall_corootPairing`);
* `CartanDatum.comark_mul_rootNorm`: `a_i^∨ (θ, θ) = θ_i (α_i, α_i)`;
* `CartanDatum.dualCoxeterNumberOfComarks_eq_dualCoxeterNumber`: `1 + ∑ i, a_i^∨` is the number
  `⟨ρ, θ^∨⟩ + 1`;
* the values: in type `A_n` all comarks are `1` and the number is `n + 1`; in type `B₂` the
  comarks are `1, 1` and the number is `3`; in type `G₂` they are `1, 2` and the number is `4`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The pairing of a weight with the coroot of a simple root is the coordinate of the weight:
`⟨x, α_i^∨⟩ = x i`. -/
theorem corootPairing_single_left (i : I) (x : I → ℤ) :
    C.corootPairing (Pi.single i 1) x = x i := by
  rw [corootPairing, rootNorm_single, form_single_left, ← mul_assoc]
  have hd : (2 * (C.d i : ℤ)) ≠ 0 := by
    have := C.d_pos i
    positivity
  exact Int.mul_ediv_cancel_left _ hd

/-- The pairing with the coroot of the highest root is the combination of its values on the
fundamental weights: `⟨x, θ^∨⟩ = ∑ i, x i ⟨ϖ_i, θ^∨⟩`. -/
theorem corootPairing_highestRoot_eq_sum (x : I → ℤ) :
    C.corootPairing C.highestRoot x =
      ∑ i, x i * C.corootPairing C.highestRoot (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℤ) : I → ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  let f : (I → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (C.corootPairing C.highestRoot) C.corootPairing_highestRoot_add
  have hf : ∀ y, f y = C.corootPairing C.highestRoot y := fun _ => rfl
  conv_lhs => rw [hx]
  rw [← hf, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hf, smul_eq_mul]

omit [Fintype I] in
/-- The fundamental weights are dominant. -/
theorem isDominant_single (i : I) : C.IsDominant (Pi.single i 1) := by
  intro j
  rw [Pi.single_apply]
  split_ifs <;> decide

/-- The comark `a_i^∨` is the pairing `⟨ϖ_i, θ^∨⟩` of the coroot of the highest root with the
`i`-th fundamental weight; this pairing is not negative. -/
theorem comark_cast (i : I) :
    (C.comark i : ℤ) = C.corootPairing C.highestRoot (Pi.single i 1) :=
  Int.toNat_of_nonneg (C.corootPairing_highestRoot_nonneg (C.isDominant_single i))

/-- The comarks are the coefficients of the simple coroots in the coroot of the highest root:
`⟨x, θ^∨⟩ = ∑ i, a_i^∨ ⟨x, α_i^∨⟩` for every weight `x`, where `⟨x, α_i^∨⟩ = x i`. -/
theorem corootPairing_highestRoot_eq_sum_comark (x : I → ℤ) :
    C.corootPairing C.highestRoot x = ∑ i, (C.comark i : ℤ) * x i := by
  rw [corootPairing_highestRoot_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [comark_cast, mul_comm]

/-- The comarks are the only coefficients `c` with `⟨x, θ^∨⟩ = ∑ i, c i ⟨x, α_i^∨⟩` for all
weights `x`. -/
theorem eq_comark_of_forall_corootPairing {c : I → ℤ}
    (h : ∀ x : I → ℤ, C.corootPairing C.highestRoot x = ∑ i, c i * x i) (i : I) :
    c i = C.comark i := by
  rw [comark_cast, h]
  simp [Pi.single_apply]

/-- The comark in terms of the highest root `θ = ∑ i, θ_i α_i`:
`a_i^∨ (θ, θ) = θ_i (α_i, α_i)`, with `(α_i, α_i) = 2 d i`. -/
theorem comark_mul_rootNorm (i : I) :
    (C.comark i : ℤ) * C.rootNorm C.highestRoot = C.highestRoot i * (2 * C.d i) := by
  rw [comark_cast]
  rcases C.highestRoot_eq_zero_or_mem_roots with h | h
  · simp [h, rootNorm_zero]
  · rw [corootPairing_mul_rootNorm C h, form]
    simp [Pi.single_apply]
    ring

/-- The sum of the comarks is the pairing `⟨ρ, θ^∨⟩` of the coroot of the highest root with the
Weyl vector. -/
theorem sum_comark : ((∑ i, C.comark i : ℕ) : ℤ) = C.corootPairing C.highestRoot C.rho := by
  rw [corootPairing_highestRoot_eq_sum_comark, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [rho, mul_one]

/-- The dual Coxeter number `1 + ∑ i, a_i^∨` is the number `⟨ρ, θ^∨⟩ + 1`, for every Cartan
datum. -/
theorem dualCoxeterNumberOfComarks_eq_dualCoxeterNumber :
    C.dualCoxeterNumberOfComarks = C.dualCoxeterNumber := by
  rw [dualCoxeterNumberOfComarks, dualCoxeterNumber, ← sum_comark, Int.toNat_natCast, add_comm]

/-- For a datum with a greatest root the comarks are positive. -/
theorem comark_pos (h : ∃ θ, IsGreatest C.roots θ) (i : I) : 0 < C.comark i := by
  have hθ := isGreatest_greatestRoot h
  have hmem : C.highestRoot ∈ C.roots := hθ.1
  have hle : (1 : ℤ) ≤ C.highestRoot i := by
    have := hθ.2 (C.single_mem_roots i) i
    rwa [Pi.single_eq_same] at this
  have hnorm := C.rootNorm_pos_of_mem_roots hmem
  have hkey := C.comark_mul_rootNorm i
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hpos : (0 : ℤ) < (C.comark i : ℤ) * C.rootNorm C.highestRoot := by
    rw [hkey]
    positivity
  have : (0 : ℤ) < (C.comark i : ℤ) := by
    by_contra hneg
    have h0 : (C.comark i : ℤ) = 0 := le_antisymm (not_lt.mp hneg) (Int.natCast_nonneg _)
    rw [h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  exact_mod_cast this

/-- For a datum without a greatest root the comarks are `0`. -/
theorem comark_eq_zero_of_not_exists (h : ¬ ∃ θ, IsGreatest C.roots θ) (i : I) :
    C.comark i = 0 := by
  have h0 : C.highestRoot = 0 := greatestRoot_eq_zero h
  rw [comark, h0, corootPairing_zero_left]
  rfl

/-- For a datum without a greatest root the number `1 + ∑ i, a_i^∨` is `1`. -/
theorem dualCoxeterNumberOfComarks_eq_one_of_not_exists (h : ¬ ∃ θ, IsGreatest C.roots θ) :
    C.dualCoxeterNumberOfComarks = 1 := by
  rw [dualCoxeterNumberOfComarks, Finset.sum_eq_zero fun i _ => C.comark_eq_zero_of_not_exists h i,
    add_zero]

/-! ### Examples -/

/-- The positive number `1 + ∑ i, a_i^∨`. -/
theorem dualCoxeterNumberOfComarks_pos : 0 < C.dualCoxeterNumberOfComarks := by
  rw [dualCoxeterNumberOfComarks]
  exact Nat.lt_add_right _ Nat.one_pos

/-- In type `A_n` all comarks are `1`. -/
theorem typeA_comark (n : ℕ) (i : Fin n) : (typeA n).comark i = 1 := by
  have hn : 1 ≤ n := Nat.one_le_of_lt i.2
  have hkey := (typeA n).comark_mul_rootNorm i
  obtain ⟨j, hj⟩ := (typeA n).exists_rootNorm_eq_of_mem_roots (typeA_isGreatest_roots hn).1
  have hd : ∀ k, (typeA n).d k = 1 := fun _ => rfl
  rw [typeA_highestRoot, hj, hd, hd] at hkey
  have : ((typeA n).comark i : ℤ) = 1 := by
    simpa using hkey
  exact_mod_cast this

/-- The dual Coxeter number of type `A_n`, as one more than the sum of the comarks, is
`n + 1`. -/
theorem typeA_dualCoxeterNumberOfComarks (n : ℕ) :
    (typeA n).dualCoxeterNumberOfComarks = n + 1 := by
  rw [dualCoxeterNumberOfComarks_eq_dualCoxeterNumber, typeA_dualCoxeterNumber]

/-- The comarks of type `B₂` are `1` and `1`; the highest root is `2 α₁ + α₂`. -/
theorem typeB2_comark : typeB2.comark 0 = 1 ∧ typeB2.comark 1 = 1 := by
  rw [comark, comark, typeB2_highestRoot]
  decide

/-- The dual Coxeter number of type `B₂`, as one more than the sum of the comarks, is `3`. -/
theorem typeB2_dualCoxeterNumberOfComarks : typeB2.dualCoxeterNumberOfComarks = 3 := by
  rw [dualCoxeterNumberOfComarks_eq_dualCoxeterNumber, typeB2_dualCoxeterNumber]

/-- The comarks of type `G₂` are `1` and `2`; the highest root is `3 α₁ + 2 α₂`. -/
theorem typeG2_comark : typeG2.comark 0 = 1 ∧ typeG2.comark 1 = 2 := by
  rw [comark, comark, typeG2_highestRoot]
  decide

/-- The dual Coxeter number of type `G₂`, as one more than the sum of the comarks, is `4`. -/
theorem typeG2_dualCoxeterNumberOfComarks : typeG2.dualCoxeterNumberOfComarks = 4 := by
  rw [dualCoxeterNumberOfComarks_eq_dualCoxeterNumber, typeG2_dualCoxeterNumber]

end CartanDatum

end QuantumGroup
