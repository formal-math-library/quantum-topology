/-
The sum of the comarks.
-/
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.RootSystem.Comark

/-!
# The sum of the comarks

## Main results

* `CartanDatum.corootPairing_highestRoot_eq_sum_comark`: `⟨x, θ^∨⟩ = ∑ i, a_i^∨ ⟨x, α_i^∨⟩`,
  that is `θ^∨ = ∑ i, a_i^∨ α_i^∨`, and the comarks are the only coefficients with this property
  (`CartanDatum.eq_comark_of_forall_corootPairing`);
* `CartanDatum.comark_mul_rootNorm`: `a_i^∨ (θ, θ) = θ_i (α_i, α_i)`;
* `CartanDatum.dualCoxeterNumberOfComarks_eq_dualCoxeterNumber`: `1 + ∑ i, a_i^∨` is the number
  `⟨ρ, θ^∨⟩ + 1`;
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

end CartanDatum

end QuantumGroup
