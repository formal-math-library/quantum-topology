/-
A simple Cartan datum with lacing number `3` is of type `G₂`, and an odd order prime to `3` in
type `G₂` is prime to the lacing number.
-/
import Canon.Lemmas.Tilting.Linkage.Separation
import Canon.RootSystem.Datum

/-!
# Triple bonds in a simple Cartan datum

The lacing number of a simple Cartan datum is `1`, `2` or `3`
(`QuantumGroup.CartanDatum.IsSimple.lacingNumber_eq_one_or_two_or_three`).  Here the value `3` is
shown to occur for the type `G₂` only: a simple root of square length `2` and one of square
length `6` that are not orthogonal are joined by a triple bond, and the positivity of the form
on the vectors `2 α_i + α_j + α_k` and `3 α_i + 2 α_j + α_k` forbids a third simple root joined
to either of them.  No classification of the Cartan matrices of finite type is used.

## Main results

* `QuantumGroup.CartanDatum.rootNorm_smul_single_add`: the square length of a combination of
  three simple roots.
* `QuantumGroup.CartanDatum.IsSimple.hasFactorG2_of_lacingNumber_eq_three`,
  `QuantumGroup.CartanDatum.IsSimple.lacingNumber_eq`: a simple datum with lacing number `3` has
  a factor of type `G₂`.
* `QuantumGroup.CartanDatum.coprime_lacingNumber_of_odd`: an odd number that is prime to `3` when
  the datum has a factor of type `G₂` is prime to the lacing number of a simple datum.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The square length of a combination `x α_i + y α_j + z α_k` of three simple roots, in terms
of the pairings `(α_p, α_q) = d p * a p q`. -/
theorem rootNorm_smul_single_add (i j k : I) (x y z : ℤ) :
    C.rootNorm (x • Pi.single i 1 + y • Pi.single j 1 + z • Pi.single k 1) =
      2 * C.d i * x ^ 2 + 2 * C.d j * y ^ 2 + 2 * C.d k * z ^ 2
        + 2 * x * y * (C.d i * C.cartan i j) + 2 * x * z * (C.d i * C.cartan i k)
        + 2 * y * z * (C.d j * C.cartan j k) := by
  simp only [rootNorm_add, rootNorm_smul, rootNorm_single, toWeight_smul, form_add_left,
    form_smul_left, form_smul_right, form_single_left, toWeight_single, simpleRoot]
  ring

variable {C}

/-- A simple Cartan datum with lacing number `3` has a factor of type `G₂`: the two simple
roots of a triple bond are joined to no other simple root. -/
theorem IsSimple.hasFactorG2_of_lacingNumber_eq_three (hC : C.IsSimple)
    (h3 : C.lacingNumber = 3) : C.HasFactorG2 := by
  obtain ⟨i₀, hmax, hl⟩ := hC.exists_lacingNumber_eq_d
  obtain ⟨hfin, hind, j₀, hj₀⟩ := hC
  rw [h3] at hl
  -- every symmetrizer is `1` or `3`
  have hd : ∀ k, C.d k = 1 ∨ C.d k = 3 := by
    intro k
    have hk := hmax k
    obtain ⟨r, hr, h | h⟩ := hfin.exists_d_eq_mul hind k i₀
    · rcases hr with rfl | rfl | rfl <;> omega
    · rcases hr with rfl | rfl | rfl <;> omega
  -- a short and a long simple root that are not orthogonal
  obtain ⟨i, hi, j, hj, hij⟩ : ∃ i, C.d i = 1 ∧ ∃ j, C.d j = 3 ∧ C.cartan i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hS := hind.2 (Finset.univ.filter fun i => C.d i = 1)
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩ (by
        intro i hi j hj
        rw [Finset.mem_filter] at hi hj
        exact hcon i hi.2 j ((hd j).resolve_left fun h => hj ⟨Finset.mem_univ j, h⟩))
    have hi₀ := Finset.mem_univ i₀
    rw [← hS, Finset.mem_filter] at hi₀
    omega
  have hne : i ≠ j := by
    rintro rfl
    omega
  have hsymm := C.symm i j
  rw [hi, hj] at hsymm
  push_cast at hsymm
  have hnp := C.cartan_nonpos i j hne
  -- the bond is triple: the vector `2 α_i + α_j` has positive square length
  have h2 := hfin ((2 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 + (0 : ℤ) • Pi.single j 1) (by
    intro h0
    have := congrFun h0 j
    simp [hne] at this)
  rw [rootNorm_smul_single_add, hi, hj] at h2
  push_cast at h2
  have hji : C.cartan j i = -1 := by omega
  have hij3 : C.cartan i j = -3 := by omega
  refine ⟨i, j, hij3, hji, fun k hki hkj => ⟨fun hik => ?_, fun hjk => ?_⟩⟩
  · -- a third simple root joined to the short one: `2 α_i + α_j + α_k`
    have h := hfin ((2 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 + (1 : ℤ) • Pi.single k 1) (by
      intro h0
      have := congrFun h0 j
      simp [hne, Ne.symm hkj] at this)
    rw [rootNorm_smul_single_add, hi, hj, hij3] at h
    push_cast at h
    have hs := C.symm i k
    rw [hi] at hs
    push_cast at hs
    have hik' : C.cartan i k < 0 := hik
    have hki' : C.cartan k i ≤ -1 := by
      have h0 := C.cartan_nonpos k i hki
      have h1 : C.cartan k i ≠ 0 := fun h => hik'.ne ((C.cartan_eq_zero_iff i k).mpr h)
      omega
    have hjk := C.cartan_nonpos j k (Ne.symm hkj)
    have hdk : (1 : ℤ) ≤ C.d k := by exact_mod_cast C.d_pos k
    nlinarith
  · -- a third simple root joined to the long one: `3 α_i + 2 α_j + α_k`
    have h := hfin ((3 : ℤ) • Pi.single i 1 + (2 : ℤ) • Pi.single j 1 + (1 : ℤ) • Pi.single k 1) (by
      intro h0
      have := congrFun h0 k
      simp [hki, hkj] at this)
    rw [rootNorm_smul_single_add, hi, hj, hij3] at h
    push_cast at h
    have hjk' : C.cartan j k < 0 := hjk
    have hik := C.cartan_nonpos i k (Ne.symm hki)
    have hdk : (C.d k : ℤ) ≤ 3 := by
      have := hmax k
      rw [← hl] at this
      exact_mod_cast this
    linarith

/-- The lacing number of a simple Cartan datum is `1`, `2` or `3`, and it is `3` only when the
datum has a factor of type `G₂`. -/
theorem IsSimple.lacingNumber_eq (hC : C.IsSimple) :
    C.lacingNumber = 1 ∨ C.lacingNumber = 2 ∨ (C.lacingNumber = 3 ∧ C.HasFactorG2) := by
  rcases hC.lacingNumber_eq_one_or_two_or_three with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, hC.hasFactorG2_of_lacingNumber_eq_three h⟩)

variable (C)

/-- An odd number `ℓ` that is not divisible by `3` when the datum has a factor of type `G₂` is
prime to the lacing number of a simple Cartan datum: the lacing number is `1`, `2` or `3`, and
`3` only in type `G₂`. -/
theorem coprime_lacingNumber_of_odd (hC : C.IsSimple) {ℓ : ℕ} (hodd : Odd ℓ)
    (hG : C.HasFactorG2 → ¬ 3 ∣ ℓ) : ℓ.Coprime C.lacingNumber := by
  rcases hC.lacingNumber_eq with h | h | ⟨h, hG2⟩
  · rw [h]
    exact Nat.coprime_one_right ℓ
  · rw [h]
    exact Nat.coprime_two_right.mpr hodd
  · rw [h]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (hG hG2)).symm

end CartanDatum

end QuantumGroup
