import Canon.QuantumGroup.CartanQ
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The elements `Q(n, δ)` of the Cartan part are linearly independent

The element `Q(n, δ)` of Habiro and Lê is a Laurent polynomial in the Cartan generators `K_j`. In
one variable the factor `Q^ev(n)` vanishes at `K = ± v_j ^ p` for the first `n` terms `p` of the
sequence `0, -1, 1, -2, 2, …`, and at no later one. So the values at these points are triangular in
`n`, and the signs tell the tuples `δ` apart.

## Main result

* `HabiroLe.linearIndependent_cartanQ`: the elements `Q(n, δ)` are linearly independent.
-/

noncomputable section

open AddMonoidAlgebra

namespace HabiroLe.CartanBasis

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The evaluation of the Laurent polynomials in the `K_j` at `K_j = x_j`. -/
def evalAt (x : ι → (RatFunc k)ˣ) : AddMonoidAlgebra (RatFunc k) (ι → ℤ) →ₐ[RatFunc k] RatFunc k :=
  AddMonoidAlgebra.lift _ _ _
    { toFun := fun μ => ∏ j, (x j : RatFunc k) ^ μ.toAdd j
      map_one' := by simp
      map_mul' := fun μ ν => by
        simp [zpow_add₀, Finset.prod_mul_distrib] }

omit [DecidableEq ι] in
/-- The value of a monomial. -/
theorem evalAt_single (x : ι → (RatFunc k)ˣ) (μ : ι → ℤ) (c : RatFunc k) :
    evalAt x (single μ c) = c * ∏ j, (x j : RatFunc k) ^ μ j := by
  simp [evalAt, lift_single]

/-- The value of a monomial in one variable. -/
theorem evalAt_single_unit (x : ι → (RatFunc k)ˣ) (j : ι) (n : ℤ) (c : RatFunc k) :
    evalAt x (single (Pi.single j n) c) = c * (x j : RatFunc k) ^ n := by
  rw [evalAt_single, Finset.prod_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
    (by simp), Pi.single_eq_same]

/-- The value of `Q(n, δ)`. -/
theorem evalAt_cartanQ (x : ι → (RatFunc k)ˣ) (d n : ι → ℕ) (δ : ι → Fin 2) :
    evalAt x (cartanQ k d n δ) =
      (∏ j, (x j : RatFunc k) ^ (-(2 * ⌊(n j : ℚ) / 2⌋)) *
        (∏ i ∈ Finset.range (n j), (1 - (RatFunc.X ^ (2 * d j)) ^ (-⌊((n j : ℚ) - 1) / 2⌋) *
            (RatFunc.X ^ (2 * d j)) ^ i * (x j : RatFunc k) ^ 2)) *
          (∏ i ∈ Finset.range (n j), (1 - RatFunc.X ^ (2 * d j) * (RatFunc.X ^ (2 * d j)) ^ i))⁻¹) *
        ∏ j, (x j : RatFunc k) ^ (δ j : ℕ) := by
  rw [cartanQ, cartanQEv, map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_prod, evalAt_single_unit, one_mul,
      show (0 : ι → ℤ) = Pi.single j 0 from (Pi.single_zero j).symm, evalAt_single_unit, zpow_zero,
      mul_one]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, evalAt_single_unit, zpow_ofNat]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, evalAt_single_unit, one_mul, zpow_one]

/-- The exponents `0, -1, 1, -2, 2, …` of the points. -/
def node (n : ℕ) : ℤ := if Even n then n / 2 else -((n + 1) / 2)


/-- The floor of a half in integers. -/
theorem floor_half (m : ℕ) : ⌊((m : ℚ) - 1) / 2⌋ = ((m : ℤ) - 1) / 2 := by
  exact_mod_cast Rat.floor_intCast_div_natCast ((m : ℤ) - 1) 2

/-- The variable is not a root of unity. -/
theorem X_zpow_eq_one {a : ℤ} (h : (RatFunc.X : RatFunc k) ^ a = 1) : a = 0 := by
  by_contra ha
  have h1 : (RatFunc.X : RatFunc k) ^ a.natAbs = 1 := by
    rcases Int.natAbs_eq a with h2 | h2
    · rw [h2, zpow_natCast] at h
      simpa using h
    · rw [h2, zpow_neg, zpow_natCast, inv_eq_one] at h
      simpa using h
  have h2 : (Polynomial.X : Polynomial k) ^ a.natAbs = 1 := RatFunc.algebraMap_injective k (by
    simpa [RatFunc.algebraMap_X] using h1)
  have := congrArg Polynomial.natDegree h2
  simp at this
  exact ha this

/-- A factor of the numerator at `K = ± v ^ (d p)`. -/
theorem factor_eq (d : ℕ) (f p : ℤ) (i : ℕ) {x : RatFunc k}
    (hx : x ^ 2 = (RatFunc.X ^ (d * p)) ^ 2) :
    1 - (RatFunc.X ^ (2 * d)) ^ (-f) * (RatFunc.X ^ (2 * d)) ^ i * x ^ 2 =
      1 - (RatFunc.X : RatFunc k) ^ (2 * d * (i - f + p)) := by
  have h0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  rw [hx, ← zpow_natCast (RatFunc.X : RatFunc k) (2 * d), ← zpow_natCast _ i, ← zpow_natCast _ 2,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add₀ h0, ← zpow_add₀ h0]
  congr 2
  push_cast
  ring

/-- The numerator of `Q^ev(m)` vanishes at the `n`-th point for `n < m`. -/
theorem prod_eq_zero_of_lt {d n m : ℕ} (h : n < m) {x : RatFunc k}
    (hx : x ^ 2 = (RatFunc.X ^ (d * node n)) ^ 2) :
    ∏ i ∈ Finset.range m, (1 - (RatFunc.X ^ (2 * d)) ^ (-⌊((m : ℚ) - 1) / 2⌋) *
      (RatFunc.X ^ (2 * d)) ^ i * x ^ 2) = 0 := by
  have hi : 0 ≤ ((m : ℤ) - 1) / 2 - node n ∧ ((m : ℤ) - 1) / 2 - node n < m := by
    rw [node]
    split_ifs with hn
    · omega
    · rw [Nat.not_even_iff_odd] at hn
      obtain ⟨a, rfl⟩ := hn
      omega
  obtain ⟨i, hi'⟩ := Int.eq_ofNat_of_zero_le hi.1
  refine Finset.prod_eq_zero (i := i) (Finset.mem_range.2 (by omega)) ?_
  rw [factor_eq d _ _ i hx, floor_half, ← hi']
  simp

/-- The numerator of `Q^ev(n)` does not vanish at the `n`-th point. -/
theorem prod_ne_zero {d n : ℕ} (hd : d ≠ 0) {x : RatFunc k}
    (hx : x ^ 2 = (RatFunc.X ^ (d * node n)) ^ 2) :
    ∏ i ∈ Finset.range n, (1 - (RatFunc.X ^ (2 * d)) ^ (-⌊((n : ℚ) - 1) / 2⌋) *
      (RatFunc.X ^ (2 * d)) ^ i * x ^ 2) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [factor_eq d _ _ i hx, floor_half, sub_ne_zero]
  intro h
  have h1 := X_zpow_eq_one h.symm
  have h2 : (i : ℤ) - ((n : ℤ) - 1) / 2 + node n = 0 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (by positivity)
    · exact h2
  rw [node] at h2
  split_ifs at h2 with hn
  · obtain ⟨a, rfl⟩ := hn
    omega
  · rw [Nat.not_even_iff_odd] at hn
    obtain ⟨a, rfl⟩ := hn
    omega

/-- The denominator of `Q^ev(n)` is not zero. -/
theorem denominator_ne_zero {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 - (RatFunc.X : RatFunc k) ^ (2 * d) * (RatFunc.X ^ (2 * d)) ^ i)) ≠
      0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [← pow_succ', ← pow_mul, sub_ne_zero, ← zpow_natCast]
  intro h
  have := X_zpow_eq_one h.symm
  have h2 : 2 * d * (i + 1) ≠ 0 := by positivity
  exact h2 (by exact_mod_cast this)


/-- The character `ε ↦ ∏ ε_j ^ δ_j` of the group of signs. -/
def signCharacter (k : Type*) [Field k] (δ : ι → Fin 2) : (ι → ℤˣ) →* RatFunc k where
  toFun ε := ∏ j, (((ε j : ℤˣ) : ℤ) : RatFunc k) ^ (δ j : ℕ)
  map_one' := by simp
  map_mul' ε ε' := by simp [mul_pow, Finset.prod_mul_distrib]

/-- Different exponents give different characters of the signs. -/
theorem signCharacter_injective (h2 : (2 : k) ≠ 0) :
    Function.Injective (signCharacter k (ι := ι)) := by
  have h2' : (-1 : RatFunc k) ≠ 1 := by
    intro h
    have h3 : (2 : RatFunc k) = 0 := by linear_combination -h
    have h4 := (map_ne_zero (algebraMap k (RatFunc k))).2 h2
    rw [map_ofNat] at h4
    exact h4 h3
  intro δ δ' h
  funext j
  have hj := DFunLike.congr_fun h (Pi.mulSingle j (-1))
  have key : ∀ δ : ι → Fin 2, signCharacter k δ (Pi.mulSingle j (-1)) = (-1) ^ (δ j : ℕ) := by
    intro δ
    refine (Finset.prod_eq_single j (fun i _ hi => ?_) (by simp)).trans ?_
    · simp [Pi.mulSingle_eq_of_ne hi]
    · simp
  rw [key, key] at hj
  have h5 : (δ j : ℕ) = 0 ∨ (δ j : ℕ) = 1 := by omega
  have h6 : (δ' j : ℕ) = 0 ∨ (δ' j : ℕ) = 1 := by omega
  rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> rw [h5, h6] at hj
  · exact Fin.ext (h5.trans h6.symm)
  · exact absurd (by simpa using hj.symm) h2'
  · exact absurd (by simpa using hj) h2'
  · exact Fin.ext (h5.trans h6.symm)

end HabiroLe.CartanBasis

open HabiroLe.CartanBasis

/-- **The elements `Q(n, δ)` are linearly independent** over `k(v)`, in characteristic other than
`2`. -/
theorem HabiroLe.linearIndependent_cartanQ {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (h2 : (2 : k) ≠ 0) {d : ι → ℕ} (hd : ∀ j, d j ≠ 0) :
    LinearIndependent (RatFunc k) fun p : (ι → ℕ) × (ι → Fin 2) => cartanQ k d p.1 p.2 := by
  classical
  rw [linearIndependent_iff]
  intro g hg
  by_contra hne
  obtain ⟨n₀, hn₀⟩ := (g.support.image Prod.fst).exists_minimal
    ((Finsupp.support_nonempty_iff.2 hne).image _)
  set v : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let x : (ι → ℤˣ) → ι → (RatFunc k)ˣ := fun ε j =>
    Units.map (Int.castRingHom (RatFunc k)).toMonoidHom (ε j) * v ^ (d j * node (n₀ j))
  have hx : ∀ ε j, (x ε j : RatFunc k) =
      ((ε j : ℤ) : RatFunc k) * RatFunc.X ^ (d j * node (n₀ j)) := fun ε j => by simp [x, v]
  have hx2 : ∀ ε j, (x ε j : RatFunc k) ^ 2 = (RatFunc.X ^ (d j * node (n₀ j))) ^ 2 := fun ε j => by
    have h : ((ε j : ℤ) : RatFunc k) ^ 2 = 1 := by
      exact_mod_cast congrArg (fun z : ℤˣ => ((z : ℤ) : RatFunc k)) (Int.units_sq (ε j))
    rw [hx, mul_pow, h, one_mul]
  have hzero : ∀ ε, ∀ p ∈ g.support, p.1 ≠ n₀ → evalAt (x ε) (cartanQ k d p.1 p.2) = 0 := by
    intro ε p hp hpn
    obtain ⟨j, hj⟩ : ∃ j, n₀ j < p.1 j := by
      by_contra hcon
      push Not at hcon
      exact hpn (le_antisymm hcon (hn₀.2 (Finset.mem_image_of_mem _ hp) hcon))
    rw [evalAt_cartanQ]
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_) _
    rw [prod_eq_zero_of_lt hj (hx2 ε j), mul_zero, zero_mul]
  have hsum : ∀ ε, ∑ δ, g (n₀, δ) * evalAt (x ε) (cartanQ k d n₀ δ) = 0 := by
    intro ε
    let T : Finset ((ι → ℕ) × (ι → Fin 2)) := Finset.univ.image fun δ => (n₀, δ)
    have h0 : ∑ p ∈ g.support, g p * evalAt (x ε) (cartanQ k d p.1 p.2) = 0 := by
      have := congrArg (evalAt (x ε)) hg
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zero] at this
      simpa only [map_smul, smul_eq_mul] using this
    have h1 : ∑ p ∈ g.support ∪ T, g p * evalAt (x ε) (cartanQ k d p.1 p.2) = 0 := by
      rw [← h0]
      refine (Finset.sum_subset Finset.subset_union_left fun p _ hp => ?_).symm
      rw [Finsupp.notMem_support_iff.1 hp, zero_mul]
    have h2 : ∑ p ∈ T, g p * evalAt (x ε) (cartanQ k d p.1 p.2) = 0 := by
      rw [← h1]
      refine Finset.sum_subset Finset.subset_union_right fun p hp hpT => ?_
      have hpn : p.1 ≠ n₀ := fun h => hpT (Finset.mem_image.2 ⟨p.2, Finset.mem_univ _, by
        rw [← h]⟩)
      rw [hzero ε p ((Finset.mem_union.1 hp).resolve_right hpT) hpn, mul_zero]
    rwa [Finset.sum_image fun _ _ _ _ h => (Prod.ext_iff.1 h).2] at h2
  have hli := (linearIndependent_monoidHom (ι → ℤˣ) (RatFunc k)).comp _
    (signCharacter_injective (ι := ι) h2)
  rw [Fintype.linearIndependent_iff] at hli
  have hg0 := hli (fun δ => g (n₀, δ) * ∏ j, (RatFunc.X ^ (d j * node (n₀ j))) ^ (δ j : ℕ))
    (funext fun ε => by
      have h := hsum ε
      simp only [evalAt_cartanQ] at h
      have hA : (∏ j, (x ε j : RatFunc k) ^ (-(2 * ⌊(n₀ j : ℚ) / 2⌋)) *
        (∏ i ∈ Finset.range (n₀ j), (1 - (RatFunc.X ^ (2 * d j)) ^ (-⌊((n₀ j : ℚ) - 1) / 2⌋) *
            (RatFunc.X ^ (2 * d j)) ^ i * (x ε j : RatFunc k) ^ 2)) *
          (∏ i ∈ Finset.range (n₀ j), (1 - RatFunc.X ^ (2 * d j) *
            (RatFunc.X ^ (2 * d j)) ^ i))⁻¹) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
        exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Units.ne_zero _))
          (prod_ne_zero (hd j) (hx2 ε j))) (inv_ne_zero (denominator_ne_zero (hd j) _))
      simp only [mul_left_comm (g _), ← Finset.mul_sum] at h
      have h' := (mul_eq_zero.1 h).resolve_left hA
      rw [Finset.sum_apply, Pi.zero_apply, ← h']
      refine Finset.sum_congr rfl fun δ _ => ?_
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, signCharacter, MonoidHom.coe_mk,
        OneHom.coe_mk, hx, mul_pow, Finset.prod_mul_distrib]
      ring)
  obtain ⟨p, hp, hp'⟩ := Finset.mem_image.1 hn₀.1
  refine Finsupp.mem_support_iff.1 hp ?_
  have := hg0 p.2
  rw [← hp'] at this
  exact (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun j _ =>
    pow_ne_zero _ (zpow_ne_zero _ RatFunc.X_ne_zero))
