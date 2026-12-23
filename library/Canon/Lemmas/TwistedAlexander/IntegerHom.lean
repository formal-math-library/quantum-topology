import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.GroupTheory.Archimedean
import Mathlib.GroupTheory.Index
import Mathlib.Order.Lattice.Nat

/-!
# Integer-valued homomorphisms

Elementary facts about homomorphisms `φ : H →* Multiplicative ℤ` from a group to the integers:
their integer values `intVal φ x`, division by a common divisor of the values, and the set
`rootSet φ` of those `n : ℕ` for which `φ` is an `n`-th power (`n` times another homomorphism,
in additive language).  For `φ ≠ 1` this set is bounded, and its largest element is the greatest
common divisor of the values of `φ`, which is itself a value.

These lemmas do not mention `MonoidHom.divisibility`; they carry the mathematics behind its
tests.  The last ones record that `1` generates `ℤ` and that the two standard generators generate
`ℤ²`.
-/

namespace TwistedAlexanderB

variable {H : Type*} [Group H]

/-- The integer value of `φ : H →* Multiplicative ℤ` at `x`. -/
def intVal (φ : H →* Multiplicative ℤ) (x : H) : ℤ := Multiplicative.toAdd (φ x)

/-- The integer values of `φ` are additive in the group element. -/
theorem intVal_mul (φ : H →* Multiplicative ℤ) (a b : H) :
    intVal φ (a * b) = intVal φ a + intVal φ b := by
  simp [intVal]

/-- The integer value at the identity is zero. -/
theorem intVal_one (φ : H →* Multiplicative ℤ) : intVal φ 1 = 0 := by simp [intVal]

/-- The integer value of an inverse is the negative. -/
theorem intVal_inv (φ : H →* Multiplicative ℤ) (a : H) : intVal φ a⁻¹ = -intVal φ a := by
  simp [intVal]

/-- The integer value of an integer power. -/
theorem intVal_zpow (φ : H →* Multiplicative ℤ) (a : H) (k : ℤ) :
    intVal φ (a ^ k) = k * intVal φ a := by
  simp [intVal]

/-- The values of the `n`-th power of a homomorphism are `n` times its values. -/
theorem intVal_pow (ψ : H →* Multiplicative ℤ) (n : ℕ) (x : H) :
    intVal (ψ ^ n) x = n * intVal ψ x := by
  simp [intVal]

/-- The trivial homomorphism has all values zero. -/
theorem intVal_one_hom (x : H) : intVal (1 : H →* Multiplicative ℤ) x = 0 := by
  simp [intVal]

/-- Two integer-valued homomorphisms with the same values are equal. -/
theorem ext_intVal {φ ψ : H →* Multiplicative ℤ} (h : ∀ x, intVal φ x = intVal ψ x) : φ = ψ := by
  ext x
  exact h x

/-- A non-trivial homomorphism has a non-zero value. -/
theorem exists_intVal_ne_zero {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) : ∃ x, intVal φ x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hφ (ext_intVal fun x => by rw [hcon x, intVal_one_hom])

/-- Division of a homomorphism to `ℤ` by a natural number that divides all of its values. -/
def divHom (φ : H →* Multiplicative ℤ) (m : ℕ) (hm : ∀ x, (m : ℤ) ∣ intVal φ x) :
    H →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (intVal φ x / m)
  map_one' := by simp [intVal]
  map_mul' a b := by
    rw [← ofAdd_add, intVal_mul, Int.add_ediv_of_dvd_left (hm a)]

/-- The values of the quotient homomorphism. -/
theorem intVal_divHom (φ : H →* Multiplicative ℤ) (m : ℕ) (hm : ∀ x, (m : ℤ) ∣ intVal φ x)
    (x : H) : intVal (divHom φ m hm) x = intVal φ x / m := rfl

/-- Dividing by `m` and then taking the `m`-th power gives the homomorphism back. -/
theorem divHom_pow (φ : H →* Multiplicative ℤ) (m : ℕ) (hm : ∀ x, (m : ℤ) ∣ intVal φ x) :
    (divHom φ m hm) ^ m = φ := by
  apply ext_intVal
  intro x
  rw [intVal_pow, intVal_divHom]
  exact Int.mul_ediv_cancel' (hm x)

/-- The set of natural numbers `n` such that `φ` is the `n`-th power of a homomorphism. -/
def rootSet (φ : H →* Multiplicative ℤ) : Set ℕ := {n : ℕ | ∃ ψ : H →* Multiplicative ℤ, φ = ψ ^ n}

/-- `n` lies in the root set iff it divides every value. -/
theorem mem_rootSet_iff (φ : H →* Multiplicative ℤ) (n : ℕ) :
    n ∈ rootSet φ ↔ ∀ x, (n : ℤ) ∣ intVal φ x := by
  constructor
  · rintro ⟨ψ, rfl⟩ x
    rw [intVal_pow]
    exact dvd_mul_right _ _
  · intro h
    exact ⟨divHom φ n h, (divHom_pow φ n h).symm⟩

/-- `1` always lies in the root set. -/
theorem one_mem_rootSet (φ : H →* Multiplicative ℤ) : 1 ∈ rootSet φ := ⟨φ, by simp⟩

/-- The root set of the trivial homomorphism is everything. -/
theorem rootSet_one : rootSet (1 : H →* Multiplicative ℤ) = Set.univ := by
  ext n
  simp [mem_rootSet_iff, intVal_one_hom]

/-- `0` lies in the root set only for the trivial homomorphism. -/
theorem zero_mem_rootSet_iff (φ : H →* Multiplicative ℤ) : 0 ∈ rootSet φ ↔ φ = 1 := by
  constructor
  · rintro ⟨ψ, h⟩
    simpa using h
  · rintro rfl
    rw [rootSet_one]
    trivial

/-- The root set of a non-trivial homomorphism is bounded. -/
theorem bddAbove_rootSet {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) : BddAbove (rootSet φ) := by
  obtain ⟨x, hx⟩ := exists_intVal_ne_zero hφ
  refine ⟨(intVal φ x).natAbs, ?_⟩
  intro n hn
  have h1 : (n : ℤ) ∣ intVal φ x := (mem_rootSet_iff φ n).mp hn x
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natCast_dvd.mp h1)

/-- The supremum of the root set of a non-trivial homomorphism is attained. -/
theorem sSup_rootSet_mem {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) :
    sSup (rootSet φ) ∈ rootSet φ :=
  Nat.sSup_mem ⟨1, one_mem_rootSet φ⟩ (bddAbove_rootSet hφ)

/-- The largest root index is positive. -/
theorem sSup_rootSet_pos {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) : 0 < sSup (rootSet φ) :=
  lt_of_lt_of_le Nat.one_pos (le_csSup (bddAbove_rootSet hφ) (one_mem_rootSet φ))

/-- A natural number divides all values of a non-trivial `φ` iff it divides the largest element
of the root set: that element is the greatest common divisor of the values. -/
theorem forall_dvd_intVal_iff {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) (m : ℕ) :
    (∀ x, (m : ℤ) ∣ intVal φ x) ↔ m ∣ sSup (rootSet φ) := by
  have hd : ∀ x, ((sSup (rootSet φ) : ℕ) : ℤ) ∣ intVal φ x :=
    (mem_rootSet_iff φ _).mp (sSup_rootSet_mem hφ)
  constructor
  · intro hm
    have hl : ∀ x, ((Nat.lcm (sSup (rootSet φ)) m : ℕ) : ℤ) ∣ intVal φ x := fun x =>
      Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp (hd x)) (Int.natCast_dvd.mp (hm x)))
    have hle : Nat.lcm (sSup (rootSet φ)) m ≤ sSup (rootSet φ) :=
      le_csSup (bddAbove_rootSet hφ) ((mem_rootSet_iff φ _).mpr hl)
    have hm0 : m ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx⟩ := exists_intVal_ne_zero hφ
      exact hx (by simpa using hm x)
    have hlpos : 0 < Nat.lcm (sSup (rootSet φ)) m :=
      Nat.lcm_pos (sSup_rootSet_pos hφ) (Nat.pos_of_ne_zero hm0)
    have heq : Nat.lcm (sSup (rootSet φ)) m = sSup (rootSet φ) :=
      le_antisymm hle (Nat.le_of_dvd hlpos (Nat.dvd_lcm_left _ _))
    rw [← heq]
    exact Nat.dvd_lcm_right _ _
  · intro hm x
    exact (Int.natCast_dvd_natCast.mpr hm).trans (hd x)

/-- Characterisation of the largest root index of a non-trivial homomorphism as the greatest
common divisor of its values. -/
theorem sSup_rootSet_eq_iff {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) (n : ℕ) :
    sSup (rootSet φ) = n ↔
      (∀ x, (n : ℤ) ∣ intVal φ x) ∧ ∀ m : ℕ, (∀ x, (m : ℤ) ∣ intVal φ x) → m ∣ n := by
  constructor
  · rintro rfl
    exact ⟨(forall_dvd_intVal_iff hφ _).mpr dvd_rfl, fun m hm => (forall_dvd_intVal_iff hφ m).mp hm⟩
  · rintro ⟨h1, h2⟩
    exact Nat.dvd_antisymm (h2 _ ((forall_dvd_intVal_iff hφ _).mpr dvd_rfl))
      ((forall_dvd_intVal_iff hφ n).mp h1)

/-- The smallest element of the root set of a non-trivial homomorphism is `1`. -/
theorem sInf_rootSet {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) : sInf (rootSet φ) = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le (one_mem_rootSet φ)
  · have hne : (rootSet φ).Nonempty := ⟨1, one_mem_rootSet φ⟩
    have hmem := Nat.sInf_mem hne
    by_contra hlt
    have h0 : sInf (rootSet φ) = 0 := by omega
    rw [h0] at hmem
    exact hφ ((zero_mem_rootSet_iff φ).mp hmem)

/-- The values of `φ` form an additive subgroup of `ℤ`. -/
def valueSubgroup (φ : H →* Multiplicative ℤ) : AddSubgroup ℤ where
  carrier := Set.range (intVal φ)
  zero_mem' := ⟨1, intVal_one φ⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, intVal_mul φ a b⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, intVal_inv φ a⟩

/-- The greatest common divisor of the values of a non-trivial homomorphism is one of its
values. -/
theorem exists_intVal_eq_sSup_rootSet {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) :
    ∃ x, intVal φ x = (sSup (rootSet φ) : ℕ) := by
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic (valueSubgroup φ)
  have hmem : a ∈ valueSubgroup φ := by
    rw [ha]
    exact AddSubgroup.subset_closure rfl
  obtain ⟨x₀, hx₀⟩ := hmem
  have hall : ∀ x, a ∣ intVal φ x := by
    intro x
    have hx : intVal φ x ∈ valueSubgroup φ := ⟨x, rfl⟩
    rw [ha, AddSubgroup.mem_closure_singleton] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
  have h1 : a.natAbs ∣ sSup (rootSet φ) :=
    (forall_dvd_intVal_iff hφ _).mp fun x => Int.natAbs_dvd.mpr (hall x)
  have h2 : ((sSup (rootSet φ) : ℕ) : ℤ) ∣ a := by
    rw [← hx₀]
    exact (forall_dvd_intVal_iff hφ _).mpr dvd_rfl x₀
  have h3 : sSup (rootSet φ) = a.natAbs :=
    Nat.dvd_antisymm (Int.natCast_dvd.mp h2) h1
  rcases Int.natAbs_eq a with h | h
  · exact ⟨x₀, by rw [hx₀, h3, ← h]⟩
  · refine ⟨x₀⁻¹, ?_⟩
    rw [intVal_inv, hx₀, h3]
    omega

/-- The restriction of a non-trivial integer-valued homomorphism to a subgroup of finite index
is non-trivial. -/
theorem comp_subtype_ne_one {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) (K : Subgroup H)
    [K.FiniteIndex] : φ.comp K.subtype ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_intVal_ne_zero hφ
  obtain ⟨n, hn0, -, hn⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (H := K) Subgroup.FiniteIndex.index_ne_zero x
  intro h
  have h2 : intVal (φ.comp K.subtype) ⟨x ^ n, hn⟩ = 0 := by rw [h, intVal_one_hom]
  have h3 : intVal (φ.comp K.subtype) ⟨x ^ n, hn⟩ = n * intVal φ x := by
    simp [intVal]
  rw [h3] at h2
  rcases mul_eq_zero.mp h2 with h4 | h4
  · exact hn0.ne' (by exact_mod_cast h4)
  · exact hx h4

/-- The integers are generated by `1`. -/
theorem mem_zpowers_ofAdd_one (x : Multiplicative ℤ) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd x, ?_⟩
  rw [← ofAdd_zsmul]
  simp

/-- The two standard generators generate `ℤ²`. -/
theorem closure_pair_int_prod_int :
    Subgroup.closure {((Multiplicative.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ),
      (1, Multiplicative.ofAdd 1)} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  have h1 : ((Multiplicative.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ)
      ∈ Subgroup.closure {((Multiplicative.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ),
      (1, Multiplicative.ofAdd 1)} := Subgroup.subset_closure (by simp)
  have h2 : ((1, Multiplicative.ofAdd 1) : Multiplicative ℤ × Multiplicative ℤ)
      ∈ Subgroup.closure {((Multiplicative.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ),
      (1, Multiplicative.ofAdd 1)} := Subgroup.subset_closure (by simp)
  have h3 : ((x, y) : Multiplicative ℤ × Multiplicative ℤ)
      = (Multiplicative.ofAdd 1, 1) ^ (Multiplicative.toAdd x)
        * (1, Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd y) := by
    ext
    · simp [← ofAdd_zsmul]
    · simp [← ofAdd_zsmul]
  rw [h3]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ h1 _) (Subgroup.zpow_mem _ h2 _)

end TwistedAlexanderB
