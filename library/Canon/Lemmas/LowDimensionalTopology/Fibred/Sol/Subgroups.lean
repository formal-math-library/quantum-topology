/-
Cyclic normal subgroups and commuting pairs in Sol groups.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Code

/-!
# Commuting pairs and normal cyclic subgroups of Sol groups

In a Sol group the squares of two commuting elements without a common power lie in the lattice,
and no element but the identity generates a normal subgroup.

## Main results

* `LowDimensionalTopology.Sol.IsSolExtension.sq_mem_of_independent`: squares of independent commuting pairs.
* `LowDimensionalTopology.Sol.IsSolExtension.eq_one_of_normal_cyclic`: no normal cyclic subgroup.
* `LowDimensionalTopology.Sol.exists_solData`: both apply to every code.
-/

open Matrix Multiplicative DihedralGroup

namespace LowDimensionalTopology.Sol

/-- Commuting elements have squares with a common power, unless one of them is an involution. -/
def HasCyclicCentralizers (Q : Type*) [Group Q] : Prop :=
  ∀ p q : Q, Commute p q → p * p = 1 ∨ ∃ m n : ℤ, m ≠ 0 ∧ (q * q) ^ m = (p * p) ^ n

/-- The integers have it. -/
theorem hasCyclicCentralizers_int : HasCyclicCentralizers (Multiplicative ℤ) := by
  intro p q _
  by_cases hp : toAdd p = 0
  · exact Or.inl (toAdd.injective (by simp [hp]))
  · exact Or.inr ⟨toAdd p, toAdd q, hp, toAdd.injective (by simp [toAdd_zpow]; ring)⟩

/-- The infinite dihedral group has it. -/
theorem hasCyclicCentralizers_dihedral : HasCyclicCentralizers (DihedralGroup 0) := by
  rintro (i | i) q hc
  · by_cases hi : i = 0
    · exact Or.inl (by subst hi; simp)
    cases q with
    | r j =>
      refine Or.inr ⟨(show ℤ from i), (show ℤ from j), hi, ?_⟩
      rw [r_mul_r, r_mul_r, r_zpow, r_zpow]
      congr 1
      show (j + j) * (i : ZMod 0) = (i + i) * (j : ZMod 0)
      ring
    | sr j =>
      exfalso
      have e := hc.eq
      rw [r_mul_sr, sr_mul_r] at e
      have e' := DihedralGroup.sr.inj e
      change ℤ at i j
      have : j - i = j + i := e'
      exact hi (show i = (0 : ℤ) by omega)
  · exact Or.inl (sr_mul_self i)

namespace IsSolExtension

variable {G Q : Type*} [Group G] [Group Q] {ι : Multiplicative Vec →* G} {π : G →* Q}
  {act : Q →* Matrix (Fin 2) (Fin 2) ℤ} (h : IsSolExtension ι π act)
include h

/-- A square that fixes a vector other than zero is the identity. -/
theorem sq_eq_one_of_fixed {q : Q} {v : Vec} (hv : v ≠ 0) (hfix : act (q * q) *ᵥ v = v) :
    q * q = 1 := by
  by_contra hne
  refine h.sol _ hne ?_
  set W := act (q * q) with hW
  have hd : W.det = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_det_act act q) with e | e <;> simp [hW, map_mul, det_mul, e]
  have hz : (W - 1).det = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨v, hv, by rw [sub_mulVec, one_mulVec, hfix, sub_self]⟩
  rw [det_fin_two] at hd hz
  simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero] at hz
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp [one_apply]
  · linear_combination (W 0 0) * (hd - hz) - hd
  · linear_combination (W 0 1) * (hd - hz)
  · linear_combination (W 1 0) * (hd - hz)
  · linear_combination (W 1 1) * (hd - hz) - hd

/-- **The squares of commuting elements without a common power lie in the lattice.** -/
theorem sq_mem_of_independent (hQ : HasCyclicCentralizers Q) {x y : G} (hxy : Commute x y)
    (hind : ∀ m n : ℤ, x ^ m = y ^ n → m = 0 ∧ n = 0) : π (x * x) = 1 := by
  rcases hQ (π x) (π y) (hxy.map π) with hp | ⟨m, n, hm, hmn⟩
  · rw [map_mul, hp]
  by_contra hne
  set z := (y * y) ^ m * (x * x) ^ (-n) with hzdef
  have hz : π z = 1 := by
    rw [hzdef, map_mul, map_zpow, map_zpow, map_mul, map_mul, hmn, ← zpow_add, add_neg_cancel,
      zpow_zero]
  obtain ⟨v, hv⟩ := (h.exact z).1 hz
  have hv0 : v ≠ 0 := fun e => by
    rw [e, ofAdd_zero, map_one, hzdef, zpow_neg, eq_comm, mul_inv_eq_one] at hv
    have hsq : ∀ (g : G) (k : ℤ), (g * g) ^ k = g ^ (2 * k) := fun g k => by
      rw [zpow_mul, zpow_two]
    rw [hsq, hsq] at hv
    have := (hind _ _ hv.symm).2
    omega
  refine hne ?_
  rw [map_mul]
  refine h.sq_eq_one_of_fixed hv0 ?_
  rw [← map_mul π, ← h.commute_lattice_iff, hv, hzdef]
  have c1 : Commute (x * x) y := hxy.mul_left hxy
  exact ((c1.mul_right c1).zpow_right m).mul_right ((Commute.refl (x * x)).zpow_right (-n))

/-- **No element but the identity generates a normal subgroup.** -/
theorem eq_one_of_normal_cyclic {q : Q} (hq : q * q ≠ 1) {t : G}
    (ht : ∀ g : G, ∃ k : ℤ, g * t * g⁻¹ = t ^ k) : t = 1 := by
  have core : ∀ t : G, π t = 1 → (∀ g : G, ∃ k : ℤ, g * t * g⁻¹ = t ^ k) → t = 1 := by
    intro t hπ hn
    obtain ⟨u, rfl⟩ := (h.exact t).1 hπ
    by_contra hne
    have hu : u ≠ 0 := fun e => hne (by rw [e, ofAdd_zero, map_one])
    obtain ⟨g, hg⟩ := h.surjective q
    have key : ∀ g : G, ∃ k : ℤ, act (π g) *ᵥ u = k • u := fun g => by
      obtain ⟨k, hk⟩ := hn g
      rw [h.conj, ← map_zpow, ← ofAdd_zsmul, h.lattice_inj] at hk
      exact ⟨k, hk⟩
    obtain ⟨k, hk⟩ := key g
    obtain ⟨j, hj⟩ := key g⁻¹
    have hkj : (j * k) • u = (1 : ℤ) • u := by
      rw [one_smul]
      have := congrArg (act (π g⁻¹) *ᵥ ·) hk
      simp only [mulVec_smul, hj, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec,
        smul_smul] at this
      rw [mul_comm]
      exact this.symm
    have hjk : j * k = 1 := smul_left_injective ℤ hu hkj
    refine hq (h.sq_eq_one_of_fixed hu ?_)
    rw [← hg, map_mul, ← mulVec_mulVec, hk, mulVec_smul, hk, smul_smul]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm j k ▸ hjk) with rfl | rfl <;> simp
  by_contra hne
  have hπ : π t ≠ 1 := fun e => hne (core t e ht)
  obtain ⟨v, hv⟩ : ∃ v : Vec, act (π t) *ᵥ v ≠ v := by
    by_contra! hall
    refine h.sol _ hπ ?_
    rw [matrix_eq_of_mulVec (M := act (π t)) (N := 1) fun v => by rw [hall, one_mulVec], sub_self,
      zero_mul]
  obtain ⟨k, hk⟩ := ht (ι (ofAdd v))
  have hx : ι (ofAdd (v - act (π t) *ᵥ v)) = t ^ (k - 1) := by
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, ← h.conj, zpow_sub_one, ← hk]
    group
  have h0 : ι (ofAdd (v - act (π t) *ᵥ v)) = 1 := core _ (h.map_lattice _) fun g => by
    obtain ⟨j, hj⟩ := ht g
    refine ⟨j, ?_⟩
    rw [hx, ← conj_zpow, hj, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [← map_one ι, ← ofAdd_zero, h.lattice_inj, sub_eq_zero] at h0
  exact hv h0.symm

end IsSolExtension

/-- Every code gives an extension to which the two theorems apply. -/
theorem exists_solData {c : SolCode} (hc : isSolCode c = true) :
    ∃ (Q : Type) (_ : Group Q) (ι : Multiplicative Vec →* listedGroup (solPresentation c))
      (π : listedGroup (solPresentation c) →* Q) (act : Q →* Matrix (Fin 2) (Fin 2) ℤ),
      IsSolExtension ι π act ∧ HasCyclicCentralizers Q ∧ ∃ q : Q, q * q ≠ 1 := by
  rw [isSolCode_iff] at hc
  obtain ⟨_ | _, a⟩ := c
  · have ha : IsBundleData a := by simpa using hc
    obtain ⟨ι, π, act, h, -⟩ := exists_bundleExtension ha
    exact ⟨_, _, ι, π, act, h, hasCyclicCentralizers_int, ofAdd 1,
      fun e => by have := congrArg toAdd e; simp at this⟩
  · have ha : IsSemiData a := by simpa using hc
    obtain ⟨ι, π, act, h, -⟩ := exists_semiExtension ha
    refine ⟨_, _, ι, π, act, h, hasCyclicCentralizers_dihedral, r 1, ?_⟩
    rw [r_mul_r, ← r_zero]
    exact fun e => absurd (DihedralGroup.r.inj e) (by decide)

end LowDimensionalTopology.Sol
