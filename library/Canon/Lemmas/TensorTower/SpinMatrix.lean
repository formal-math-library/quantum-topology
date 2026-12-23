import Canon.Lemmas.TensorTower.Permutation

/-!
# Matrices of spin operators

The local operators of a finite set `T` of sites are the matrices indexed by the configurations
on `T`. In these matrices a diagonal matrix unit, a match projection and the average projection
of a site are given by simple formulas, and a permutation of the spins fixes an operator exactly
when the matrix is invariant.

## Main results

* `TensorTower.siteUnit_diag_eq_of`, `TensorTower.matchProj_eq_of`,
  `TensorTower.avgProj_eq_of`: the matrices.
* `TensorTower.permute_of_eq_self_iff`: the fixed local operators.
-/

namespace TensorTower

variable {n : ℕ} {T : Finset ℕ}

/-- A matrix unit at a site of `T`, as a matrix on `T`. -/
theorem siteUnit_eq_of {a : ℕ} (ha : a ∈ T) (k l : Fin n) :
    siteUnit a k l = of T (Matrix.of fun p q =>
      if (AgreeOff {a} p q ∧ p ⟨a, ha⟩ = k) ∧ q ⟨a, ha⟩ = l then (1 : ℂ) else 0) := by
  unfold siteUnit
  rw [← of_incl (Finset.singleton_subset_iff.2 ha)]
  congr 1
  funext p q
  rw [incl_apply, inclFun_apply, Matrix.single_apply, Matrix.of_apply]
  simp only [cstEquiv_eq_res_iff ha]
  split_ifs <;> simp_all

/-- A diagonal matrix unit at a site of `T` is a diagonal matrix on `T`. -/
theorem siteUnit_diag_eq_of {a : ℕ} (ha : a ∈ T) (k : Fin n) :
    siteUnit a k k = of T (Matrix.diagonal fun p => if p ⟨a, ha⟩ = k then (1 : ℂ) else 0) := by
  rw [siteUnit_eq_of ha]
  congr 1
  funext p q
  rw [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    simp [AgreeOff]
  · rw [if_neg hpq, if_neg]
    rintro ⟨⟨h, hp⟩, hq⟩
    refine hpq (funext fun m => ?_)
    by_cases hm : m.1 = a
    · rw [show m = ⟨a, ha⟩ from Subtype.ext hm, hp, hq]
    · exact h m (by simpa using hm)

/-- The match projection of two sites of `T` is a diagonal matrix on `T`. -/
theorem matchProj_eq_of {a : ℕ} (ha : a ∈ T) (hb : a + 1 ∈ T) :
    matchProj (n := n) a =
      of T (Matrix.diagonal fun p => if p ⟨a, ha⟩ = p ⟨a + 1, hb⟩ then (1 : ℂ) else 0) := by
  unfold matchProj
  simp only [siteUnit_diag_eq_of ha, siteUnit_diag_eq_of hb, ← map_mul, ← map_sum,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext p q
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, ite_mul, one_mul, zero_mul, ↓reduceIte,
      Finset.sum_ite_eq, Finset.mem_univ]
    exact if_congr eq_comm rfl rfl
  · simp [hpq]

/-- The average projection of a site of `T`, as a matrix on `T`. -/
theorem avgProj_eq_of {a : ℕ} (ha : a ∈ T) :
    avgProj (n := n) a =
      of T (Matrix.of fun p q => if AgreeOff {a} p q then (n : ℂ)⁻¹ else 0) := by
  unfold avgProj
  simp only [siteUnit_eq_of ha, ← map_sum, ← map_smul]
  congr 1
  funext p q
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h : AgreeOff {a} p q <;> simp [h, ite_and]

/-- A permutation of the spins fixes a local operator exactly when it preserves its entries. -/
theorem permute_of_eq_self_iff [NeZero n] (σ : Equiv.Perm (Fin n)) (x : Loc n T) :
    permute σ (of T x) = of T x ↔
      ∀ p q, x (permuteConfig σ T p) (permuteConfig σ T q) = x p q := by
  rw [permute_of, (of_injective T).eq_iff]
  constructor
  · intro h p q
    have h' := congrFun (congrFun h (permuteConfig σ T p)) (permuteConfig σ T q)
    rw [permuteLoc_apply] at h'
    have e : ∀ r : Config n T, permuteConfig σ⁻¹ T (permuteConfig σ T r) = r :=
      fun r => funext fun m => σ.symm_apply_apply (r m)
    rw [e, e] at h'
    exact h'.symm
  · intro h
    funext p q
    rw [permuteLoc_apply, ← h (permuteConfig σ⁻¹ T p) (permuteConfig σ⁻¹ T q)]
    have e : ∀ r : Config n T, permuteConfig σ T (permuteConfig σ⁻¹ T r) = r :=
      fun r => funext fun m => σ.apply_symm_apply (r m)
    rw [e, e]

end TensorTower
