import Canon.Lemmas.TensorTower.MatrixUnit
import Canon.Lemmas.TensorTower.CondExp
import Mathlib.Algebra.Star.StarProjection

/-!
# Jones projections in the infinite tensor power

For two sites `a ≠ b` the element `jonesAt a b` is the projection onto the maximally entangled
vector of the two tensor factors at `a` and `b`. It implements the conditional expectation that
removes the site `a` from a local algebra not containing `b`.
-/

namespace TensorTower

variable {n : ℕ} {S T : Finset ℕ}

/-- The sum `∑ E_{kl} ⊗ E_{kl}` over the matrix units of the sites `a` and `b`. -/
noncomputable def pairSum (a b : ℕ) : TensorTower n :=
  ∑ k : Fin n, ∑ l : Fin n, siteUnit a k l * siteUnit b k l

/-- The projection onto the maximally entangled vector of the sites `a` and `b`:
`n⁻¹ ∑ E_{kl} ⊗ E_{kl}`. -/
noncomputable def jonesAt (a b : ℕ) : TensorTower n :=
  (n : ℂ)⁻¹ • pairSum a b

/-- The product of two products of matrix units at the sites `a` and `b`. -/
theorem pair_mul_pair {a b : ℕ} (hab : a ≠ b) (k l k' l' p q p' q' : Fin n) :
    siteUnit (n := n) a k l * siteUnit b k' l' * (siteUnit a p q * siteUnit b p' q') =
      (if l = p then siteUnit a k q else 0) * (if l' = p' then siteUnit b k' q' else 0) := by
  have h1 : siteUnit (n := n) a k l * siteUnit b k' l' * (siteUnit a p q * siteUnit b p' q') =
      siteUnit a k l * siteUnit a p q * (siteUnit b k' l' * siteUnit b p' q') := by
    rw [mul_assoc, ← mul_assoc (siteUnit b k' l'), ← siteUnit_commute_siteUnit hab p q k' l']
    simp only [mul_assoc]
  rw [h1, siteUnit_mul_siteUnit, siteUnit_mul_siteUnit]

/-- A matrix unit at `a` times `pairSum a b`. -/
theorem siteUnit_mul_pairSum (a b : ℕ) (k l : Fin n) :
    siteUnit (n := n) a k l * pairSum a b = ∑ q : Fin n, siteUnit a k q * siteUnit b l q := by
  unfold pairSum
  calc siteUnit (n := n) a k l * ∑ p : Fin n, ∑ q : Fin n, siteUnit a p q * siteUnit b p q
      = ∑ p : Fin n, ∑ q : Fin n,
          (if l = p then siteUnit (n := n) a k q * siteUnit b p q else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← mul_assoc, siteUnit_mul_siteUnit, ite_mul, zero_mul]
    _ = ∑ p : Fin n, (if l = p then ∑ q : Fin n, siteUnit (n := n) a k q * siteUnit b p q
          else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    _ = ∑ q : Fin n, siteUnit a k q * siteUnit b l q := by
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- A matrix unit at `b` times `pairSum a b`. -/
theorem siteUnit_mul_pairSum' {a b : ℕ} (hab : a ≠ b) (k l : Fin n) :
    siteUnit (n := n) b k l * pairSum a b = ∑ q : Fin n, siteUnit a l q * siteUnit b k q := by
  unfold pairSum
  calc siteUnit (n := n) b k l * ∑ p : Fin n, ∑ q : Fin n, siteUnit a p q * siteUnit b p q
      = ∑ p : Fin n, ∑ q : Fin n,
          (if l = p then siteUnit (n := n) a p q * siteUnit b k q else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← mul_assoc, ← siteUnit_commute_siteUnit hab p q k l, mul_assoc,
          siteUnit_mul_siteUnit, mul_ite, mul_zero]
    _ = ∑ p : Fin n, (if l = p then ∑ q : Fin n, siteUnit (n := n) a p q * siteUnit b k q
          else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    _ = ∑ q : Fin n, siteUnit a l q * siteUnit b k q := by
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- The transpose trick: on `pairSum a b` a matrix unit at `b` acts as the transposed matrix
unit at `a`. -/
theorem siteUnit_mul_pairSum_transpose {a b : ℕ} (hab : a ≠ b) (k l : Fin n) :
    siteUnit (n := n) b k l * pairSum a b = siteUnit a l k * pairSum a b := by
  rw [siteUnit_mul_pairSum' hab, siteUnit_mul_pairSum]

/-- `pairSum a b` times a product of matrix units at `a` and `b` with the same column. -/
theorem pairSum_mul_pair {a b : ℕ} (hab : a ≠ b) (k l q : Fin n) :
    pairSum (n := n) a b * (siteUnit a k q * siteUnit b l q) =
      if k = l then ∑ p : Fin n, siteUnit a p q * siteUnit b p q else 0 := by
  unfold pairSum
  calc (∑ p : Fin n, ∑ m : Fin n, siteUnit (n := n) a p m * siteUnit b p m) *
        (siteUnit a k q * siteUnit b l q)
      = ∑ p : Fin n, ∑ m : Fin n, (if m = k then
          (if k = l then siteUnit (n := n) a p q * siteUnit b p q else 0) else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pair_mul_pair hab]
        by_cases hmk : m = k
        · subst hmk
          rw [if_pos rfl, if_pos rfl, mul_ite, mul_zero]
        · rw [if_neg hmk, if_neg hmk, zero_mul]
    _ = ∑ p : Fin n, (if k = l then siteUnit (n := n) a p q * siteUnit b p q else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    _ = if k = l then ∑ p : Fin n, siteUnit a p q * siteUnit b p q else 0 := by
        rw [Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- Compressing a matrix unit at `a` by `pairSum a b`. -/
theorem pairSum_mul_siteUnit_mul_pairSum {a b : ℕ} (hab : a ≠ b) (k l : Fin n) :
    pairSum (n := n) a b * siteUnit a k l * pairSum a b = if k = l then pairSum a b else 0 := by
  rw [mul_assoc, siteUnit_mul_pairSum, Finset.mul_sum]
  simp only [pairSum_mul_pair hab]
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases hkl : k = l
  · rw [if_pos hkl, if_pos hkl, Finset.sum_comm]
    rfl
  · rw [if_neg hkl, if_neg hkl]

/-- `pairSum a b` squares to `n` times itself. -/
theorem pairSum_mul_pairSum {a b : ℕ} (hab : a ≠ b) :
    pairSum (n := n) a b * pairSum a b = (n : ℂ) • pairSum a b := by
  have h1 : pairSum (n := n) a b * pairSum a b =
      ∑ k : Fin n, pairSum a b * siteUnit a k k * pairSum a b := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_siteUnit_diag, mul_one]
  rw [h1]
  simp only [pairSum_mul_siteUnit_mul_pairSum hab, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

/-- `pairSum a b` is symmetric in the two sites. -/
theorem pairSum_comm (a b : ℕ) : pairSum (n := n) a b = pairSum b a := by
  by_cases hab : a = b
  · rw [hab]
  · unfold pairSum
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    exact siteUnit_commute_siteUnit hab k l k l

/-- `pairSum a b` is self-adjoint. -/
theorem star_pairSum {a b : ℕ} (hab : a ≠ b) : star (pairSum (n := n) a b) = pairSum a b := by
  unfold pairSum
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [star_mul, star_siteUnit, star_siteUnit]
  exact siteUnit_commute_siteUnit hab.symm l k l k

/-- `pairSum a b` lies in the local algebra of the two sites. -/
theorem pairSum_mem_loc (a b : ℕ) : pairSum (n := n) a b ∈ loc n {a, b} := by
  unfold pairSum
  refine sum_mem fun k _ => sum_mem fun l _ => mul_mem ?_ ?_
  · exact loc_mono (by simp) (siteUnit_mem_loc a k l)
  · exact loc_mono (by simp) (siteUnit_mem_loc b k l)

/-- The projection `jonesAt a b` is symmetric in the two sites. -/
theorem jonesAt_comm (a b : ℕ) : jonesAt (n := n) a b = jonesAt b a := by
  unfold jonesAt
  rw [pairSum_comm]

/-- `jonesAt a b` lies in the local algebra of the two sites. -/
theorem jonesAt_mem_loc (a b : ℕ) : jonesAt (n := n) a b ∈ loc n {a, b} :=
  (loc n {a, b}).smul_mem (pairSum_mem_loc a b) _

/-- `jonesAt a b` is self-adjoint. -/
theorem star_jonesAt {a b : ℕ} (hab : a ≠ b) : star (jonesAt (n := n) a b) = jonesAt a b := by
  unfold jonesAt
  rw [star_smul, star_pairSum hab]
  congr 1
  simp

/-- `jonesAt a b` is idempotent. -/
theorem jonesAt_mul_self [NeZero n] {a b : ℕ} (hab : a ≠ b) :
    jonesAt (n := n) a b * jonesAt a b = jonesAt a b := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  unfold jonesAt
  rw [smul_mul_smul_comm, pairSum_mul_pairSum hab, smul_smul, mul_assoc, inv_mul_cancel₀ hn,
    mul_one]

/-- `jonesAt a b` is a self-adjoint idempotent. -/
theorem isStarProjection_jonesAt [NeZero n] {a b : ℕ} (hab : a ≠ b) :
    IsStarProjection (jonesAt (n := n) a b) :=
  ⟨jonesAt_mul_self hab, star_jonesAt hab⟩

/-- Compressing a matrix unit at `a` by `jonesAt a b` gives its normalised trace times
`jonesAt a b`. -/
theorem jonesAt_mul_siteUnit_mul_jonesAt {a b : ℕ} (hab : a ≠ b) (k l : Fin n) :
    jonesAt (n := n) a b * siteUnit a k l * jonesAt a b =
      if k = l then (n : ℂ)⁻¹ • jonesAt a b else 0 := by
  unfold jonesAt
  rw [smul_mul_assoc, smul_mul_smul_comm, pairSum_mul_siteUnit_mul_pairSum hab]
  by_cases hkl : k = l
  · rw [if_pos hkl, if_pos hkl, smul_smul]
  · rw [if_neg hkl, if_neg hkl, smul_zero]

/-- Pull-down: a local operator on `T ∋ a, b` times `jonesAt a b` is a local operator on
`T \ {b}` times `jonesAt a b`. -/
theorem exists_mul_jonesAt_eq {a b : ℕ} (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T)
    {y : TensorTower n} (hy : y ∈ loc n T) :
    ∃ x ∈ loc n (T.erase b), y * jonesAt a b = x * jonesAt a b := by
  obtain ⟨c, hc, rfl⟩ := exists_eq_sum_mul_siteUnit hb hy
  have ha' : a ∈ T.erase b := Finset.mem_erase.2 ⟨hab, ha⟩
  refine ⟨∑ k, ∑ l, c k l * siteUnit a l k, ?_, ?_⟩
  · refine sum_mem fun k _ => sum_mem fun l _ => mul_mem (hc k l) ?_
    exact loc_mono (Finset.singleton_subset_iff.2 ha') (siteUnit_mem_loc a l k)
  · unfold jonesAt
    simp only [Finset.sum_mul, mul_smul_comm, mul_assoc, siteUnit_mul_pairSum_transpose hab]

/-- A matrix unit at the site `b` is a sum of matrix units at `a` around `pairSum a b`:
`E^b_{pq} = ∑_k E^a_{kp} (∑ E^a_{ij} E^b_{ij}) E^a_{qk}`. -/
theorem siteUnit_eq_sum_mul_pairSum_mul {a b : ℕ} (hab : a ≠ b) (p q : Fin n) :
    siteUnit (n := n) b p q = ∑ k : Fin n, siteUnit a k p * pairSum a b * siteUnit a q k := by
  have hterm : ∀ k : Fin n, siteUnit (n := n) a k p * pairSum a b * siteUnit a q k =
      siteUnit a k k * siteUnit b p q := by
    intro k
    rw [siteUnit_mul_pairSum, Finset.sum_mul]
    have h1 : ∀ m : Fin n, siteUnit (n := n) a k m * siteUnit b p m * siteUnit a q k =
        if m = q then siteUnit a k k * siteUnit b p q else 0 := by
      intro m
      rw [mul_assoc, ← siteUnit_commute_siteUnit hab q k p m, ← mul_assoc, siteUnit_mul_siteUnit]
      by_cases hm : m = q
      · rw [if_pos hm, if_pos hm, hm]
      · rw [if_neg hm, if_neg hm, zero_mul]
    simp only [h1]
    rw [Finset.sum_ite_eq' Finset.univ q, if_pos (Finset.mem_univ q)]
  simp only [hterm]
  rw [← Finset.sum_mul, sum_siteUnit_diag, one_mul]

variable [NeZero n]

/-- The conditional expectation onto `S` of a matrix unit at a site outside `S` is its
normalised trace. -/
theorem cond_siteUnit {a : ℕ} (ha : a ∉ S) (k l : Fin n) :
    cond S (siteUnit (n := n) a k l) = if k = l then (n : ℂ)⁻¹ • 1 else 0 := by
  symm
  by_cases hkl : k = l
  · rw [if_pos hkl]
    refine eq_cond_of_tr_mul_eq ((loc n S).smul_mem (one_mem _) _) (fun z hz => ?_)
    rw [tr_siteUnit_mul ha k l hz, if_pos hkl, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  · rw [if_neg hkl]
    refine eq_cond_of_tr_mul_eq (zero_mem _) (fun z hz => ?_)
    rw [tr_siteUnit_mul ha k l hz, if_neg hkl, zero_mul, map_zero]

/-- The projection `jonesAt a b` implements the conditional expectation that removes the site
`a`: for `x` in the local algebra of `T`, with `a ∈ T` and `b ∉ T`,
`e x e = E(x) e` where `E` is the conditional expectation onto the local algebra of
`T \ {a}`. -/
theorem jonesAt_mul_mul_jonesAt {a b : ℕ} (ha : a ∈ T) (hb : b ∉ T) {x : TensorTower n}
    (hx : x ∈ loc n T) :
    jonesAt a b * x * jonesAt a b = cond (T.erase a) x * jonesAt a b := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_siteUnit ha hx
  have hd : Disjoint ({a, b} : Finset ℕ) (T.erase a) := by
    rw [Finset.disjoint_left]
    intro m hm hm'
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact Finset.notMem_erase _ _ hm'
    · rw [Finset.mem_singleton.1 hm] at hm'
      exact hb (Finset.mem_of_mem_erase hm')
  have hcomm : ∀ k l, jonesAt a b * y k l = y k l * jonesAt a b := fun k l =>
    commute_of_mem_loc hd (jonesAt_mem_loc a b) (hy k l)
  have hL : ∀ k l, jonesAt a b * (y k l * siteUnit a k l) * jonesAt a b =
      cond (T.erase a) (y k l * siteUnit a k l) * jonesAt a b := by
    intro k l
    have h1 : cond (T.erase a) (y k l * siteUnit a k l) =
        y k l * cond (T.erase a) (siteUnit a k l) := by
      have := cond_mul_mul (T.erase a) (hy k l) (one_mem _) (siteUnit (n := n) a k l)
      rwa [mul_one, mul_one] at this
    rw [h1, cond_siteUnit (Finset.notMem_erase a T), ← mul_assoc, hcomm, mul_assoc (y k l),
      mul_assoc (y k l), jonesAt_mul_siteUnit_mul_jonesAt hab]
    by_cases hkl : k = l
    · rw [if_pos hkl, if_pos hkl, mul_assoc, smul_mul_assoc, one_mul]
    · rw [if_neg hkl, if_neg hkl, mul_zero, zero_mul]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, hL]

/-- The trace of `jonesAt a b` against a local algebra not containing `b` is `n⁻²` times the
trace. -/
theorem tr_jonesAt_mul {a b : ℕ} (hab : a ≠ b) (hb : b ∉ S) {z : TensorTower n}
    (hz : z ∈ loc n S) : tr (jonesAt a b * z) = (n : ℂ)⁻¹ ^ 2 * tr z := by
  have hb' : b ∉ insert a S := fun h => (Finset.mem_insert.1 h).elim (fun h' => hab h'.symm) hb
  have hterm : ∀ k l : Fin n, tr (siteUnit a k l * siteUnit b k l * z) =
      if k = l then (n : ℂ)⁻¹ * tr (siteUnit a k l * z) else 0 := by
    intro k l
    have hmem : siteUnit a k l * z ∈ loc n (insert a S) :=
      mul_mem (loc_mono (by simp) (siteUnit_mem_loc a k l))
        (loc_mono (Finset.subset_insert a S) hz)
    rw [siteUnit_commute_siteUnit hab, mul_assoc, tr_siteUnit_mul hb' k l hmem]
  unfold jonesAt pairSum
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Finset.sum_mul, map_sum]
  simp only [Finset.sum_mul, map_sum, hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, sum_siteUnit_diag, one_mul]
  ring

/-- The conditional expectation of `jonesAt a b` onto a local algebra not containing `b` is
`n⁻²`. -/
theorem cond_jonesAt {a b : ℕ} (hab : a ≠ b) (hb : b ∉ S) :
    cond S (jonesAt (n := n) a b) = ((n : ℂ)⁻¹ ^ 2) • 1 := by
  symm
  refine eq_cond_of_tr_mul_eq ((loc n S).smul_mem (one_mem _) _) (fun z hz => ?_)
  rw [tr_jonesAt_mul hab hb hz, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

/-- The conditional expectation of `jonesAt a b` onto a local algebra not containing `a` is
`n⁻²`. -/
theorem cond_jonesAt' {a b : ℕ} (hab : a ≠ b) (ha : a ∉ S) :
    cond S (jonesAt (n := n) a b) = ((n : ℂ)⁻¹ ^ 2) • 1 := by
  rw [jonesAt_comm, cond_jonesAt hab.symm ha]

/-- Multiplication on the right by `jonesAt a b` is injective on a local algebra not containing
`b`. -/
theorem eq_zero_of_mul_jonesAt_eq_zero {a b : ℕ} (hab : a ≠ b) (hb : b ∉ S) {x : TensorTower n}
    (hx : x ∈ loc n S) (h : x * jonesAt a b = 0) : x = 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h1 : tr (jonesAt a b * (star x * x)) = 0 := by
    rw [tr_mul_comm, mul_assoc, h, mul_zero, map_zero]
  rw [tr_jonesAt_mul hab hb (mul_mem (star_mem hx) hx)] at h1
  exact tr_star_mul_self_eq_zero ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 (inv_ne_zero hn)))

/-- Every local operator on `T` is a combination of products `x * jonesAt a b * x'` with `x`
and `x'` local operators on `T` without the site `b`. -/
theorem mem_span_mul_jonesAt_mul {a b : ℕ} (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T)
    {y : TensorTower n} (hy : y ∈ loc n T) :
    y ∈ Submodule.span ℂ {z : TensorTower n | ∃ x ∈ loc n (T.erase b), ∃ x' ∈ loc n (T.erase b),
      z = x * jonesAt a b * x'} := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  obtain ⟨c, hc, rfl⟩ := exists_eq_sum_mul_siteUnit hb hy
  have ha' : a ∈ T.erase b := Finset.mem_erase.2 ⟨hab, ha⟩
  have hu : ∀ k l : Fin n, siteUnit (n := n) a k l ∈ loc n (T.erase b) := fun k l =>
    loc_mono (Finset.singleton_subset_iff.2 ha') (siteUnit_mem_loc a k l)
  refine sum_mem fun p _ => sum_mem fun q _ => ?_
  rw [siteUnit_eq_sum_mul_pairSum_mul hab p q, Finset.mul_sum]
  refine sum_mem fun k _ => ?_
  have h1 : c p q * (siteUnit a k p * pairSum a b * siteUnit a q k) =
      (n : ℂ) • (c p q * siteUnit a k p * jonesAt a b * siteUnit a q k) := by
    unfold jonesAt
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hn, one_smul]
    simp only [mul_assoc]
  rw [h1]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, mul_mem (hc p q) (hu k p), _, hu q k, rfl⟩)

/-- The local algebra of `T` is spanned by the products `x * jonesAt a b * x'` with `x` and `x'`
local operators on `T` without the site `b`. -/
theorem span_mul_jonesAt_mul {a b : ℕ} (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) :
    Submodule.span ℂ {z : TensorTower n | ∃ x ∈ loc n (T.erase b), ∃ x' ∈ loc n (T.erase b),
      z = x * jonesAt a b * x'} = (loc n T).toSubalgebra.toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 ?_) (fun y hy => mem_span_mul_jonesAt_mul hab ha hb hy)
  rintro _ ⟨x, hx, x', hx', rfl⟩
  have he : jonesAt (n := n) a b ∈ loc n T := by
    refine loc_mono ?_ (jonesAt_mem_loc a b)
    intro m hm
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ha
    · exact hb
  exact (loc n T).mul_mem ((loc n T).mul_mem (loc_mono (Finset.erase_subset b T) hx) he)
    (loc_mono (Finset.erase_subset b T) hx')

/-- The two-sided ideal of the local algebra of `T` generated by `jonesAt a b`, for two sites
`a ≠ b` of `T`, is the whole local algebra. -/
theorem span_loc_mul_jonesAt_mul {a b : ℕ} (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) :
    Submodule.span ℂ {z : TensorTower n | ∃ x ∈ loc n T, ∃ x' ∈ loc n T,
      z = x * jonesAt a b * x'} = (loc n T).toSubalgebra.toSubmodule := by
  have he : jonesAt (n := n) a b ∈ loc n T := by
    refine loc_mono ?_ (jonesAt_mem_loc a b)
    intro m hm
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ha
    · exact hb
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨x, hx, x', hx', rfl⟩
    exact (loc n T).mul_mem ((loc n T).mul_mem hx he) hx'
  · rw [← span_mul_jonesAt_mul hab ha hb]
    refine Submodule.span_mono ?_
    rintro _ ⟨x, hx, x', hx', rfl⟩
    exact ⟨x, loc_mono (Finset.erase_subset b T) hx, x', loc_mono (Finset.erase_subset b T) hx',
      rfl⟩

end TensorTower
