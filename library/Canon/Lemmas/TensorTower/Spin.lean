import Canon.Lemmas.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.TensorJonesTower

/-!
# The spin tower `ℂ ⊆ ℂⁿ ⊆ M_n ⊆ ℂⁿ ⊗ M_n ⊆ ⋯`

Inside the infinite tensor power of `M_n(ℂ)` the even level `2 m` is the local algebra of the
sites below `m`, and the odd level `2 m + 1` adds the diagonal algebra at the site `m`. With the
average projection of a site and the diagonal projection of two neighbouring sites this is the
tower of the basic construction of `ℂ ⊆ ℂⁿ`, of index `n`; it is the tower of relative
commutants of a spin model, and the tower of a group–subgroup subfactor is cut out of it.

## Main definitions

* `TensorTower.spinLevel n k`: the levels.
* `TensorTower.avgProj a`, `TensorTower.matchProj a`, `TensorTower.spinJones n`: the Jones
  projections.

## Main results

* `TensorTower.isAlgebraicJonesTower_spin`: the spin tower is an algebraic Jones tower.
* `TensorTower.exists_eq_sum_of_mem_spinLevel_odd`: the elements of an odd level.
-/

namespace TensorTower

variable {n : ℕ}

/-- The level `k` of the spin tower: the local algebra of the sites below `k / 2`, with the
diagonal algebra of the site `k / 2` added when `k` is odd. -/
noncomputable def spinLevel (n k : ℕ) : StarSubalgebra ℂ (TensorTower n) :=
  if Even k then level n (k / 2)
  else level n (k / 2 + 1) ⊓
    StarSubalgebra.centralizer ℂ (Set.range fun x : Fin n => siteUnit (n := n) (k / 2) x x)

/-- The projection onto the constant vector at the site `a`. -/
noncomputable def avgProj (a : ℕ) : TensorTower n :=
  (n : ℂ)⁻¹ • ∑ x : Fin n, ∑ y : Fin n, siteUnit a x y

/-- The projection onto the configurations with equal values at the sites `a` and `a + 1`. -/
noncomputable def matchProj (a : ℕ) : TensorTower n :=
  ∑ x : Fin n, siteUnit a x x * siteUnit (a + 1) x x

/-- The Jones projections of the spin tower. -/
noncomputable def spinJones (n : ℕ) : ℕ → TensorTower n
  | 0 => 0
  | k + 1 => if Even k then avgProj (k / 2) else matchProj (k / 2)

/-- The even levels. -/
theorem spinLevel_even (m : ℕ) : spinLevel n (2 * m) = level n m := by
  unfold spinLevel
  rw [if_pos (even_two_mul m), Nat.mul_div_cancel_left m two_pos]

/-- Membership in the odd levels. -/
theorem mem_spinLevel_odd {m : ℕ} {z : TensorTower n} :
    z ∈ spinLevel n (2 * m + 1) ↔
      z ∈ level n (m + 1) ∧ ∀ x : Fin n, siteUnit m x x * z = z * siteUnit m x x := by
  unfold spinLevel
  rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one m)), show (2 * m + 1) / 2 = m by omega,
    StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
  refine and_congr_right fun _ => ⟨fun h x => (h _ ⟨x, rfl⟩).1, ?_⟩
  rintro h g ⟨x, rfl⟩
  refine ⟨h x, ?_⟩
  rw [star_siteUnit]
  exact h x

/-- The Jones projection between an even level and the next. -/
theorem spinJones_even (m : ℕ) : spinJones n (2 * m + 1) = avgProj m := by
  show (if Even (2 * m) then avgProj (2 * m / 2) else matchProj (2 * m / 2)) = avgProj m
  rw [if_pos (even_two_mul m), Nat.mul_div_cancel_left m two_pos]

/-- The Jones projection between an odd level and the next. -/
theorem spinJones_odd (m : ℕ) : spinJones n (2 * m + 2) = matchProj m := by
  show (if Even (2 * m + 1) then avgProj ((2 * m + 1) / 2) else matchProj ((2 * m + 1) / 2)) =
    matchProj m
  rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one m)), show (2 * m + 1) / 2 = m by omega]

/-- A matrix unit at a site below `m` lies in the level `m`. -/
theorem siteUnit_mem_level {a m : ℕ} (ha : a < m) (x y : Fin n) :
    siteUnit (n := n) a x y ∈ level n m :=
  loc_mono (Finset.singleton_subset_iff.2 (Finset.mem_range.2 ha)) (siteUnit_mem_loc a x y)

/-- A matrix unit at the site `m` commutes with the level `m`. -/
theorem siteUnit_commute_level (m : ℕ) (x y : Fin n) {z : TensorTower n} (hz : z ∈ level n m) :
    siteUnit m x y * z = z * siteUnit m x y :=
  siteUnit_commute (T := Finset.range m) Finset.notMem_range_self x y hz

/-- A diagonal matrix unit at the site `m` lies in the odd level above the site. -/
theorem siteUnit_diag_mem_spinLevel (m : ℕ) (x : Fin n) :
    siteUnit (n := n) m x x ∈ spinLevel n (2 * m + 1) := by
  refine mem_spinLevel_odd.2 ⟨siteUnit_mem_level (Nat.lt_succ_self m) x x, fun y => ?_⟩
  by_cases h : y = x
  · rw [h]
  · rw [siteUnit_mul_siteUnit_of_ne m h, siteUnit_mul_siteUnit_of_ne m (Ne.symm h)]

/-- An even level lies in the odd level above it. -/
theorem level_le_spinLevel_odd (m : ℕ) : level n m ≤ spinLevel n (2 * m + 1) := fun _ hz =>
  mem_spinLevel_odd.2 ⟨level_mono m hz, fun x => siteUnit_commute_level m x x hz⟩

/-- An element of an odd level is a combination of the diagonal matrix units of its last site
with coefficients in the even level below. -/
theorem exists_eq_sum_of_mem_spinLevel_odd {m : ℕ} {z : TensorTower n}
    (hz : z ∈ spinLevel n (2 * m + 1)) :
    ∃ y : Fin n → TensorTower n, (∀ x, y x ∈ level n m) ∧ z = ∑ x, y x * siteUnit m x x := by
  obtain ⟨hzl, hzc⟩ := mem_spinLevel_odd.1 hz
  obtain ⟨y, hy, hzy⟩ := exists_eq_sum_mul_siteUnit (Finset.self_mem_range_succ m) hzl
  have herase : (Finset.range (m + 1)).erase m = Finset.range m := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  rw [herase] at hy
  refine ⟨fun x => y x x, fun x => hy x x, ?_⟩
  have hx : ∀ x, siteUnit m x x * z * siteUnit m x x = y x x * siteUnit m x x := by
    intro x
    rw [hzy, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single x]
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single x]
      · rw [← mul_assoc, siteUnit_commute_level m x x (hy x x), mul_assoc, mul_assoc,
          siteUnit_mul_siteUnit_same, siteUnit_mul_siteUnit_same]
      · intro l _ hl
        rw [mul_assoc, mul_assoc, siteUnit_mul_siteUnit_of_ne m hl, mul_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ x) h
    · intro k _ hk
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← mul_assoc, siteUnit_commute_level m x x (hy k l), mul_assoc (y k l),
        siteUnit_mul_siteUnit_of_ne m (Ne.symm hk), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ x) h
  calc z = z * ∑ x, siteUnit m x x := by rw [sum_siteUnit_diag, mul_one]
    _ = ∑ x, siteUnit m x x * z * siteUnit m x x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hzc x, mul_assoc, siteUnit_mul_siteUnit_same]
    _ = ∑ x, y x x * siteUnit m x x := Finset.sum_congr rfl fun x _ => hx x

/-- The average projection is self-adjoint. -/
theorem star_avgProj (a : ℕ) : star (avgProj (n := n) a) = avgProj a := by
  unfold avgProj
  rw [star_smul, star_sum, Complex.star_def, map_inv₀, Complex.conj_natCast, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_sum]
  exact Finset.sum_congr rfl fun y _ => star_siteUnit a x y

/-- Compressing a matrix unit by the average projection gives `n⁻¹`. -/
theorem avgProj_mul_siteUnit_mul_avgProj (a : ℕ) (k l : Fin n) :
    avgProj (n := n) a * siteUnit a k l * avgProj a = (n : ℂ)⁻¹ • avgProj a := by
  unfold avgProj
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  congr 2
  simp only [Finset.sum_mul, Finset.mul_sum, siteUnit_mul_siteUnit, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb])
    (fun h => absurd (Finset.mem_univ l) h), Finset.sum_comm]
  simp

/-- The average projection is idempotent. -/
theorem avgProj_mul_self [NeZero n] (a : ℕ) :
    avgProj (n := n) a * avgProj a = avgProj a := by
  have h : avgProj (n := n) a * avgProj a =
      ∑ k : Fin n, avgProj (n := n) a * siteUnit a k k * avgProj a := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_siteUnit_diag, mul_one]
  simp only [avgProj_mul_siteUnit_mul_avgProj, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at h
  rw [h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_smul]

/-- The average projection at a site lies in the local algebra above it. -/
theorem avgProj_mem_level (m : ℕ) : avgProj (n := n) m ∈ level n (m + 1) :=
  SMulMemClass.smul_mem _ (sum_mem fun x _ => sum_mem fun y _ =>
    siteUnit_mem_level (Nat.lt_succ_self m) x y)

/-- A matrix unit is a multiple of a compression of the average projection. -/
theorem siteUnit_eq_smul_avgProj [NeZero n] (a : ℕ) (p q : Fin n) :
    siteUnit (n := n) a p q = (n : ℂ) • (siteUnit a p p * avgProj a * siteUnit a q q) := by
  unfold avgProj
  rw [mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_smul]
  simp [Finset.mul_sum, Finset.sum_mul, siteUnit_mul_siteUnit]

/-- The diagonal projection of two neighbouring sites is self-adjoint. -/
theorem star_matchProj (a : ℕ) : star (matchProj (n := n) a) = matchProj a := by
  unfold matchProj
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul, star_siteUnit, star_siteUnit, siteUnit_commute_siteUnit (Nat.succ_ne_self a)]

/-- Compressing an operator of the lower sites by the diagonal projection gives its diagonal part
at the last of these sites. -/
theorem matchProj_mul_mul_matchProj (m : ℕ) {z : TensorTower n} (hz : z ∈ level n (m + 1)) :
    matchProj m * z * matchProj m =
      (∑ k, siteUnit m k k * z * siteUnit m k k) * matchProj m := by
  unfold matchProj
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : ∀ i : Fin n, siteUnit (m + 1) i i * siteUnit m k k =
      siteUnit (n := n) m k k * siteUnit (m + 1) i i := fun i =>
    siteUnit_commute_siteUnit (Nat.succ_ne_self m) i i k k
  by_cases hjk : j = k
  · subst hjk
    calc siteUnit m j j * siteUnit (m + 1) j j * z * (siteUnit m j j * siteUnit (m + 1) j j)
        = siteUnit m j j * (siteUnit (m + 1) j j * z) * siteUnit m j j * siteUnit (m + 1) j j := by
          simp only [mul_assoc]
      _ = siteUnit m j j * z * (siteUnit (m + 1) j j * siteUnit m j j) *
            siteUnit (m + 1) j j := by
          rw [siteUnit_commute_level (m + 1) j j hz]; simp only [mul_assoc]
      _ = siteUnit m j j * z * siteUnit m j j *
            (siteUnit (m + 1) j j * siteUnit (m + 1) j j) := by
          rw [hc]; simp only [mul_assoc]
      _ = _ := by
          simp only [mul_assoc]
          rw [← mul_assoc (siteUnit m j j) (siteUnit m j j), siteUnit_mul_siteUnit_same,
            siteUnit_mul_siteUnit_same]
  · have h1 : siteUnit m j j * siteUnit (m + 1) j j * z *
        (siteUnit m k k * siteUnit (m + 1) k k) = 0 := by
      calc siteUnit m j j * siteUnit (m + 1) j j * z * (siteUnit m k k * siteUnit (m + 1) k k)
          = siteUnit m j j * (siteUnit (m + 1) j j * z) *
              (siteUnit m k k * siteUnit (m + 1) k k) := by simp only [mul_assoc]
        _ = siteUnit m j j * z * (siteUnit (m + 1) j j * siteUnit m k k) *
              siteUnit (m + 1) k k := by
            rw [siteUnit_commute_level (m + 1) j j hz]; simp only [mul_assoc]
        _ = siteUnit m j j * z * siteUnit m k k *
              (siteUnit (m + 1) j j * siteUnit (m + 1) k k) := by
            rw [hc]; simp only [mul_assoc]
        _ = 0 := by rw [siteUnit_mul_siteUnit_of_ne (m + 1) hjk, mul_zero]
    rw [h1, mul_assoc _ (siteUnit m j j), ← mul_assoc (siteUnit m j j) (siteUnit m k k),
      siteUnit_mul_siteUnit_of_ne m hjk, zero_mul, mul_zero]

/-- The diagonal projection lies in the odd level above its sites. -/
theorem matchProj_mem_spinLevel (m : ℕ) : matchProj (n := n) m ∈ spinLevel n (2 * (m + 1) + 1) := by
  refine (spinLevel n (2 * (m + 1) + 1)).sum_mem fun x _ => mul_mem ?_ ?_
  · exact level_le_spinLevel_odd (m + 1) (siteUnit_mem_level (Nat.lt_succ_self m) x x)
  · exact siteUnit_diag_mem_spinLevel (m + 1) x

/-- The diagonal projection is idempotent. -/
theorem matchProj_mul_self (m : ℕ) : matchProj (n := n) m * matchProj m = matchProj m := by
  have h := matchProj_mul_mul_matchProj (n := n) m (one_mem (level n (m + 1)))
  simp only [mul_one, siteUnit_mul_siteUnit_same, sum_siteUnit_diag, one_mul] at h
  exact h

/-- A diagonal matrix unit at the site above is a sum of compressions of the diagonal
projection. -/
theorem siteUnit_succ_eq_sum_matchProj (m : ℕ) (x : Fin n) :
    siteUnit (n := n) (m + 1) x x = ∑ p, siteUnit m p x * matchProj m * siteUnit m x p := by
  have h : ∀ p : Fin n, siteUnit m p x * matchProj m * siteUnit m x p =
      siteUnit m p p * siteUnit (m + 1) x x := by
    intro p
    unfold matchProj
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single x]
    · rw [← mul_assoc, siteUnit_mul_siteUnit_same, mul_assoc,
        siteUnit_commute_siteUnit (Nat.succ_ne_self m), ← mul_assoc, siteUnit_mul_siteUnit_same]
    · intro k _ hk
      rw [← mul_assoc, siteUnit_mul_siteUnit_of_ne m (Ne.symm hk), zero_mul, zero_mul]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  rw [Finset.sum_congr rfl fun p _ => h p, ← Finset.sum_mul, sum_siteUnit_diag, one_mul]

/-- The levels increase. -/
theorem spinLevel_mono (k : ℕ) : spinLevel n k ≤ spinLevel n (k + 1) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [spinLevel_even]
    exact level_le_spinLevel_odd m
  · intro z hz
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, spinLevel_even]
    exact (mem_spinLevel_odd.1 hz).1

/-- The trace of a product of an element of an even level and a matrix unit of the next site. -/
theorem tr_mul_siteUnit_mul [NeZero n] {m : ℕ} (k l : Fin n) {y z : TensorTower n}
    (hy : y ∈ level n m) (hz : z ∈ level n m) :
    tr (y * siteUnit m k l * z) = if k = l then (n : ℂ)⁻¹ * tr (y * z) else 0 := by
  rw [mul_assoc, siteUnit_commute_level m k l hz, ← mul_assoc, tr_mul_comm,
    tr_siteUnit_mul Finset.notMem_range_self k l (mul_mem hy hz)]

/-- The trace of a matrix unit at the site `m` times an element of the level `m`. -/
theorem tr_mul_siteUnit [NeZero n] {m : ℕ} (k l : Fin n) {y : TensorTower n}
    (hy : y ∈ level n m) :
    tr (y * siteUnit m k l) = if k = l then (n : ℂ)⁻¹ * tr y else 0 := by
  simpa using tr_mul_siteUnit_mul k l hy (one_mem (level n m))

/-- The Markov property with the constant `n⁻¹`. -/
theorem tr_mul_spinJones [NeZero n] (k : ℕ) {z : TensorTower n} (hz : z ∈ spinLevel n (k + 1)) :
    tr (z * spinJones n (k + 1)) = (n : ℂ)⁻¹ * tr z := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨y, hy, rfl⟩ := exists_eq_sum_of_mem_spinLevel_odd hz
    rw [spinJones_even, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, tr_mul_siteUnit x x (hy x), if_pos rfl]
    unfold avgProj
    rw [mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      map_sum]
    congr 1
    rw [Finset.sum_eq_single x]
    · simp [Finset.mul_sum, siteUnit_mul_siteUnit, tr_mul_siteUnit, hy x]
    · intro i _ hi
      simp [Finset.mul_sum, siteUnit_mul_siteUnit, Ne.symm hi]
    · intro h
      exact absurd (Finset.mem_univ x) h
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, spinLevel_even] at hz
    rw [spinJones_odd]
    have h : ∀ x : Fin n, tr (z * (siteUnit m x x * siteUnit (m + 1) x x)) =
        (n : ℂ)⁻¹ * tr (z * siteUnit m x x) := fun x => by
      rw [← mul_assoc, tr_mul_siteUnit x x
        (mul_mem hz (siteUnit_mem_level (Nat.lt_succ_self m) x x)), if_pos rfl]
    unfold matchProj
    rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum, ← map_sum,
      ← Finset.mul_sum, sum_siteUnit_diag, mul_one]

/-- The trace of the first Jones projection is `n⁻¹`. -/
theorem tr_spinJones_one [NeZero n] : tr (spinJones n 1) = (n : ℂ)⁻¹ := by
  simpa [tr_one] using tr_mul_spinJones (n := n) 0 (one_mem _)

/-- The Jones projections implement the conditional expectations. -/
theorem exists_spinJones_mul_mul [NeZero n] (k : ℕ) {z : TensorTower n}
    (hz : z ∈ spinLevel n (k + 1)) :
    ∃ y ∈ spinLevel n k, (∀ w ∈ spinLevel n k, tr (y * w) = tr (z * w)) ∧
      spinJones n (k + 1) * z * spinJones n (k + 1) = y * spinJones n (k + 1) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨y, hy, rfl⟩ := exists_eq_sum_of_mem_spinLevel_odd hz
    rw [spinLevel_even, spinJones_even]
    refine ⟨(n : ℂ)⁻¹ • ∑ x, y x, SMulMemClass.smul_mem _ (sum_mem fun x _ => hy x),
      fun w hw => ?_, ?_⟩
    · rw [smul_mul_assoc, map_smul, smul_eq_mul, Finset.sum_mul, Finset.sum_mul, map_sum,
        map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [tr_mul_siteUnit_mul x x (hy x) hw, if_pos rfl]
    · have hP : ∀ x, avgProj m * y x = y x * avgProj m := fun x => by
        unfold avgProj
        rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => siteUnit_commute_level m i j (hy x)
      rw [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, hP, mul_assoc (y x), mul_assoc (y x), avgProj_mul_siteUnit_mul_avgProj,
        mul_smul_comm]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, spinLevel_even] at hz
    rw [spinJones_odd]
    refine ⟨∑ k, siteUnit m k k * z * siteUnit m k k, mem_spinLevel_odd.2 ⟨?_, fun x => ?_⟩,
      fun w hw => ?_, matchProj_mul_mul_matchProj m hz⟩
    · exact sum_mem fun k _ => mul_mem (mul_mem (siteUnit_mem_level (Nat.lt_succ_self m) k k) hz)
        (siteUnit_mem_level (Nat.lt_succ_self m) k k)
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single x, Finset.sum_eq_single x]
      · rw [mul_assoc _ (siteUnit m x x) (siteUnit m x x), siteUnit_mul_siteUnit_same, ← mul_assoc,
          ← mul_assoc, siteUnit_mul_siteUnit_same]
      · intro k _ hk
        rw [mul_assoc _ (siteUnit m k k), siteUnit_mul_siteUnit_of_ne m hk, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ x) h
      · intro k _ hk
        rw [← mul_assoc, ← mul_assoc, siteUnit_mul_siteUnit_of_ne m (Ne.symm hk), zero_mul,
          zero_mul]
      · intro h
        exact absurd (Finset.mem_univ x) h
    · have h1 : ∀ k, tr (siteUnit m k k * z * siteUnit m k k * w) =
          tr (siteUnit m k k * (z * w)) := by
        intro k
        rw [mul_assoc _ (siteUnit m k k) w, (mem_spinLevel_odd.1 hw).2 k, ← mul_assoc, tr_mul_comm,
          ← mul_assoc, ← mul_assoc, siteUnit_mul_siteUnit_same, mul_assoc]
      rw [Finset.sum_mul, map_sum, Finset.sum_congr rfl fun k _ => h1 k, ← map_sum,
        ← Finset.sum_mul, sum_siteUnit_diag, one_mul]

/-- Each level is spanned by the products through the Jones projection below it. -/
theorem span_spinLevel [NeZero n] (k : ℕ) :
    Submodule.span ℂ {w : TensorTower n | ∃ x ∈ spinLevel n (k + 1), ∃ y ∈ spinLevel n (k + 1),
      w = x * spinJones n (k + 1) * y} = (spinLevel n (k + 2)).toSubalgebra.toSubmodule := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro w ⟨x, hx, y, hy, rfl⟩
      refine (spinLevel n (2 * m + 2)).mul_mem ((spinLevel n (2 * m + 2)).mul_mem
        (spinLevel_mono _ hx) ?_) (spinLevel_mono _ hy)
      rw [spinJones_even, show 2 * m + 2 = 2 * (m + 1) by omega, spinLevel_even]
      exact avgProj_mem_level m
    · intro z hz
      have hz' : z ∈ level n (m + 1) := by
        rw [← spinLevel_even]; exact hz
      obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_siteUnit (Finset.self_mem_range_succ m) hz'
      have herase : (Finset.range (m + 1)).erase m = Finset.range m := by
        rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
      rw [herase] at hy
      refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_
      rw [siteUnit_eq_smul_avgProj, mul_smul_comm]
      refine Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨y p q * siteUnit m p p, mul_mem (level_le_spinLevel_odd m (hy p q))
          (siteUnit_diag_mem_spinLevel m p), siteUnit m q q, siteUnit_diag_mem_spinLevel m q, ?_⟩)
      rw [spinJones_even]
      simp only [mul_assoc]
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro w ⟨x, hx, y, hy, rfl⟩
      refine (spinLevel n (2 * m + 1 + 2)).mul_mem ((spinLevel n (2 * m + 1 + 2)).mul_mem
        (spinLevel_mono _ hx) ?_) (spinLevel_mono _ hy)
      rw [spinJones_odd, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
      exact matchProj_mem_spinLevel m
    · intro z hz
      have hz' : z ∈ spinLevel n (2 * (m + 1) + 1) := by
        rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega]; exact hz
      obtain ⟨y, hy, rfl⟩ := exists_eq_sum_of_mem_spinLevel_odd hz'
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [siteUnit_succ_eq_sum_matchProj, Finset.mul_sum]
      refine Submodule.sum_mem _ fun p _ => Submodule.subset_span
        ⟨y x * siteUnit m p x, ?_, siteUnit m x p, ?_, ?_⟩
      · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, spinLevel_even]
        exact mul_mem (hy x) (siteUnit_mem_level (Nat.lt_succ_self m) p x)
      · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, spinLevel_even]
        exact siteUnit_mem_level (Nat.lt_succ_self m) x p
      · rw [spinJones_odd]
        simp only [mul_assoc]

/-- **The spin tower is an algebraic Jones tower**, of index `n`. -/
theorem isAlgebraicJonesTower_spin [NeZero n] :
    Subfactor.IsAlgebraicJonesTower (spinLevel n) (spinJones n) tr := by
  refine ⟨spinLevel_mono, tr_one, fun _ x _ y _ => tr_mul_comm x y,
    fun _ x _ hx => tr_star_mul_self_pos x hx, rfl, fun k => ?_,
    fun k x hx => exists_spinJones_mul_mul k hx, span_spinLevel, fun k x hx => ?_⟩
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [spinJones_even]; exact ⟨avgProj_mul_self m, star_avgProj m⟩
    · rw [spinJones_odd]; exact ⟨matchProj_mul_self m, star_matchProj m⟩
  · rw [tr_mul_spinJones k hx, tr_spinJones_one]

end TensorTower
