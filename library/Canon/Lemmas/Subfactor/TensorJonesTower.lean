import Canon.Lemmas.TensorTower.Lattice

/-!
# The tower of matrix algebras as a Jones tower: the laws

In the infinite tensor power of `M_n(ℂ)` the local algebras of the sites `0, …, k - 1` form the
tower `ℂ ⊆ M_n ⊆ M_n ⊗ M_n ⊆ ⋯`, and the projection `jones n (k + 1)` onto the maximally
entangled vector of the sites `k` and `k + 1` is the Jones projection of the inclusion of the
level `k` in the level `k + 1`. This file proves the laws of a Jones tower for these data, one
lemma for each law, without naming the predicate.
-/

namespace TensorTower

variable {n : ℕ}

/-- The level `k` of the tower: the local algebra of the sites `0, …, k - 1`. -/
noncomputable def level (n k : ℕ) : StarSubalgebra ℂ (TensorTower n) :=
  loc n (Finset.range k)

/-- The levels increase. -/
theorem level_mono (k : ℕ) : level n k ≤ level n (k + 1) :=
  loc_mono (Finset.range_subset_range.2 (Nat.le_succ k))

/-- The level `0` consists of the scalars. -/
theorem level_zero : level n 0 = ⊥ := by
  unfold level
  rw [Finset.range_zero, loc_empty]

/-- The Jones projection of index `k + 1` sits on the sites `k` and `k + 1`. -/
theorem jones_succ (k : ℕ) : jones n (k + 1) = jonesAt k (k + 1) :=
  jones_of_pos (Nat.succ_le_succ (Nat.zero_le k))

/-- The Jones projection of index `k + 1` lies in the level `k + 2`. -/
theorem jones_succ_mem_level (k : ℕ) : jones n (k + 1) ∈ level n (k + 2) := by
  rw [jones_succ]
  refine loc_mono ?_ (jonesAt_mem_loc k (k + 1))
  intro a ha
  rw [Finset.mem_insert, Finset.mem_singleton] at ha
  rw [Finset.mem_range]
  omega

/-- A matrix unit at the site `b` is a combination of products `x * e * y` with `x`, `y` matrix
units at the site `a` and `e` the projection onto the maximally entangled vector of `a`, `b`. -/
theorem siteUnit_eq_smul_sum [NeZero n] {a b : ℕ} (hab : a ≠ b) (k l : Fin n) :
    siteUnit (n := n) b k l =
      (n : ℂ) • ∑ i : Fin n, siteUnit a i k * jonesAt a b * siteUnit a l i := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h1 : ∀ i : Fin n, siteUnit (n := n) a i k * jonesAt a b * siteUnit a l i =
      (n : ℂ)⁻¹ • (siteUnit a i i * siteUnit b k l) := by
    intro i
    unfold jonesAt
    rw [mul_smul_comm, smul_mul_assoc, siteUnit_mul_pairSum, Finset.sum_mul]
    congr 1
    have h2 : ∀ q : Fin n, siteUnit (n := n) a i q * siteUnit b k q * siteUnit a l i =
        if q = l then siteUnit a i i * siteUnit b k l else 0 := by
      intro q
      rw [mul_assoc, ← siteUnit_commute_siteUnit hab l i k q, ← mul_assoc, siteUnit_mul_siteUnit]
      by_cases hq : q = l
      · rw [if_pos hq, if_pos hq, hq]
      · rw [if_neg hq, if_neg hq, zero_mul]
    simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [h1]
  rw [← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hn, one_smul, ← Finset.sum_mul,
    sum_siteUnit_diag, one_mul]

/-- The level `k + 2` is the linear span of the products `x * e * y` with `x`, `y` in the level
`k + 1` and `e` the Jones projection of index `k + 1`. -/
theorem span_level_mul_jones_mul [NeZero n] (k : ℕ) :
    Submodule.span ℂ {z : TensorTower n | ∃ x ∈ level n (k + 1), ∃ y ∈ level n (k + 1),
      z = x * jones n (k + 1) * y} = (level n (k + 2)).toSubalgebra.toSubmodule := by
  have hk : k ∈ Finset.range (k + 1) := Finset.self_mem_range_succ k
  have hk1 : k + 1 ∈ Finset.range (k + 2) := Finset.self_mem_range_succ (k + 1)
  have hsub : Finset.range (k + 1) ⊆ Finset.range (k + 2) :=
    Finset.range_subset_range.2 (Nat.le_succ _)
  have herase : (Finset.range (k + 2)).erase (k + 1) = Finset.range (k + 1) := by
    rw [Finset.range_add_one (n := k + 1), Finset.erase_insert Finset.notMem_range_self]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact (level n (k + 2)).mul_mem
      ((level n (k + 2)).mul_mem (loc_mono hsub hx) (jones_succ_mem_level k)) (loc_mono hsub hy)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_siteUnit hk1 (show z ∈ loc n (Finset.range (k + 2))
      from hz)
    rw [herase] at hy
    refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_
    rw [siteUnit_eq_smul_sum (Nat.ne_of_lt (Nat.lt_succ_self k)) p q, mul_smul_comm,
      Finset.mul_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    refine Submodule.subset_span ⟨y p q * siteUnit k i p, ?_, siteUnit k q i, ?_, ?_⟩
    · exact mul_mem (hy p q) (loc_mono (Finset.singleton_subset_iff.2 hk) (siteUnit_mem_loc k i p))
    · exact loc_mono (Finset.singleton_subset_iff.2 hk) (siteUnit_mem_loc k q i)
    · rw [jones_succ]
      simp only [mul_assoc]

/-- The Jones projection of index `k + 1` implements the conditional expectation of the level
`k + 1` onto the level `k`. -/
theorem jones_mul_mul_jones_level [NeZero n] (k : ℕ) {x : TensorTower n}
    (hx : x ∈ level n (k + 1)) :
    jones n (k + 1) * x * jones n (k + 1) = cond (Finset.range k) x * jones n (k + 1) := by
  have herase : (Finset.range (k + 1)).erase k = Finset.range k := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  rw [jones_succ, jonesAt_mul_mul_jonesAt (T := Finset.range (k + 1))
    (Finset.self_mem_range_succ k) Finset.notMem_range_self hx, herase]

/-- The Markov property: the trace of `x * jones n (k + 1)` is `n⁻²` times the trace of `x` for
`x` in the level `k + 1`. -/
theorem tr_mul_jones_level [NeZero n] (k : ℕ) {x : TensorTower n} (hx : x ∈ level n (k + 1)) :
    tr (x * jones n (k + 1)) = (n : ℂ)⁻¹ ^ 2 * tr x := by
  rw [tr_mul_comm, jones_succ,
    tr_jonesAt_mul (Nat.ne_of_lt (Nat.lt_succ_self k)) Finset.notMem_range_self hx]

/-- The trace of the first Jones projection is `n⁻²`. -/
theorem tr_jones_one [NeZero n] : tr (jones n 1) = (n : ℂ)⁻¹ ^ 2 := by
  have h := tr_mul_jones_level (n := n) 0 (one_mem _)
  rwa [one_mul, tr_one, mul_one] at h

/-- An off-diagonal matrix unit is not a scalar. -/
theorem siteUnit_notMem_bot [NeZero n] (a : ℕ) {k l : Fin n} (hkl : k ≠ l) :
    siteUnit (n := n) a k l ∉ (⊥ : StarSubalgebra ℂ (TensorTower n)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h1 : (1 : TensorTower n) ≠ 0 := by
    intro h
    have := tr_one (n := n)
    rw [h, map_zero] at this
    exact zero_ne_one this
  intro h
  rw [StarSubalgebra.mem_bot] at h
  obtain ⟨c, hc⟩ := h
  have h3 : siteUnit (n := n) a k l * siteUnit a k l = 0 :=
    siteUnit_mul_siteUnit_of_ne a (Ne.symm hkl) k l
  have h4 : siteUnit (n := n) a k l * siteUnit a l k = siteUnit a k k :=
    siteUnit_mul_siteUnit_same a k l k
  have h5 : tr (siteUnit (n := n) a k k) = (n : ℂ)⁻¹ := by
    have := tr_siteUnit_mul (n := n) (T := ∅) (a := a) (Finset.notMem_empty a) k k (one_mem _)
    simpa [tr_one] using this
  rw [← hc, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, one_mul, smul_eq_zero] at h3
  rcases h3 with h3 | h3
  · have hc0 : c = 0 := by simpa using h3
    rw [← hc, hc0, map_zero, zero_mul] at h4
    rw [← h4, map_zero] at h5
    exact inv_ne_zero hn h5.symm
  · exact h1 h3

/-- An element of the local algebra of `T` that commutes with the matrix units at a site `a` of
`T` lies in the local algebra of the other sites. -/
theorem mem_loc_erase_of_commute [NeZero n] {T : Finset ℕ} {a : ℕ} (ha : a ∈ T)
    {x : TensorTower n} (hx : x ∈ loc n T)
    (hc : ∀ k l : Fin n, siteUnit a k l * x = x * siteUnit a k l) : x ∈ loc n (T.erase a) := by
  have h1 : x = ∑ k : Fin n, siteUnit a k 0 * x * siteUnit a 0 k := by
    have h2 : ∀ k : Fin n, siteUnit a k 0 * x * siteUnit a 0 k = x * siteUnit a k k := by
      intro k
      rw [hc, mul_assoc, siteUnit_mul_siteUnit_same]
    simp only [h2]
    rw [← Finset.mul_sum, sum_siteUnit_diag, mul_one]
  obtain ⟨y, hy, hxy⟩ := exists_eq_sum_mul_siteUnit ha hx
  have h3 : ∀ k p q : Fin n, siteUnit a k 0 * (y p q * siteUnit a p q) * siteUnit a 0 k =
      if p = 0 ∧ q = 0 then y 0 0 * siteUnit a k k else 0 := by
    intro k p q
    rw [← mul_assoc, siteUnit_commute (Finset.notMem_erase a T) k 0 (hy p q), mul_assoc (y p q),
      siteUnit_mul_siteUnit, mul_assoc]
    by_cases hp : p = 0
    · subst hp
      rw [if_pos rfl, siteUnit_mul_siteUnit]
      by_cases hq : q = 0
      · subst hq
        rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
      · rw [if_neg hq, if_neg (fun h => hq h.2), mul_zero]
    · rw [if_neg (Ne.symm hp), if_neg (fun h => hp h.1), zero_mul, mul_zero]
  have h4 : x = y 0 0 := by
    rw [h1]
    conv_lhs => rw [hxy]
    simp only [Finset.mul_sum, Finset.sum_mul, h3]
    have h5 : ∀ k : Fin n, (∑ p : Fin n, ∑ q : Fin n,
        if p = 0 ∧ q = 0 then y 0 0 * siteUnit a k k else 0) = y 0 0 * siteUnit a k k := by
      intro k
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
      · simp
      · intro q _ hq
        rw [if_neg (fun h => hq h.2)]
      · intro h
        exact absurd (Finset.mem_univ _) h
      · intro p _ hp
        exact Finset.sum_eq_zero fun q _ => if_neg (fun h => hp h.1)
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [h5]
    rw [← Finset.mul_sum, sum_siteUnit_diag, mul_one]
  rw [h4]
  exact hy 0 0

/-- The higher relative commutants of the tower of matrix algebras: for `i ≤ j` the algebra of
the sites `i, …, j - 1` consists of the elements of the level `j` that commute with the
level `i`. -/
theorem mem_interval_iff [NeZero n] {i j : ℕ} {x : TensorTower n} :
    x ∈ interval n i j ↔ x ∈ level n j ∧ ∀ y ∈ level n i, y * x = x * y := by
  constructor
  · intro hx
    refine ⟨loc_mono ?_ hx, fun y hy => ?_⟩
    · intro a ha
      rw [Finset.mem_Ico] at ha
      exact Finset.mem_range.2 ha.2
    · refine commute_of_mem_loc ?_ hy hx
      rw [Finset.disjoint_left]
      intro a ha ha'
      rw [Finset.mem_range] at ha
      rw [Finset.mem_Ico] at ha'
      omega
  · rintro ⟨hx, hc⟩
    induction i with
    | zero =>
      unfold interval
      rw [← Finset.range_eq_Ico]
      exact hx
    | succ i ih =>
      have h1 : x ∈ interval n i j := ih fun y hy => hc y (level_mono i hy)
      by_cases hij : i < j
      · have h2 : x ∈ loc n ((Finset.Ico i j).erase i) := by
          refine mem_loc_erase_of_commute (Finset.mem_Ico.2 ⟨le_rfl, hij⟩) h1 fun k l => ?_
          exact hc _ (loc_mono (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))
            (siteUnit_mem_loc i k l))
        have h3 : (Finset.Ico i j).erase i = Finset.Ico (i + 1) j := by
          ext a
          rw [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ico]
          omega
        rw [h3] at h2
        exact h2
      · have h3 : Finset.Ico (i + 1) j = Finset.Ico i j := by
          rw [Finset.Ico_eq_empty_iff.2 (by omega), Finset.Ico_eq_empty_iff.2 (by omega)]
        unfold interval at h1 ⊢
        rw [h3]
        exact h1

/-- Uniqueness of the trace on a full matrix algebra: a linear functional on square matrices
that takes the same value at `A * B` and at `B * A` is a multiple of the trace. -/
theorem card_mul_apply_eq_of_tracial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (hf : ∀ A B, f (A * B) = f (B * A)) (A : Matrix ι ι ℂ) :
    (Fintype.card ι : ℂ) * f A = f 1 * A.trace := by
  have h1 : ∀ i j, i ≠ j → f (Matrix.single i j 1) = 0 := by
    intro i j hij
    have h : Matrix.single i j (1 : ℂ) = Matrix.single i i 1 * Matrix.single i j 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    rw [h, hf, Matrix.single_mul_single_of_ne (h := Ne.symm hij), map_zero]
  have h2 : ∀ i k, f (Matrix.single i i 1) = f (Matrix.single k k 1) := by
    intro i k
    have h : Matrix.single i i (1 : ℂ) = Matrix.single i k 1 * Matrix.single k i 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    rw [h, hf, Matrix.single_mul_single_same, mul_one]
  have h3 : ∀ (i j : ι) (a : ℂ), f (Matrix.single i j a) = a * f (Matrix.single i j 1) := by
    intro i j a
    have h : Matrix.single i j a = a • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, smul_eq_mul]
  have h4 : ∀ B : Matrix ι ι ℂ, f B = ∑ i, B i i * f (Matrix.single i i 1) := by
    intro B
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_eq_single i]
    · exact h3 i i _
    · intro j _ hji
      rw [h3, h1 i j (Ne.symm hji), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h5 : ∀ i, f 1 = (Fintype.card ι : ℂ) * f (Matrix.single i i 1) := by
    intro i
    rw [h4 1, Finset.sum_congr rfl fun k _ => by rw [Matrix.one_apply_eq, one_mul, h2 k i],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h4 A, Finset.mul_sum, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h5 i, Matrix.diag_apply]
  ring

/-- The trace is the only normalised trace on a local algebra: a linear functional `φ` on a
star-subalgebra `S` with `φ (x * y) = φ (y * x)` is `φ 1` times the trace on each local algebra
contained in `S`. -/
theorem apply_eq_mul_tr_of_tracial [NeZero n] {T : Finset ℕ}
    {S : StarSubalgebra ℂ (TensorTower n)} (hT : loc n T ≤ S) (φ : S →ₗ[ℂ] ℂ)
    (hφ : ∀ x y : S, φ (x * y) = φ (y * x)) (x : S) (hx : (x : TensorTower n) ∈ loc n T) :
    φ x = φ 1 * tr (x : TensorTower n) := by
  let f : Loc n T →ₗ[ℂ] ℂ :=
    { toFun := fun A => φ ⟨of T A, hT (of_mem_loc A)⟩
      map_add' := fun A B => by
        rw [← map_add]
        exact congrArg φ (Subtype.ext (map_add _ _ _))
      map_smul' := fun c A => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg φ (Subtype.ext (map_smul _ _ _)) }
  have hf : ∀ A B, f (A * B) = f (B * A) := by
    intro A B
    have h1 : (⟨of T (A * B), hT (of_mem_loc _)⟩ : S) =
        ⟨of T A, hT (of_mem_loc A)⟩ * ⟨of T B, hT (of_mem_loc B)⟩ :=
      Subtype.ext (map_mul _ _ _)
    have h2 : (⟨of T (B * A), hT (of_mem_loc _)⟩ : S) =
        ⟨of T B, hT (of_mem_loc B)⟩ * ⟨of T A, hT (of_mem_loc A)⟩ :=
      Subtype.ext (map_mul _ _ _)
    show φ _ = φ _
    rw [h1, h2, hφ]
  obtain ⟨A, hA⟩ := mem_loc.1 hx
  have h3 := card_mul_apply_eq_of_tracial f hf A
  have h4 : f A = φ x := congrArg φ (Subtype.ext hA)
  have h5 : f 1 = φ 1 := congrArg φ (Subtype.ext (map_one _))
  have h6 : tr (x : TensorTower n) = locTr T A := by rw [← hA, tr_of]
  have hc := card_config_ne_zero (n := n) T
  rw [h4, h5] at h3
  rw [h6]
  unfold locTr
  field_simp
  rw [← h3]
  ring

end TensorTower
