import Canon.Lemmas.TensorTower.Jones
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The lattice of interval algebras of the infinite tensor power

The local algebras of the intervals `[i, j)` of sites of the infinite tensor power of `M_n(ℂ)`,
with the trace, the conditional expectations onto them and the projections onto the maximally
entangled vectors of two neighbouring sites, satisfy all the laws of a λ-lattice with modulus
`n`, and the standard condition. This file proves these laws one by one.
-/

open Module

namespace TensorTower

variable {n : ℕ}

/-- The local algebra of the interval of sites `i, …, j - 1`. -/
noncomputable def interval (n i j : ℕ) : StarSubalgebra ℂ (TensorTower n) :=
  loc n (Finset.Ico i j)

/-- The conditional expectation onto the local algebra of the interval of sites
`i, …, j - 1`. -/
noncomputable def intervalCond [NeZero n] (i j : ℕ) : TensorTower n →ₗ[ℂ] TensorTower n :=
  cond (Finset.Ico i j)

/-- The `j`-th Jones projection: the projection onto the maximally entangled vector of the
sites `j - 1` and `j`, and zero for `j = 0`. -/
noncomputable def jones (n j : ℕ) : TensorTower n :=
  if j = 0 then 0 else jonesAt (j - 1) j

/-- The local algebra of the empty set of sites consists of the scalars. -/
theorem loc_empty : loc n ∅ = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  obtain ⟨y, rfl⟩ := mem_loc.1 hx
  have hy : y = (y default default) • (1 : Loc n ∅) := by
    funext p q
    rw [Subsingleton.elim p default, Subsingleton.elim q default]
    simp
  rw [hy, map_smul, map_one]
  exact StarSubalgebra.mem_bot.2 ⟨_, Algebra.algebraMap_eq_smul_one _⟩

/-- The algebra of an empty interval consists of the scalars. -/
theorem interval_eq_bot (i j : ℕ) (h : j ≤ i) : interval n i j = ⊥ := by
  unfold interval
  rw [Finset.Ico_eq_empty_iff.2 (by omega), loc_empty]

/-- The interval algebras grow with the interval. -/
theorem interval_mono (i j k l : ℕ) (hk : k ≤ i) (hl : j ≤ l) :
    interval n i j ≤ interval n k l :=
  loc_mono (Finset.Ico_subset_Ico hk hl)

/-- Every element lies in the algebra of an initial interval. -/
theorem exists_mem_interval (x : TensorTower n) : ∃ k, x ∈ interval n 0 k := by
  obtain ⟨k, hk⟩ := exists_mem_loc_range x
  exact ⟨k, by rwa [interval, ← Finset.range_eq_Ico]⟩

/-- The interval algebras have finite dimension. -/
instance (i j : ℕ) : FiniteDimensional ℂ (interval n i j) :=
  inferInstanceAs (FiniteDimensional ℂ (loc n (Finset.Ico i j)))

/-- The algebras of two intervals, the first ending before the second begins, commute. -/
theorem interval_commute (i j k l : ℕ) (hjk : j ≤ k) {x y : TensorTower n}
    (hx : x ∈ interval n i j) (hy : y ∈ interval n k l) : x * y = y * x := by
  refine commute_of_mem_loc ?_ hx hy
  rw [Finset.disjoint_left]
  intro a ha ha'
  rw [Finset.mem_Ico] at ha ha'
  omega

section

variable [NeZero n]

/-- The trace is strictly positive on `x⋆ x` for `x ≠ 0`. -/
theorem tr_star_mul_self_pos (x : TensorTower n) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r := by
  obtain ⟨r, hr, h⟩ := tr_star_mul_self_nonneg x
  refine ⟨r, lt_of_le_of_ne hr (fun h0 => hx ?_), h⟩
  rw [← h0, Complex.ofReal_zero] at h
  exact tr_star_mul_self_eq_zero h

/-- The conditional expectation onto an interval algebra takes its values there. -/
theorem intervalCond_mem (i j : ℕ) (x : TensorTower n) : intervalCond i j x ∈ interval n i j :=
  cond_mem_loc _ x

/-- The conditional expectation onto an interval algebra preserves the trace against the
elements of that algebra. -/
theorem tr_intervalCond_mul (i j : ℕ) (x y : TensorTower n) (hy : y ∈ interval n i j) :
    tr (intervalCond i j x * y) = tr (x * y) :=
  tr_cond_mul _ x hy

/-- The commuting square relations between the interval algebras. -/
theorem intervalCond_intervalCond (i j k l : ℕ) (hik : i ≤ k) (_hkj : k ≤ j) (hjl : j ≤ l)
    (x : TensorTower n) : intervalCond i j (intervalCond k l x) = intervalCond k j x := by
  unfold intervalCond
  rw [cond_cond, Finset.Ico_inter_Ico, max_eq_right hik, min_eq_left hjl]

end

/-- There is no Jones projection of index zero. -/
theorem jones_zero : jones n 0 = 0 := if_pos rfl

/-- For `j ≥ 1` the `j`-th Jones projection is the projection onto the maximally entangled
vector of the sites `j - 1` and `j`. -/
theorem jones_of_pos {j : ℕ} (hj : 1 ≤ j) : jones n j = jonesAt (j - 1) j :=
  if_neg (by omega)

/-- The `j`-th Jones projection lies in the algebra of the sites `j - 1` and `j`. -/
theorem jones_mem (j : ℕ) (hj : 1 ≤ j) : jones n j ∈ interval n (j - 1) (j + 1) := by
  rw [jones_of_pos hj]
  refine loc_mono ?_ (jonesAt_mem_loc (j - 1) j)
  intro a ha
  rw [Finset.mem_insert, Finset.mem_singleton] at ha
  rw [Finset.mem_Ico]
  omega

/-- Jones projections whose indices differ by at least two commute. -/
theorem jones_mul_comm (i j : ℕ) (hi : 1 ≤ i) (hij : i + 2 ≤ j) :
    jones n i * jones n j = jones n j * jones n i := by
  have h := interval_commute (n := n) (i - 1) (i + 1) (j - 1) (j + 1) (by omega)
    (jones_mem i hi) (jones_mem j (by omega))
  exact h

section

variable [NeZero n]

/-- Each Jones projection is a self-adjoint idempotent. -/
theorem isStarProjection_jones (j : ℕ) (hj : 1 ≤ j) : IsStarProjection (jones n j) := by
  rw [jones_of_pos hj]
  exact isStarProjection_jonesAt (by omega)

/-- The Temperley-Lieb relation `e j e (j + 1) e j = n⁻² e j`. -/
theorem jones_mul_jones_succ_mul_jones (j : ℕ) (hj : 1 ≤ j) :
    jones n j * jones n (j + 1) * jones n j = ((n : ℂ)⁻¹ ^ 2) • jones n j := by
  rw [jones_of_pos hj, jones_of_pos (by omega : 1 ≤ j + 1), Nat.add_sub_cancel,
    jonesAt_comm (j - 1) j]
  have hT : j ∈ ({j, j + 1} : Finset ℕ) := by simp
  have hb : j - 1 ∉ ({j, j + 1} : Finset ℕ) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [jonesAt_mul_mul_jonesAt hT hb (jonesAt_mem_loc j (j + 1)),
    cond_jonesAt' (by omega) (by simp), smul_mul_assoc, one_mul]

/-- The Temperley-Lieb relation `e (j + 1) e j e (j + 1) = n⁻² e (j + 1)`. -/
theorem jones_succ_mul_jones_mul_jones_succ (j : ℕ) (hj : 1 ≤ j) :
    jones n (j + 1) * jones n j * jones n (j + 1) = ((n : ℂ)⁻¹ ^ 2) • jones n (j + 1) := by
  rw [jones_of_pos hj, jones_of_pos (by omega : 1 ≤ j + 1), Nat.add_sub_cancel]
  have hT : j ∈ ({j - 1, j} : Finset ℕ) := by simp
  have hb : j + 1 ∉ ({j - 1, j} : Finset ℕ) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; omega
  have hne : j - 1 ≠ j := by omega
  rw [jonesAt_mul_mul_jonesAt hT hb (jonesAt_mem_loc (j - 1) j),
    cond_jonesAt hne (by simp), smul_mul_assoc, one_mul]

/-- The `j`-th Jones projection implements the conditional expectation of the algebra of
`[i, j)` onto the algebra of `[i, j - 1)`. -/
theorem jones_mul_mul_jones (i j : ℕ) (hij : i + 1 ≤ j) (x : TensorTower n)
    (hx : x ∈ interval n i j) :
    jones n j * x * jones n j = intervalCond i (j - 1) x * jones n j := by
  rw [jones_of_pos (by omega : 1 ≤ j)]
  have ha : j - 1 ∈ Finset.Ico i j := by rw [Finset.mem_Ico]; omega
  have hb : j ∉ Finset.Ico i j := by rw [Finset.mem_Ico]; omega
  have he : (Finset.Ico i j).erase (j - 1) = Finset.Ico i (j - 1) := by
    ext a
    rw [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ico]
    omega
  rw [jonesAt_mul_mul_jonesAt ha hb hx, he]
  rfl

/-- The `i`-th Jones projection implements the conditional expectation of the algebra of
`[i, j)` onto the algebra of `[i + 1, j)`. -/
theorem jones_mul_mul_jones' (i j : ℕ) (hi : 1 ≤ i) (hij : i + 1 ≤ j) (x : TensorTower n)
    (hx : x ∈ interval n i j) :
    jones n i * x * jones n i = intervalCond (i + 1) j x * jones n i := by
  rw [jones_of_pos hi, jonesAt_comm (i - 1) i]
  have ha : i ∈ Finset.Ico i j := by rw [Finset.mem_Ico]; omega
  have hb : i - 1 ∉ Finset.Ico i j := by rw [Finset.mem_Ico]; omega
  have he : (Finset.Ico i j).erase i = Finset.Ico (i + 1) j := by
    ext a
    rw [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ico]
    omega
  rw [jonesAt_mul_mul_jonesAt ha hb hx, he]
  rfl

/-- The Markov condition: the conditional expectation of the `j`-th Jones projection onto the
algebra of `[i, j)` is `n⁻²`. -/
theorem intervalCond_jones (i j : ℕ) (hij : i + 1 ≤ j) :
    intervalCond i j (jones n j) = ((n : ℂ)⁻¹ ^ 2) • 1 := by
  rw [jones_of_pos (by omega : 1 ≤ j)]
  exact cond_jonesAt (by omega) (by rw [Finset.mem_Ico]; omega)

/-- The Markov condition: the conditional expectation of the `j`-th Jones projection onto the
algebra of `[j, k)` is `n⁻²`. -/
theorem intervalCond_jones' (j k : ℕ) (hj : 1 ≤ j) (_hjk : j + 1 ≤ k) :
    intervalCond j k (jones n j) = ((n : ℂ)⁻¹ ^ 2) • 1 := by
  rw [jones_of_pos hj]
  exact cond_jonesAt' (by omega) (by rw [Finset.mem_Ico]; omega)

/-- The local algebra of the sites `T` is a copy of the matrices on `T`. -/
noncomputable def locEquiv (T : Finset ℕ) : Loc n T ≃ₗ[ℂ] loc n T :=
  LinearEquiv.ofBijective
    ((of (n := n) T).toAlgHom.toLinearMap.codRestrict (loc n T).toSubalgebra.toSubmodule
      (fun x => of_mem_loc x))
    ⟨fun x y h => of_injective T (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := mem_loc.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

/-- The dimension of the local algebra of `T` is `(n ^ |T|) ^ 2`. -/
theorem finrank_loc (T : Finset ℕ) : finrank ℂ (loc n T) = (n ^ T.card) ^ 2 := by
  rw [← (locEquiv (n := n) T).finrank_eq, finrank_matrix, finrank_self, mul_one, sq]
  simp

/-- The Markov condition on dimensions: the algebras of `[i, j)` and of `[i + 1, j + 1)` have
the same dimension. -/
theorem finrank_interval_succ (i j : ℕ) (_hij : i ≤ j) :
    finrank ℂ (interval n i j) = finrank ℂ (interval n (i + 1) (j + 1)) := by
  unfold interval
  rw [finrank_loc, finrank_loc, Nat.card_Ico, Nat.card_Ico, Nat.add_sub_add_right]

/-- The Markov condition on dimensions: the image of the algebra of `[i, j + 1)` under right
multiplication by the `j`-th Jones projection has the dimension of the algebra of `[i, j)`. -/
theorem finrank_interval_mul_jones (i j : ℕ) (hij : i + 1 ≤ j) :
    finrank ℂ ((interval n i (j + 1)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (jones n j))) = finrank ℂ (interval n i j) := by
  rw [jones_of_pos (by omega : 1 ≤ j)]
  have hne : j - 1 ≠ j := by omega
  have hb : j ∉ Finset.Ico i j := by rw [Finset.mem_Ico]; omega
  have he : (Finset.Ico i (j + 1)).erase j = Finset.Ico i j := by
    ext a
    rw [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ico]
    omega
  have hmap : (interval n i (j + 1)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (jonesAt (j - 1) j)) =
      (interval n i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (jonesAt (j - 1) j)) := by
    refine le_antisymm ?_ (Submodule.map_mono (interval_mono i j i (j + 1) le_rfl (by omega)))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := exists_mul_jonesAt_eq hne
      (by rw [Finset.mem_Ico]; omega : j - 1 ∈ Finset.Ico i (j + 1))
      (by rw [Finset.mem_Ico]; omega : j ∈ Finset.Ico i (j + 1)) hy
    rw [he] at hx
    exact ⟨x, hx, hxy.symm⟩
  rw [hmap, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ?_
  intro x y hxy
  have h0 : (x.1 - y.1) * jonesAt (j - 1) j = 0 := by
    have := hxy
    simp only [LinearMap.domRestrict_apply, LinearMap.mulRight_apply] at this
    rw [sub_mul, this, sub_self]
  exact Subtype.ext (sub_eq_zero.1
    (eq_zero_of_mul_jonesAt_eq_zero hne hb (sub_mem x.2 y.2) h0))

/-- The two-sided ideal of the algebra of `[i, j)` generated by the Jones projection `e (j - 1)`
is the whole algebra, as soon as the interval has at least two sites. -/
theorem span_interval_mul_jones_pred_mul (i j : ℕ) (hij : i + 2 ≤ j) :
    Submodule.span ℂ {z : TensorTower n | ∃ x ∈ interval n i j, ∃ y ∈ interval n i j,
      z = x * jones n (j - 1) * y} = (interval n i j).toSubalgebra.toSubmodule := by
  rw [jones_of_pos (by omega : 1 ≤ j - 1)]
  exact span_loc_mul_jonesAt_mul (n := n) (T := Finset.Ico i j) (a := j - 1 - 1) (b := j - 1)
    (by omega) (by rw [Finset.mem_Ico]; omega) (by rw [Finset.mem_Ico]; omega)

/-- The Markov property of the trace: `tr (e j * z) = n⁻² tr z` for `z` in the algebra of
`[i, j)`. -/
theorem tr_jones_mul (i j : ℕ) (hj : 1 ≤ j) {z : TensorTower n} (hz : z ∈ interval n i j) :
    tr (jones n j * z) = (n : ℂ)⁻¹ ^ 2 * tr z := by
  rw [jones_of_pos hj]
  exact tr_jonesAt_mul (by omega) (by rw [Finset.mem_Ico]; omega) hz

/-- The trace of a Jones projection is `n⁻²`. -/
theorem tr_jones (j : ℕ) (hj : 1 ≤ j) : tr (jones n j) = (n : ℂ)⁻¹ ^ 2 := by
  have h := tr_jones_mul (n := n) 0 j hj (one_mem _)
  rwa [mul_one, tr_one, mul_one] at h

end

end TensorTower
