import Canon.Lemmas.Subfactor.JonesTower

/-!
# The self-similar tower of a Cuntz family

Let `v 0, …, v (n - 1)` be elements of a complex star-algebra `B` that satisfy the Cuntz
relations: `star (v i) * v j` is `1` for `i = j` and `0` otherwise, and
`∑ i, v i * star (v i) = 1`. Every element `x` of `B` then has matrix entries
`star (v i) * x * v j` and is recovered from them (`Subfactor.SelfSimilar.eq_sum_entries`), so
that `B` is the algebra of `n × n` matrices over itself.

Let `T 0, T 1, …` be star-subalgebras of `B` such that `T 0` commutes with the `v i` and
`T (k + 1)` consists of the elements all of whose matrix entries lie in `T k`. Then
`T 0 ⊆ T 1 ⊆ ⋯` is the tower `N ⊆ M_n(N) ⊆ M_n(M_n(N)) ⊆ ⋯` over `N = T 0`, realised inside
the single algebra `B`. With the projections `Subfactor.SelfSimilar.jones v`, the first of
which is the projection onto the vector `∑ a, e_a ⊗ e_a` in the two innermost matrix factors,
and with a functional `tr` that is a faithful trace on `T 0` and is the average of its values
on the diagonal entries on the higher levels, this tower has the algebraic properties of the
iterated basic construction (`Subfactor.SelfSimilar.isAlgebraicJonesTower`). Such a functional
exists for every prescribed restriction to `T 0` (`Subfactor.SelfSimilar.exists_trace`).

The file only provides lemmas; it defines no notion of the library.
-/

namespace Subfactor

namespace SelfSimilar

section Entries

variable {B : Type*} [Ring B] [StarRing B] {n : ℕ} {v : Fin n → B}

/-! ### Matrix entries with respect to a Cuntz family -/

/-- An element is the sum of its matrix entries `star (v i) * x * v j`, put back in place. -/
theorem eq_sum_entries (hv₂ : ∑ i, v i * star (v i) = 1) (x : B) :
    x = ∑ i, ∑ j, v i * (star (v i) * x * v j) * star (v j) := by
  calc x = (∑ i, v i * star (v i)) * x * ∑ j, v j * star (v j) := by
        rw [hv₂, one_mul, mul_one]
    _ = ∑ i, ∑ j, v i * (star (v i) * x * v j) * star (v j) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mul_assoc]

/-- The matrix entries of a product. -/
theorem entry_mul (hv₂ : ∑ i, v i * star (v i) = 1) (x y : B) (i j : Fin n) :
    star (v i) * (x * y) * v j = ∑ l, star (v i) * x * v l * (star (v l) * y * v j) := by
  calc star (v i) * (x * y) * v j
      = star (v i) * (x * (∑ l, v l * star (v l)) * y) * v j := by rw [hv₂, mul_one]
    _ = ∑ l, star (v i) * x * v l * (star (v l) * y * v j) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- The matrix entries of `v a * s * star (v b)`. -/
theorem entry_single (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0) (a b i j : Fin n)
    (s : B) : star (v i) * (v a * s * star (v b)) * v j = if i = a ∧ b = j then s else 0 := by
  have h : star (v i) * (v a * s * star (v b)) * v j =
      star (v i) * v a * s * (star (v b) * v j) := by simp only [mul_assoc]
  rw [h, hv₁, hv₁]
  by_cases hia : i = a
  · by_cases hbj : b = j
    · rw [if_pos hia, if_pos hbj, if_pos ⟨hia, hbj⟩, one_mul, mul_one]
    · rw [if_neg hbj, if_neg (fun h : i = a ∧ b = j => hbj h.2), mul_zero]
  · rw [if_neg hia, if_neg (fun h : i = a ∧ b = j => hia h.1), zero_mul, zero_mul]

/-- The matrix entries of the adjoint. -/
theorem entry_star (x : B) (i j : Fin n) :
    star (v i) * star x * v j = star (star (v j) * x * v i) := by
  rw [star_mul, star_mul, star_star, mul_assoc]

/-- The matrix entries of a sum of elements `v a * s a b * star (v b)`. -/
theorem entry_sum_single (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (s : Fin n → Fin n → B) (i j : Fin n) :
    star (v i) * (∑ a, ∑ b, v a * s a b * star (v b)) * v j = s i j := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [entry_single hv₁, if_pos ⟨rfl, rfl⟩]
    · intro b _ hb
      rw [entry_single hv₁, if_neg (fun h : i = i ∧ b = j => hb h.2)]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro a _ ha
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [entry_single hv₁, if_neg (fun h : i = a ∧ b = j => ha h.1.symm)]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Two elements with the same matrix entries are equal. -/
theorem ext_entries (hv₂ : ∑ i, v i * star (v i) = 1) {x y : B}
    (h : ∀ i j, star (v i) * x * v j = star (v i) * y * v j) : x = y := by
  rw [eq_sum_entries hv₂ x, eq_sum_entries hv₂ y]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h i j]

/-! ### The diagonal embedding -/

/-- The diagonal embedding `x ↦ ∑ i, v i * x * star (v i)` of a Cuntz family. -/
def diag (v : Fin n → B) (x : B) : B := ∑ i, v i * x * star (v i)

/-- The diagonal embedding intertwines `v i`. -/
theorem diag_mul_v (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0) (x : B) (i : Fin n) :
    diag v x * v i = v i * x := by
  unfold diag
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [mul_assoc, hv₁, if_pos rfl, mul_one]
  · intro a _ ha
    rw [mul_assoc, hv₁, if_neg ha, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The diagonal embedding intertwines `star (v i)`. -/
theorem star_v_mul_diag (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0) (x : B)
    (i : Fin n) : star (v i) * diag v x = x * star (v i) := by
  unfold diag
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, hv₁, if_pos rfl, one_mul]
  · intro a _ ha
    rw [← mul_assoc, ← mul_assoc, hv₁, if_neg (Ne.symm ha), zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The matrix entries of a diagonal element. -/
theorem entry_diag (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0) (x : B)
    (i j : Fin n) : star (v i) * diag v x * v j = if i = j then x else 0 := by
  rw [star_v_mul_diag hv₁, mul_assoc, hv₁]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, mul_one]
  · rw [if_neg hij, if_neg hij, mul_zero]

/-- The diagonal embedding is multiplicative. -/
theorem diag_mul (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0) (x y : B) :
    diag v x * diag v y = diag v (x * y) := by
  have h : ∀ i, v i * x * star (v i) * diag v y = v i * (x * y) * star (v i) := fun i => by
    rw [mul_assoc, star_v_mul_diag hv₁]
    simp only [mul_assoc]
  calc diag v x * diag v y = ∑ i, v i * x * star (v i) * diag v y := Finset.sum_mul _ _ _
    _ = diag v (x * y) := Finset.sum_congr rfl fun i _ => h i

/-- The diagonal embedding commutes with the adjoint. -/
theorem star_diag (x : B) : star (diag v x) = diag v (star x) := by
  unfold diag
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_mul, star_star, mul_assoc]

end Entries

section Levels

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {n : ℕ}
  {v : Fin n → B} {T : ℕ → StarSubalgebra ℂ B}

/-! ### The levels -/

/-- Elements of the level `0` commute with `star (v i)`. -/
theorem star_v_mul_comm (hT0 : ∀ x ∈ T 0, ∀ i, x * v i = v i * x) {x : B} (hx : x ∈ T 0)
    (i : Fin n) : star (v i) * x = x * star (v i) := by
  have h := congrArg star (hT0 (star x) (star_mem hx) i)
  rw [star_mul, star_mul, star_star] at h
  exact h

/-- The matrix entries of an element of the level `0`. -/
theorem entry_of_mem_zero (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hT0 : ∀ x ∈ T 0, ∀ i, x * v i = v i * x) {x : B} (hx : x ∈ T 0) (i j : Fin n) :
    star (v i) * x * v j = if i = j then x else 0 := by
  rw [star_v_mul_comm hT0 hx, mul_assoc, hv₁]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, mul_one]
  · rw [if_neg hij, if_neg hij, mul_zero]

/-- The levels increase. -/
theorem level_le_succ (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hT0 : ∀ x ∈ T 0, ∀ i, x * v i = v i * x)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k) (k : ℕ) :
    T k ≤ T (k + 1) := by
  induction k with
  | zero =>
    intro x hx
    rw [hT]
    intro i j
    rw [entry_of_mem_zero hv₁ hT0 hx]
    split_ifs
    · exact hx
    · exact zero_mem _
  | succ k ih =>
    intro x hx
    rw [hT]
    intro i j
    exact ih ((hT k x).1 hx i j)

/-- The element `v a * s * star (v b)` lies one level above `s`. -/
theorem single_mem (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k) {k : ℕ} {s : B}
    (hs : s ∈ T k) (a b : Fin n) : v a * s * star (v b) ∈ T (k + 1) := by
  rw [hT]
  intro i j
  rw [entry_single hv₁]
  split_ifs
  · exact hs
  · exact zero_mem _

/-- The diagonal embedding raises the level by one. -/
theorem diag_mem (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k) {k : ℕ} {x : B}
    (hx : x ∈ T k) : diag v x ∈ T (k + 1) := by
  rw [hT]
  intro i j
  rw [entry_diag hv₁]
  split_ifs
  · exact hx
  · exact zero_mem _

/-! ### The Jones projections -/

/-- The sum of the elements `v a * v a`: the partial isometry with
`star (pair v) * pair v = n`. -/
def pair (v : Fin n → B) : B := ∑ a, v a * v a

omit [Algebra ℂ B] [StarModule ℂ B] in
/-- `star (v i) * pair v = v i`. -/
theorem star_v_mul_pair (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0) (i : Fin n) :
    star (v i) * pair v = v i := by
  unfold pair
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, hv₁, if_pos rfl, one_mul]
  · intro a _ ha
    rw [← mul_assoc, hv₁, if_neg (Ne.symm ha), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [Algebra ℂ B] [StarModule ℂ B] in
/-- `star (pair v) * v j = star (v j)`. -/
theorem star_pair_mul_v (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0) (j : Fin n) :
    star (pair v) * v j = star (v j) := by
  have h := congrArg star (star_v_mul_pair hv₁ j)
  rwa [star_mul, star_star] at h

/-- The Jones projections of the self-similar tower: `jones v 1` is the projection onto the
maximally entangled vector of the first two tensor factors, and `jones v (k + 2)` is the
diagonal copy of `jones v (k + 1)`. -/
noncomputable def jones (v : Fin n → B) : ℕ → B
  | 0 => 0
  | 1 => (n : ℂ)⁻¹ • (pair v * star (pair v))
  | (k + 2) => diag v (jones v (k + 1))

omit [StarModule ℂ B] in
/-- The matrix entries of the first Jones projection. -/
theorem entry_jones_one (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0) (i j : Fin n) :
    star (v i) * jones v 1 * v j = (n : ℂ)⁻¹ • (v i * star (v j)) := by
  show star (v i) * ((n : ℂ)⁻¹ • (pair v * star (pair v))) * v j = _
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, star_v_mul_pair hv₁, mul_assoc,
    star_pair_mul_v hv₁]

/-- The Jones projections are self-adjoint idempotents. -/
theorem isStarProjection_jones (hn : n ≠ 0)
    (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hv₂ : ∑ i, v i * star (v i) = 1) (k : ℕ) : IsStarProjection (jones v (k + 1)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  induction k with
  | zero =>
    refine ⟨ext_entries hv₂ fun i j => ?_, ext_entries hv₂ fun i j => ?_⟩
    · rw [entry_mul hv₂, entry_jones_one hv₁]
      have h : ∀ l, star (v i) * jones v 1 * v l * (star (v l) * jones v 1 * v j) =
          ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) • (v i * star (v j)) := fun l => by
        rw [entry_jones_one hv₁, entry_jones_one hv₁, smul_mul_smul_comm]
        congr 1
        rw [mul_assoc, ← mul_assoc (star (v l)), hv₁, if_pos rfl, one_mul]
      rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      field_simp
    · rw [entry_star, entry_jones_one hv₁, entry_jones_one hv₁, star_smul, star_mul, star_star]
      congr 1
      rw [star_inv₀, star_natCast]
  | succ k ih =>
    show IsStarProjection (diag v (jones v (k + 1)))
    exact ⟨by
      show diag v (jones v (k + 1)) * diag v (jones v (k + 1)) = diag v (jones v (k + 1))
      rw [diag_mul hv₁, ih.isIdempotentElem.eq], by
      show star (diag v (jones v (k + 1))) = diag v (jones v (k + 1))
      rw [star_diag, ih.isSelfAdjoint.star_eq]⟩

/-- The Jones projection `jones v (k + 1)` lies in the level `k + 2`. -/
theorem jones_mem (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k) (k : ℕ) :
    jones v (k + 1) ∈ T (k + 2) := by
  induction k with
  | zero =>
    rw [hT]
    intro i j
    rw [entry_jones_one hv₁]
    refine (T 1).smul_mem ?_ _
    have h := single_mem hv₁ hT (one_mem (T 0)) i j
    rwa [mul_one] at h
  | succ k ih => exact diag_mem hv₁ hT ih

/-! ### The trace -/

variable {tr : B →ₗ[ℂ] ℂ}

/-- The trace of a product through the matrix entries. -/
theorem tr_mul_eq (hv₂ : ∑ i, v i * star (v i) = 1)
    (hself : ∀ k, ∀ x ∈ T (k + 1), tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i)) {k : ℕ}
    {x y : B} (hxy : x * y ∈ T (k + 1)) :
    tr (x * y) = (n : ℂ)⁻¹ * ∑ i, ∑ l, tr (star (v i) * x * v l * (star (v l) * y * v i)) := by
  rw [hself k _ hxy]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_mul hv₂, map_sum]

/-- The functional is tracial on every level. -/
theorem tr_mul_comm (hv₂ : ∑ i, v i * star (v i) = 1)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k)
    (htr0 : ∀ x ∈ T 0, ∀ y ∈ T 0, tr (x * y) = tr (y * x))
    (hself : ∀ k, ∀ x ∈ T (k + 1), tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i)) :
    ∀ k, ∀ x ∈ T k, ∀ y ∈ T k, tr (x * y) = tr (y * x) := by
  intro k
  induction k with
  | zero => exact htr0
  | succ k ih =>
    intro x hx y hy
    rw [tr_mul_eq hv₂ hself (mul_mem hx hy), tr_mul_eq hv₂ hself (mul_mem hy hx),
      Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    exact ih _ ((hT k x).1 hx i l) _ ((hT k y).1 hy l i)

/-- The functional is strictly positive on every level. -/
theorem tr_star_mul_self_pos (hn : n ≠ 0) (hv₂ : ∑ i, v i * star (v i) = 1)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k)
    (hpos0 : ∀ x ∈ T 0, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)
    (hself : ∀ k, ∀ x ∈ T (k + 1), tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i)) :
    ∀ k, ∀ x ∈ T k, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r := by
  intro k
  induction k with
  | zero => exact hpos0
  | succ k ih =>
    intro x hx hx0
    have key : ∀ y : B, ∃ r : ℝ, y ∈ T k → 0 ≤ r ∧ tr (star y * y) = r ∧ (y ≠ 0 → 0 < r) := by
      intro y
      by_cases hy0 : y = 0
      · exact ⟨0, fun _ => ⟨le_rfl, by rw [hy0, mul_zero, map_zero, Complex.ofReal_zero],
          fun h => absurd hy0 h⟩⟩
      · by_cases hy : y ∈ T k
        · obtain ⟨r, hr, hr'⟩ := ih y hy hy0
          exact ⟨r, fun _ => ⟨hr.le, hr', fun _ => hr⟩⟩
        · exact ⟨0, fun h => absurd h hy⟩
    choose r hr using key
    have hmem : ∀ l i, star (v l) * x * v i ∈ T k := fun l i => (hT k x).1 hx l i
    obtain ⟨i₀, l₀, hne⟩ : ∃ i l, star (v l) * x * v i ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      apply hx0
      rw [eq_sum_entries hv₂ x]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i _ => ?_
      rw [hcon i l, mul_zero, zero_mul]
    refine ⟨(n : ℝ)⁻¹ * ∑ i, ∑ l, r (star (v l) * x * v i), ?_, ?_⟩
    · refine mul_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))) ?_
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun l _ => (hr _ (hmem l i)).1)
        ⟨i₀, Finset.mem_univ _, ?_⟩
      exact Finset.sum_pos' (fun l _ => (hr _ (hmem l i₀)).1)
        ⟨l₀, Finset.mem_univ _, (hr _ (hmem l₀ i₀)).2.2 hne⟩
    · rw [tr_mul_eq hv₂ hself (mul_mem (star_mem hx) hx)]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      rw [entry_star, (hr _ (hmem l i)).2.1]

/-- The trace of `v a * s * star (v b)`. -/
theorem tr_single (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k)
    (hself : ∀ k, ∀ x ∈ T (k + 1), tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i)) {k : ℕ}
    {s : B} (hs : s ∈ T k) (a b : Fin n) :
    tr (v a * s * star (v b)) = (n : ℂ)⁻¹ * if a = b then tr s else 0 := by
  rw [hself k _ (single_mem hv₁ hT hs a b)]
  congr 1
  by_cases hab : a = b
  · rw [if_pos hab, Finset.sum_eq_single a]
    · rw [entry_single hv₁, if_pos ⟨rfl, hab.symm⟩]
    · intro i _ hi
      rw [entry_single hv₁, if_neg (fun h : i = a ∧ b = i => hi h.1), map_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [entry_single hv₁, if_neg (fun h : i = a ∧ b = i => hab (h.1.symm.trans h.2.symm)),
      map_zero]

/-- The trace of the first Jones projection is `n⁻²`. -/
theorem tr_jones_one (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hv₂ : ∑ i, v i * star (v i) = 1)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k) (htr1 : tr 1 = 1)
    (hself : ∀ k, ∀ x ∈ T (k + 1), tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i)) :
    tr (jones v 1) = (n : ℂ)⁻¹ * (n : ℂ)⁻¹ := by
  rw [hself 1 _ (jones_mem hv₁ hT 0)]
  congr 1
  have h : ∀ i, tr (star (v i) * jones v 1 * v i) = (n : ℂ)⁻¹ * tr (v i * star (v i)) :=
    fun i => by rw [entry_jones_one hv₁, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, ← map_sum, hv₂, htr1, mul_one]

/-! ### The laws of the basic construction -/

/-- Elements of the level `0` commute with `pair v`. -/
theorem mul_pair_comm (hT0 : ∀ x ∈ T 0, ∀ i, x * v i = v i * x) {x : B} (hx : x ∈ T 0) :
    x * pair v = pair v * x := by
  unfold pair
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, hT0 x hx, mul_assoc, hT0 x hx, mul_assoc]

/-- **The Jones projection implements the conditional expectation.** -/
theorem exists_expectation (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hv₂ : ∑ i, v i * star (v i) = 1) (hT0 : ∀ x ∈ T 0, ∀ i, x * v i = v i * x)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k)
    (hself : ∀ k, ∀ x ∈ T (k + 1), tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i)) :
    ∀ k, ∀ x ∈ T (k + 1), ∃ y ∈ T k, (∀ z ∈ T k, tr (y * z) = tr (x * z)) ∧
      jones v (k + 1) * x * jones v (k + 1) = y * jones v (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hent : ∀ a b, star (v a) * x * v b ∈ T 0 := fun a b => (hT 0 x).1 hx a b
    have hs : ∑ a, star (v a) * x * v a ∈ T 0 := sum_mem fun a _ => hent a a
    refine ⟨(n : ℂ)⁻¹ • ∑ a, star (v a) * x * v a, (T 0).smul_mem hs _, fun z hz => ?_, ?_⟩
    · rw [smul_mul_assoc, map_smul, smul_eq_mul, Finset.sum_mul, map_sum,
        hself 0 _ (mul_mem hx (level_le_succ hv₁ hT0 hT 0 hz))]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc (star (v a)) (x * z), mul_assoc x z, hT0 z hz a]
      simp only [mul_assoc]
    · have h1 : star (pair v) * x * pair v = ∑ a, star (v a) * x * v a := by
        have h2 : ∀ a b, star (v a) * star (v a) * x * (v b * v b) =
            if a = b then star (v a) * x * v a else 0 := fun a b => by
          have h3 : star (v a) * star (v a) * x * (v b * v b) =
              star (v a) * (star (v a) * x * v b) * v b := by simp only [mul_assoc]
          rw [h3, entry_of_mem_zero hv₁ hT0 (hent a b)]
          by_cases hab : a = b
          · rw [if_pos hab, if_pos hab, hab]
          · rw [if_neg hab, if_neg hab]
        unfold pair
        rw [star_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single a]
        · rw [star_mul, h2, if_pos rfl]
        · intro b _ hb
          rw [star_mul, h2, if_neg (Ne.symm hb)]
        · intro h
          exact absurd (Finset.mem_univ a) h
      show (n : ℂ)⁻¹ • (pair v * star (pair v)) * x * ((n : ℂ)⁻¹ • (pair v * star (pair v))) =
        ((n : ℂ)⁻¹ • ∑ a, star (v a) * x * v a) * ((n : ℂ)⁻¹ • (pair v * star (pair v)))
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
      congr 2
      calc pair v * star (pair v) * x * (pair v * star (pair v))
          = pair v * (star (pair v) * x * pair v) * star (pair v) := by simp only [mul_assoc]
        _ = (∑ a, star (v a) * x * v a) * (pair v * star (pair v)) := by
            rw [h1, ← mul_pair_comm hT0 hs, mul_assoc]
  | succ k ih =>
    intro x hx
    have hent : ∀ i j, star (v i) * x * v j ∈ T (k + 1) := fun i j => (hT (k + 1) x).1 hx i j
    choose y hy using fun i j => ih _ (hent i j)
    have hY : ∑ i, ∑ j, v i * y i j * star (v j) ∈ T (k + 1) :=
      sum_mem fun i _ => sum_mem fun j _ => single_mem hv₁ hT (hy i j).1 i j
    refine ⟨∑ i, ∑ j, v i * y i j * star (v j), hY, fun z hz => ?_, ?_⟩
    · rw [tr_mul_eq hv₂ hself (mul_mem hY hz),
        tr_mul_eq hv₂ hself (mul_mem hx (level_le_succ hv₁ hT0 hT (k + 1) hz))]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      rw [entry_sum_single hv₁]
      exact (hy i l).2.1 _ ((hT k z).1 hz l i)
    · show diag v (jones v (k + 1)) * x * diag v (jones v (k + 1)) =
        (∑ i, ∑ j, v i * y i j * star (v j)) * diag v (jones v (k + 1))
      refine ext_entries hv₂ fun i j => ?_
      have h1 : star (v i) * (diag v (jones v (k + 1)) * x * diag v (jones v (k + 1))) * v j =
          jones v (k + 1) * (star (v i) * x * v j) * jones v (k + 1) := by
        calc star (v i) * (diag v (jones v (k + 1)) * x * diag v (jones v (k + 1))) * v j
            = star (v i) * diag v (jones v (k + 1)) * x * (diag v (jones v (k + 1)) * v j) := by
              simp only [mul_assoc]
          _ = jones v (k + 1) * (star (v i) * x * v j) * jones v (k + 1) := by
              rw [star_v_mul_diag hv₁, diag_mul_v hv₁]
              simp only [mul_assoc]
      have h2 : star (v i) * ((∑ i, ∑ j, v i * y i j * star (v j)) *
          diag v (jones v (k + 1))) * v j = y i j * jones v (k + 1) := by
        calc star (v i) * ((∑ i, ∑ j, v i * y i j * star (v j)) *
              diag v (jones v (k + 1))) * v j
            = star (v i) * (∑ i, ∑ j, v i * y i j * star (v j)) *
                (diag v (jones v (k + 1)) * v j) := by simp only [mul_assoc]
          _ = y i j * jones v (k + 1) := by
              rw [diag_mul_v hv₁, ← mul_assoc, entry_sum_single hv₁]
      rw [h1, h2, (hy i j).2.2]

/-- **The next level is spanned by the products `x * e * y`.** -/
theorem span_eq (hn : n ≠ 0) (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hv₂ : ∑ i, v i * star (v i) = 1) (hT0 : ∀ x ∈ T 0, ∀ i, x * v i = v i * x)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k) (k : ℕ) :
    Submodule.span ℂ {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * jones v (k + 1) * y} =
      (T (k + 2)).toSubalgebra.toSubmodule := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show x * jones v (k + 1) * y ∈ T (k + 2)
    exact mul_mem (mul_mem (level_le_succ hv₁ hT0 hT (k + 1) hx) (jones_mem hv₁ hT k))
      (level_le_succ hv₁ hT0 hT (k + 1) hy)
  · -- it is enough to treat the elements `v i * w * star (v j)` with `w` one level down
    have hred : ∀ k, (∀ i j, ∀ w ∈ T (k + 1), v i * w * star (v j) ∈ Submodule.span ℂ
        {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * jones v (k + 1) * y}) →
        ∀ z ∈ T (k + 2), z ∈ Submodule.span ℂ
          {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * jones v (k + 1) * y} := by
      intro k h z hz
      rw [eq_sum_entries hv₂ z]
      exact sum_mem fun i _ => sum_mem fun j _ => h i j _ ((hT (k + 1) z).1 hz i j)
    have key : ∀ k, ∀ z ∈ T (k + 2), z ∈ Submodule.span ℂ
        {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * jones v (k + 1) * y} := by
      intro k
      induction k with
      | zero =>
        refine hred 0 fun i j w hw => ?_
        rw [eq_sum_entries hv₂ w, Finset.mul_sum, Finset.sum_mul]
        refine sum_mem fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine sum_mem fun b _ => ?_
        have hs : star (v a) * w * v b ∈ T 0 := (hT 0 w).1 hw a b
        have h1 : v i * (v a * (star (v a) * w * v b) * star (v b)) * star (v j) =
            (n : ℂ) • (v i * (star (v a) * w * v b) * star (v a) * jones v 1 *
              (v b * 1 * star (v j))) := by
          have h2 : v i * (star (v a) * w * v b) * star (v a) * jones v 1 *
              (v b * 1 * star (v j)) =
              v i * (star (v a) * w * v b) * (star (v a) * jones v 1 * v b) * star (v j) := by
            simp only [mul_assoc, mul_one]
          rw [h2, entry_jones_one hv₁, mul_smul_comm, smul_mul_assoc, smul_smul,
            mul_inv_cancel₀ hn', one_smul]
          have h3 : (star (v a) * w * v b) * v a = v a * (star (v a) * w * v b) := hT0 _ hs a
          calc v i * (v a * (star (v a) * w * v b) * star (v b)) * star (v j)
              = v i * (v a * (star (v a) * w * v b)) * star (v b) * star (v j) := by
                simp only [mul_assoc]
            _ = v i * ((star (v a) * w * v b) * v a) * star (v b) * star (v j) := by rw [h3]
            _ = v i * (star (v a) * w * v b) * (v a * star (v b)) * star (v j) := by
                simp only [mul_assoc]
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨_, single_mem hv₁ hT hs i a, _, single_mem hv₁ hT (one_mem (T 0)) b j, rfl⟩)
      | succ k ih =>
        refine hred (k + 1) fun i j w hw => ?_
        have hle : Submodule.span ℂ
            {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * jones v (k + 1) * y} ≤
            (Submodule.span ℂ {z : B | ∃ x ∈ T (k + 2), ∃ y ∈ T (k + 2),
              z = x * jones v (k + 2) * y}).comap
              ((LinearMap.mulLeft ℂ (v i)).comp (LinearMap.mulRight ℂ (star (v j)))) := by
          rw [Submodule.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap]
          show v i * (x * jones v (k + 1) * y * star (v j)) ∈ _
          have l : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
          have h1 : v i * (x * jones v (k + 1) * y * star (v j)) =
              v i * x * star (v l) * jones v (k + 2) * (v l * y * star (v j)) := by
            have h2 : v i * x * star (v l) * jones v (k + 2) * (v l * y * star (v j)) =
                v i * x * (star (v l) * diag v (jones v (k + 1))) * v l * y * star (v j) := by
              show v i * x * star (v l) * diag v (jones v (k + 1)) * (v l * y * star (v j)) = _
              simp only [mul_assoc]
            rw [h2, star_v_mul_diag hv₁]
            have h3 : v i * x * (jones v (k + 1) * star (v l)) * v l * y * star (v j) =
                v i * x * jones v (k + 1) * (star (v l) * v l) * y * star (v j) := by
              simp only [mul_assoc]
            rw [h3, hv₁, if_pos rfl, mul_one]
            simp only [mul_assoc]
          rw [h1]
          exact Submodule.subset_span
            ⟨_, single_mem hv₁ hT hx i l, _, single_mem hv₁ hT hy l j, rfl⟩
        have h4 := hle (ih w hw)
        rw [Submodule.mem_comap] at h4
        have h5 : ((LinearMap.mulLeft ℂ (v i)).comp (LinearMap.mulRight ℂ (star (v j)))) w =
            v i * w * star (v j) := by
          show v i * (w * star (v j)) = _
          rw [mul_assoc]
        rwa [h5] at h4
    exact fun z hz => key k z hz

/-- **The Markov property.** -/
theorem markov (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hv₂ : ∑ i, v i * star (v i) = 1) (hT0 : ∀ x ∈ T 0, ∀ i, x * v i = v i * x)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k) (htr1 : tr 1 = 1)
    (hself : ∀ k, ∀ x ∈ T (k + 1), tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i)) :
    ∀ k, ∀ x ∈ T (k + 1), tr (x * jones v (k + 1)) = tr (jones v 1) * tr x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hent : ∀ a b, star (v a) * x * v b ∈ T 0 := fun a b => (hT 0 x).1 hx a b
    rw [tr_mul_eq hv₂ hself (mul_mem (level_le_succ hv₁ hT0 hT 1 hx) (jones_mem hv₁ hT 0)),
      tr_jones_one hv₁ hv₂ hT htr1 hself, hself 0 x hx, mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ l, tr (star (v i) * x * v l * (star (v l) * jones v 1 * v i)) =
        (n : ℂ)⁻¹ * ((n : ℂ)⁻¹ * if l = i then tr (star (v i) * x * v l) else 0) := fun l => by
      rw [entry_jones_one hv₁, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc,
        hT0 _ (hent i l) l, tr_single hv₁ hT hself (hent i l)]
    rw [Finset.sum_congr rfl fun l _ => h1 l, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  | succ k ih =>
    intro x hx
    have hent : ∀ i j, star (v i) * x * v j ∈ T (k + 1) := fun i j => (hT (k + 1) x).1 hx i j
    have hmem : x * jones v (k + 2) ∈ T (k + 2 + 1) :=
      mul_mem (level_le_succ hv₁ hT0 hT (k + 2) hx) (jones_mem hv₁ hT (k + 1))
    rw [hself (k + 2) _ hmem, hself (k + 1) x hx, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : star (v i) * (x * jones v (k + 2)) * v i =
        star (v i) * x * v i * jones v (k + 1) := by
      show star (v i) * (x * diag v (jones v (k + 1))) * v i = _
      rw [mul_assoc, mul_assoc x, diag_mul_v hv₁]
      simp only [mul_assoc]
    rw [h1, ih _ (hent i i)]

/-- **The self-similar tower has the algebraic properties of the iterated basic construction.**
Let `v` be a Cuntz family of `n ≥ 1` elements of a complex star-algebra (`star (v i) * v j` is
`1` for `i = j` and `0` otherwise, and `∑ i, v i * star (v i) = 1`), and let `T` be star
subalgebras such that `T 0` commutes with the `v i` and `T (k + 1)` consists of the elements all
of whose matrix entries `star (v i) * x * v j` lie in `T k`. Let `tr` be a functional that is
normalised, tracial and strictly positive on `T 0`, and is the average of its values on the
diagonal entries, `tr x = n⁻¹ ∑ i, tr (star (v i) * x * v i)`, on the higher levels. Then `T`,
the projections `jones v` and `tr` have the algebraic properties of a Jones tower. -/
theorem isAlgebraicJonesTower (hn : n ≠ 0)
    (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hv₂ : ∑ i, v i * star (v i) = 1) (hT0 : ∀ x ∈ T 0, ∀ i, x * v i = v i * x)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k) (htr1 : tr 1 = 1)
    (htr0 : ∀ x ∈ T 0, ∀ y ∈ T 0, tr (x * y) = tr (y * x))
    (hpos0 : ∀ x ∈ T 0, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)
    (hself : ∀ k, ∀ x ∈ T (k + 1), tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i)) :
    IsAlgebraicJonesTower T (jones v) tr :=
  ⟨level_le_succ hv₁ hT0 hT, htr1, tr_mul_comm hv₂ hT htr0 hself,
    tr_star_mul_self_pos hn hv₂ hT hpos0 hself, rfl, isStarProjection_jones hn hv₁ hv₂,
    exists_expectation hv₁ hv₂ hT0 hT hself, span_eq hn hv₁ hv₂ hT0 hT,
    markov hv₁ hv₂ hT0 hT htr1 hself⟩

/-! ### A self-similar functional -/

/-- The average of a functional over the diagonal matrix entries:
`x ↦ n⁻¹ ∑ i, φ (star (v i) * x * v i)`. -/
noncomputable def avg (v : Fin n → B) (φ : B →ₗ[ℂ] ℂ) : B →ₗ[ℂ] ℂ :=
  (n : ℂ)⁻¹ • ∑ i, φ.comp ((LinearMap.mulRight ℂ (v i)).comp (LinearMap.mulLeft ℂ (star (v i))))

omit [StarModule ℂ B] in
/-- The value of the averaged functional. -/
theorem avg_apply (φ : B →ₗ[ℂ] ℂ) (x : B) :
    avg v φ x = (n : ℂ)⁻¹ * ∑ i, φ (star (v i) * x * v i) := by
  unfold avg
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

/-- **A self-similar extension of a functional.** For a Cuntz family `v` and levels `T` as in
`isAlgebraicJonesTower`, every linear functional `φ₀` agrees on `T 0` with a linear functional
`tr` that is, on every higher level, the average of its values on the diagonal matrix entries. -/
theorem exists_trace (hn : n ≠ 0) (hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hT0 : ∀ x ∈ T 0, ∀ i, x * v i = v i * x)
    (hT : ∀ k x, x ∈ T (k + 1) ↔ ∀ i j, star (v i) * x * v j ∈ T k) (φ₀ : B →ₗ[ℂ] ℂ) :
    ∃ tr : B →ₗ[ℂ] ℂ, (∀ x ∈ T 0, tr x = φ₀ x) ∧
      ∀ k, ∀ x ∈ T (k + 1), tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  -- the iterated averages are eventually constant on every level
  have hφ : ∀ j, ∀ x ∈ T j, ∀ k, j ≤ k → (avg v)^[k] φ₀ x = (avg v)^[j] φ₀ x := by
    intro j
    induction j with
    | zero =>
      intro x hx k _
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', avg_apply]
        have h1 : ∀ i, (avg v)^[k] φ₀ (star (v i) * x * v i) = (avg v)^[0] φ₀ x := fun i => by
          rw [entry_of_mem_zero hv₁ hT0 hx, if_pos rfl, ih (Nat.zero_le k)]
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
    | succ j ih =>
      intro x hx k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', avg_apply, avg_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ => ih _ ((hT j x).1 hx i i) k (by omega)
  -- the germ at infinity of the sequence of averages, and a linear left inverse of the constants
  let Ψ : B →ₗ[ℂ] (Filter.atTop : Filter ℕ).Germ ℂ :=
    { toFun := fun x => ((fun k => (avg v)^[k] φ₀ x : ℕ → ℂ) : (Filter.atTop : Filter ℕ).Germ ℂ)
      map_add' := fun x y => by
        rw [← Filter.Germ.coe_add]
        congr 1
        funext k
        exact map_add _ x y
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← Filter.Germ.coe_smul]
        congr 1
        funext k
        exact map_smul _ c x }
  let C : ℂ →ₗ[ℂ] (Filter.atTop : Filter ℕ).Germ ℂ :=
    { toFun := fun c => ((fun _ => c : ℕ → ℂ) : (Filter.atTop : Filter ℕ).Germ ℂ)
      map_add' := fun c d => by
        rw [← Filter.Germ.coe_add]
        rfl
      map_smul' := fun c d => by
        rw [RingHom.id_apply, ← Filter.Germ.coe_smul]
        rfl }
  have hC : LinearMap.ker C = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h1 : ((fun _ => c : ℕ → ℂ) : (Filter.atTop : Filter ℕ).Germ ℂ) =
        ((fun _ => 0 : ℕ → ℂ) : (Filter.atTop : Filter ℕ).Germ ℂ) := hc
    rw [Filter.Germ.coe_eq] at h1
    obtain ⟨k, hk⟩ := h1.exists
    exact hk
  obtain ⟨ℓ, hℓ⟩ := C.exists_leftInverse_of_injective hC
  have hΨ : ∀ j, ∀ x ∈ T j, ℓ (Ψ x) = (avg v)^[j] φ₀ x := by
    intro j x hx
    have h1 : Ψ x = C ((avg v)^[j] φ₀ x) := by
      show ((fun k => (avg v)^[k] φ₀ x : ℕ → ℂ) : (Filter.atTop : Filter ℕ).Germ ℂ) =
        ((fun _ => (avg v)^[j] φ₀ x : ℕ → ℂ) : (Filter.atTop : Filter ℕ).Germ ℂ)
      rw [Filter.Germ.coe_eq]
      exact Filter.eventually_atTop.2 ⟨j, fun k hk => hφ j x hx k hk⟩
    rw [h1]
    exact LinearMap.congr_fun hℓ _
  refine ⟨ℓ.comp Ψ, fun x hx => hΨ 0 x hx, fun k x hx => ?_⟩
  show ℓ (Ψ x) = (n : ℂ)⁻¹ * ∑ i, ℓ (Ψ (star (v i) * x * v i))
  rw [hΨ (k + 1) x hx, Function.iterate_succ_apply', avg_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hΨ k _ ((hT k x).1 hx i i)).symm

end Levels

end SelfSimilar

end Subfactor
