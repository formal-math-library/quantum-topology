/-
The leading exponents of triangular monomials are pairwise distinct.
-/
import Canon.Lemmas.QuantumGroup.TypeAStraightening.Injectivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Independence of the top exponents

Two families of paths `P l r` and `Q l r`, `r ≤ l + 1`, with end points `r = l + 1`, are given by
their partial exponents.  Suppose that there are coordinates that read off, on `P l' r`, whether
`l' = l` and `s ≤ r`, and whose values on the `Q j r` do not depend on `r` and vanish for
`s = 0`; likewise with the two families interchanged.  Then the top exponents of the intervals
and the end points are linearly independent.
-/

namespace QuantumGroup.TypeAStraightening

/-- A coordinate of the partial exponents of `P`, evaluated on the top exponent of an interval. -/
theorem map_topExponent_indicator {Λ : Type*} [AddCommGroup Λ] {P : ℕ → ℤ → Λ} (f : Λ →+ ℤ)
    {l s n : ℕ} (hf : ∀ l' r, l' < n → r ≤ l' + 1 →
      f (P l' (r : ℕ)) = if l' = l ∧ s ≤ r then 1 else 0) (i d : ℕ) (hn : i + d < n) :
    f (topExponent P i d) = if i ≤ l ∧ l ≤ i + d ∧ s ≤ i then 1 else 0 := by
  induction d with
  | zero =>
    rw [topExponent, hf i i hn (by omega)]
    split_ifs <;> omega
  | succ d ih =>
    rw [topExponent, map_add, ih (by omega), hf (i + d + 1) i hn (by omega)]
    split_ifs <;> omega

/-- A coordinate that is constant along each path, evaluated on the top exponent of an interval. -/
theorem map_topExponent_const {Λ : Type*} [AddCommGroup Λ] {P : ℕ → ℤ → Λ} (f : Λ →+ ℤ)
    {c : ℕ → ℤ} {n : ℕ} (hf : ∀ l' r, l' < n → r ≤ l' + 1 → f (P l' (r : ℕ)) = c l') (i d : ℕ)
    (hn : i + d < n) : f (topExponent P i d) = ∑ e ∈ Finset.range (d + 1), c (i + e) := by
  induction d with
  | zero => simp [topExponent, hf i i hn (by omega)]
  | succ d ih =>
    rw [topExponent, map_add, ih (by omega), hf (i + d + 1) i hn (by omega),
      Finset.sum_range_succ _ (d + 1), add_assoc i d 1]

/-- The intervals listed are exactly those inside `[0, n)` whose left end is at least `n - m`. -/
theorem mem_rootIndices {n m : ℕ} (hm : m ≤ n) {p : ℕ × ℕ} :
    p ∈ rootIndices n m ↔ n - m ≤ p.1 ∧ p.1 + p.2 < n := by
  induction m with
  | zero =>
    simp only [rootIndices, List.not_mem_nil, false_iff]
    omega
  | succ m ih =>
    obtain ⟨i, d⟩ := p
    simp only [rootIndices, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq,
      ih (by omega)]
    constructor
    · rintro (⟨d', hd, h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rintro ⟨h1, h2⟩
      by_cases h : n - m ≤ i
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl ⟨d, by omega, by omega, rfl⟩

/-- No interval is listed twice. -/
theorem nodup_rootIndices {n m : ℕ} (hm : m ≤ n) : (rootIndices n m).Nodup := by
  induction m with
  | zero => simp [rootIndices]
  | succ m ih =>
    refine List.Nodup.append (List.Nodup.map (fun a b h => (Prod.ext_iff.1 h).2)
      List.nodup_range) (ih (by omega)) ?_
    intro p hp hp'
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hp
    have := ((mem_rootIndices (by omega)).1 hp').1
    simp only at this
    omega

/-- A sum over the listed intervals is a double sum over left ends and lengths. -/
theorem sum_rootIndices {M : Type*} [AddCommMonoid M] {n : ℕ} (f : ℕ × ℕ → M) :
    ∑ p : Fin (rootIndices n n).length, f (rootIndices n n)[p] =
      ∑ i ∈ Finset.range n, ∑ d ∈ Finset.range (n - i), f (i, d) := by
  rw [← List.sum_ofFn]
  have h : (List.ofFn fun p : Fin (rootIndices n n).length => f (rootIndices n n)[p]) =
      (rootIndices n n).map f := List.ext_getElem (by simp) (by simp)
  rw [h, ← List.sum_toFinset _ (nodup_rootIndices le_rfl), Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1, p.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [List.mem_toFinset, mem_rootIndices le_rfl] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    rw [List.mem_toFinset, mem_rootIndices le_rfl]
    omega
  all_goals simp

/-- Coordinates that read off the family `P` and see each path of the family `Q` as a whole. -/
structure HasPathCoordinates {Λ : Type*} [AddCommGroup Λ] (P Q : ℕ → ℤ → Λ) (n : ℕ) where
  /-- The coordinate attached to the path `l` and the index `s`. -/
  coord : ℕ → ℕ → Λ →+ ℤ
  /-- The common value of the coordinate `(l, s)` on the partial exponents of the path `j`. -/
  value : ℕ → ℕ → ℕ → ℤ
  /-- On the partial exponents of `P` the coordinates are indicators. -/
  apply_left : ∀ l s, l < n → s ≤ l + 1 → ∀ l' r, l' < n → r ≤ l' + 1 →
    coord l s (P l' (r : ℕ)) = if l' = l ∧ s ≤ r then 1 else 0
  /-- On the partial exponents of `Q` the coordinates are constant along each path. -/
  apply_right : ∀ l s, l < n → s ≤ l + 1 → ∀ j r, j < n → r ≤ j + 1 →
    coord l s (Q j (r : ℕ)) = value l s j
  /-- The coordinates of index `0` do not see the other family. -/
  value_zero : ∀ l j, l < n → j < n → value l 0 j = 0

variable {Λ : Type*} [AddCommGroup Λ]

/-- The combination of top exponents with coefficients `a` and of end points with coefficients
`u`. -/
noncomputable def pathCombination (P : ℕ → ℤ → Λ) (n : ℕ) (a : ℕ → ℕ → ℤ) (u : ℕ → ℤ) : Λ :=
  (∑ i ∈ Finset.range n, ∑ d ∈ Finset.range (n - i), a i d • topExponent P i d) +
    ∑ l ∈ Finset.range n, u l • P l ((l + 1 : ℕ) : ℤ)

/-- The total coefficient of the partial exponents of the path `l` of index at least `s`. -/
noncomputable def pathWeight (n : ℕ) (a : ℕ → ℕ → ℤ) (u : ℕ → ℤ) (l s : ℕ) : ℤ :=
  (∑ i ∈ Finset.range n, ∑ d ∈ Finset.range (n - i),
    if i ≤ l ∧ l ≤ i + d ∧ s ≤ i then a i d else 0) + u l

/-- An indicator coordinate of a combination is the total coefficient. -/
theorem map_pathCombination_indicator {P : ℕ → ℤ → Λ} {n : ℕ} (f : Λ →+ ℤ) {l s : ℕ} (hl : l < n)
    (hs : s ≤ l + 1) (hf : ∀ l' r, l' < n → r ≤ l' + 1 →
      f (P l' (r : ℕ)) = if l' = l ∧ s ≤ r then 1 else 0) (a : ℕ → ℕ → ℤ) (u : ℕ → ℤ) :
    f (pathCombination P n a u) = pathWeight n a u l s := by
  simp only [pathCombination, pathWeight, map_add, map_sum, map_zsmul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_range] at hd
    rw [map_topExponent_indicator f hf i d (by omega)]
    simp
  · rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.2 hl)]
    · rw [hf l (l + 1) hl le_rfl, if_pos ⟨rfl, hs⟩, smul_eq_mul, mul_one]
    · intro l' hl' hne
      rw [hf l' (l' + 1) (Finset.mem_range.1 hl') le_rfl, if_neg (fun h => hne h.1), smul_zero]

/-- A coordinate constant along the paths sees only the total coefficient of each path. -/
theorem map_pathCombination_const {P : ℕ → ℤ → Λ} {n : ℕ} (f : Λ →+ ℤ) {c : ℕ → ℤ}
    (hf : ∀ l' r, l' < n → r ≤ l' + 1 → f (P l' (r : ℕ)) = c l') (a : ℕ → ℕ → ℤ) (u : ℕ → ℤ) :
    f (pathCombination P n a u) = ∑ l ∈ Finset.range n, pathWeight n a u l 0 * c l := by
  simp only [pathCombination, pathWeight, map_add, map_sum, map_zsmul, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_range] at hd
    rw [map_topExponent_const f hf i d (by omega), smul_eq_mul, Finset.mul_sum]
    simp only [zero_le, and_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hset : (Finset.range n).filter (fun l => i ≤ l ∧ l ≤ i + d) =
        Finset.Ico i (i + d + 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sum_range, show i + d + 1 - i = d + 1 by omega]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [hf l (l + 1) (Finset.mem_range.1 hl) le_rfl, smul_eq_mul]

/-- Vanishing total coefficients force all coefficients to vanish. -/
theorem eq_zero_of_pathWeight {n : ℕ} {a : ℕ → ℕ → ℤ} {u : ℕ → ℤ}
    (h : ∀ l s, l < n → s ≤ l + 1 → pathWeight n a u l s = 0) :
    (∀ i d, i + d < n → a i d = 0) ∧ ∀ l < n, u l = 0 := by
  have hu : ∀ l < n, u l = 0 := by
    intro l hl
    have := h l (l + 1) hl le_rfl
    rwa [pathWeight, Finset.sum_eq_zero, zero_add] at this
    intro i _
    refine Finset.sum_eq_zero fun d _ => if_neg ?_
    omega
  refine ⟨fun i d hd => ?_, hu⟩
  -- the sum of the coefficients with left end `i` and right end at least `l` vanishes
  have hrow : ∀ l, i ≤ l → l < n →
      (∑ e ∈ Finset.range (n - i), if l ≤ i + e then a i e else 0) = 0 := by
    intro l hil hl
    have h1 := h l i hl (by omega)
    have h2 := h l (i + 1) hl (by omega)
    simp only [pathWeight, hu l hl, add_zero] at h1 h2
    have key : ∀ i' ∈ Finset.range n, i' ≠ i →
        ((∑ e ∈ Finset.range (n - i'), if i' ≤ l ∧ l ≤ i' + e ∧ i ≤ i' then a i' e else 0) -
          ∑ e ∈ Finset.range (n - i'), if i' ≤ l ∧ l ≤ i' + e ∧ i + 1 ≤ i' then a i' e else 0) =
          0 := by
      intro i' _ hne
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun e _ => if_congr ?_ rfl rfl
      omega
    have hsub := sub_eq_zero.2 (h1.trans h2.symm)
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega)) key] at hsub
    rw [Finset.sum_eq_zero (f := fun e => if i ≤ l ∧ l ≤ i + e ∧ i + 1 ≤ i then a i e else 0)
      fun e _ => if_neg (by omega), sub_zero] at hsub
    exact (Finset.sum_congr rfl fun e _ => if_congr (by omega) rfl rfl).trans hsub
  have hlast : ∀ m e, n - (i + e) = m → i + e < n → a i e = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro e hm he
      have := hrow (i + e) (by omega) he
      rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.2 (by omega))] at this
      · simpa using this
      · intro e' he' hne
        rw [Finset.mem_range] at he'
        split_ifs with hle
        · exact ih (n - (i + e')) (by omega) e' rfl (by omega)
        · rfl
  exact hlast _ d rfl hd

/-- **Independence of the top exponents.**  A vanishing combination of top exponents and end
points of both families has vanishing coefficients. -/
theorem HasPathCoordinates.eq_zero {P Q : ℕ → ℤ → Λ} {n : ℕ} (hP : HasPathCoordinates P Q n)
    (hQ : HasPathCoordinates Q P n) {a b : ℕ → ℕ → ℤ} {u v : ℕ → ℤ}
    (h : pathCombination P n a u + pathCombination Q n b v = 0) :
    (∀ i d, i + d < n → a i d = 0 ∧ b i d = 0) ∧ ∀ l < n, u l = 0 ∧ v l = 0 := by
  have left : ∀ {P Q : ℕ → ℤ → Λ} (hP : HasPathCoordinates P Q n) {a b u v},
      pathCombination P n a u + pathCombination Q n b v = 0 → ∀ l s, l < n → s ≤ l + 1 →
      pathWeight n a u l s + ∑ j ∈ Finset.range n, pathWeight n b v j 0 * hP.value l s j = 0 := by
    intro P Q hP a b u v h l s hl hs
    have := congrArg (hP.coord l s) h
    rwa [map_add, map_zero, map_pathCombination_indicator _ hl hs (hP.apply_left l s hl hs),
      map_pathCombination_const _ (hP.apply_right l s hl hs)] at this
  have zeroLevel : ∀ {P Q : ℕ → ℤ → Λ} (hP : HasPathCoordinates P Q n) {a b u v},
      pathCombination P n a u + pathCombination Q n b v = 0 → ∀ l < n,
      pathWeight n a u l 0 = 0 := by
    intro P Q hP a b u v h l hl
    have := left hP h l 0 hl (Nat.zero_le _)
    rwa [Finset.sum_eq_zero, add_zero] at this
    intro j hj
    rw [hP.value_zero l j hl (Finset.mem_range.1 hj), mul_zero]
  have h' : pathCombination Q n b v + pathCombination P n a u = 0 := by rw [add_comm]; exact h
  have hb0 := zeroLevel hQ h'
  have ha0 := zeroLevel hP h
  have ha : ∀ l s, l < n → s ≤ l + 1 → pathWeight n a u l s = 0 := by
    intro l s hl hs
    have := left hP h l s hl hs
    rwa [Finset.sum_eq_zero, add_zero] at this
    intro j hj
    rw [hb0 j (Finset.mem_range.1 hj), zero_mul]
  have hb : ∀ l s, l < n → s ≤ l + 1 → pathWeight n b v l s = 0 := by
    intro l s hl hs
    have := left hQ h' l s hl hs
    rwa [Finset.sum_eq_zero, add_zero] at this
    intro j hj
    rw [ha0 j (Finset.mem_range.1 hj), zero_mul]
  obtain ⟨ha, hu⟩ := eq_zero_of_pathWeight ha
  obtain ⟨hb, hv⟩ := eq_zero_of_pathWeight hb
  exact ⟨fun i d hd => ⟨ha i d hd, hb i d hd⟩, fun l hl => ⟨hu l hl, hv l hl⟩⟩

end QuantumGroup.TypeAStraightening
