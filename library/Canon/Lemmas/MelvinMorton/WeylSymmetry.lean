/-
The Weyl symmetry of the Verma-type state sum of a braid word.

Lemma-level file: no notion of the library is defined here.  At `t = Q ^ N` the labellings
with all labels at least `N` span a copy of the state sum at `t = Q ^ (-N)`
(`amp_shiftN_mul_linkGauge`, a gauge transformation), and the partial trace of a word whose
closure is a knot does not depend on the label of the open strand
(`X_pow_dvd_traceAt_sub_stateSum`).  Hence over `ℤ⟦X⟧`, at `Q = 1 + X`, the normalised state
sum at `t = Q ^ (-N)` converges to the normalised state sum at `t = Q ^ N`, the coloured Jones
polynomial (`exists_coeff_normalisedStateSum_inv_eq`).
-/
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.MelvinMorton.Intertwiner
import Canon.Lemmas.MelvinMorton.WeightShift
import Canon.MelvinMorton.IntegralExpansion
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

namespace MelvinMorton

open Finset

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Gauge invariance of amplitudes, for weight functions that are related at the crossings of
the word only. -/
theorem ampOf_mul_gauge_of_mem {W W' : Crossing (Fin m) → (Fin m → ℕ) → ℕ → R}
    {G : (Fin m → ℕ) → R} {κ : Bool → R} (w : List (Crossing (Fin m)))
    (h : ∀ c ∈ w, ∀ (s : Fin m → ℕ) (n : ℕ), n ≤ c.bound s →
      W' c s n * G s = κ c.pos * (W c s n * G (c.move s n)))
    (s s' : Fin m → ℕ) :
    ampOf W' w s s' * G s = (w.map fun c => κ c.pos).prod * (ampOf W w s s' * G s') := by
  induction w generalizing s with
  | nil =>
    simp only [ampOf, List.map_nil, List.prod_nil, one_mul]
    split_ifs with hs
    · rw [hs]
    · simp
  | cons c w ih =>
    simp only [ampOf, List.map_cons, List.prod_cons]
    rw [sum_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn' : n ≤ c.bound s := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have ih' := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) (c.move s n)
    have hc := h c List.mem_cons_self s n hn'
    calc W' c s n * ampOf W' w (c.move s n) s' * G s
        = (W' c s n * G s) * ampOf W' w (c.move s n) s' := by ring
      _ = κ c.pos * W c s n * (ampOf W' w (c.move s n) s' * G (c.move s n)) := by
          rw [hc]
          ring
      _ = κ c.pos * (w.map fun c => κ c.pos).prod *
            (W c s n * ampOf W w (c.move s n) s' * G s') := by
          rw [ih']
          ring

/-- The labelling with all labels raised by `N`. -/
def shiftN (N : ℕ) (s : Fin m → ℕ) : Fin m → ℕ := fun i => s i + N

/-- Raising all labels by `N` is injective. -/
theorem shiftN_injective (N : ℕ) : Function.Injective (shiftN N : (Fin m → ℕ) → Fin m → ℕ) := by
  intro s s' h
  funext i
  have := congrFun h i
  simp only [shiftN] at this
  omega

/-- A crossing acts in the same way on the labellings raised by `N`. -/
theorem move_shiftN (c : Crossing (Fin m)) (N : ℕ) (s : Fin m → ℕ) (n : ℕ)
    (hn : n ≤ c.bound s) : c.move (shiftN N s) n = shiftN N (c.move s n) := by
  funext j
  cases hpos : c.pos
  · simp only [Crossing.bound, hpos, Bool.false_eq_true, if_false] at hn
    simp only [Crossing.move, hpos, Bool.false_eq_true, if_false]
    by_cases hjr : j = c.right
    · subst hjr
      simp only [shiftN, Function.update_self]
      omega
    · by_cases hjl : j = c.left
      · subst hjl
        simp only [shiftN, Function.update_of_ne hjr, Function.update_self]
        omega
      · simp only [shiftN, Function.update_of_ne hjr, Function.update_of_ne hjl]
  · simp only [Crossing.bound, hpos, if_true] at hn
    simp only [Crossing.move, hpos, if_true]
    by_cases hjr : j = c.right
    · subst hjr
      simp only [shiftN, Function.update_self]
      omega
    · by_cases hjl : j = c.left
      · subst hjl
        simp only [shiftN, Function.update_of_ne hjr, Function.update_self]
        omega
      · simp only [shiftN, Function.update_of_ne hjr, Function.update_of_ne hjl]

/-- At `t = Q ^ N` the amplitudes between labellings raised by `N` are the amplitudes for
the weights of the raised labellings: no unit can leave a label below `N`. -/
theorem amp_shiftN (Q : Rˣ) (N : ℕ) (w : List (Crossing (Fin m))) (s s' : Fin m → ℕ) :
    amp (Q ^ N) Q w (shiftN N s) (shiftN N s') =
      ampOf (fun c s n => c.weight (Q ^ N) Q (shiftN N s) n) w s s' := by
  induction w generalizing s with
  | nil =>
    simp only [amp_nil, ampOf]
    by_cases h : s = s'
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun h' => h (shiftN_injective N h'))]
  | cons c w ih =>
    rw [amp_cons, ampOf]
    have hb : c.bound s + 1 ≤ c.bound (shiftN N s) + 1 := by
      unfold Crossing.bound shiftN
      split_ifs <;> omega
    rw [← sum_subset (range_mono hb)]
    · refine sum_congr rfl fun n hn => ?_
      have hn' : n ≤ c.bound s := Nat.lt_succ_iff.mp (mem_range.mp hn)
      rw [move_shiftN c N s n hn', ih]
    · intro n hmem hn
      have hn' : c.bound s < n := by
        simpa using hn
      have hn'' : n ≤ c.bound (shiftN N s) := Nat.lt_succ_iff.mp (mem_range.mp hmem)
      have h0 : c.weight (Q ^ N) Q (shiftN N s) n = 0 := by
        cases hpos : c.pos
        · refine Crossing.weight_eq_zero_of_neg Q N c hpos _ n ?_ ?_
          · simp [shiftN]
          · simp only [Crossing.bound, hpos, Bool.false_eq_true, if_false, shiftN] at hn' hn''
            simp only [shiftN]
            omega
        · refine Crossing.weight_eq_zero_of_pos Q N c hpos _ n ?_ ?_
          · simp [shiftN]
          · simp only [Crossing.bound, hpos, if_true, shiftN] at hn' hn''
            simp only [shiftN]
            omega
      rw [h0, zero_mul]

/-- At `t = Q ^ N`, for a word whose permutation is a single cycle, the partial trace at the
label `N` of the base position only involves the labellings with all other labels at least
`N`; it is a sum over a smaller box of the diagonal amplitudes of the raised labellings. -/
theorem traceAt_eq_sum_shiftN (Q : Rˣ) (N M : ℕ) (hNM : N ≤ M) (w : List (Crossing (Fin m)))
    (hcyc : (wordPerm w).IsCycleOn (Set.univ : Set (Fin m))) (o : Fin m) :
    traceAt (Q ^ N) Q w o N M =
      ∑ s ∈ box o (M - N), (Q : R) ^ (∑ i, s i + N * (m - 1)) *
        amp (Q ^ N) Q w (shiftN N s) (shiftN N s) := by
  unfold traceAt
  have hvan : ∀ s ∈ box o M,
      (Q : R) ^ (∑ i, s i) *
        amp (Q ^ N) Q w (Function.update s o N) (Function.update s o N) ≠ 0 →
      ∀ i, i ≠ o → N ≤ s i := by
    intro s _ hne i hio
    have hamp : amp (Q ^ N) Q w (Function.update s o N) (Function.update s o N) ≠ 0 := by
      intro h0
      exact hne (by rw [h0, mul_zero])
    have key : ∀ k : ℕ, N ≤ Function.update s o N ((wordPerm w ^ k) o) := by
      intro k
      induction k with
      | zero => rw [pow_zero, Equiv.Perm.one_apply, Function.update_self]
      | succ k ih =>
        have := le_of_amp_ne_zero Q N w _ _ hamp _ ih
        rwa [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨k, hk⟩ := (hcyc.2 (Set.mem_univ o) (Set.mem_univ i)).exists_nat_pow_eq
    have := key k
    rwa [hk, Function.update_of_ne hio] at this
  rw [← sum_filter_of_ne hvan]
  refine sum_nbij' (fun s j => s j - N) (fun s j => if j = o then 0 else s j + N) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range] at hs ⊢
    refine ⟨fun j => ?_, ?_⟩
    · have := hs.1.1 j
      omega
    · rw [hs.1.2, Nat.zero_sub]
  · intro s hs
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range] at hs ⊢
    refine ⟨⟨fun j => ?_, ?_⟩, fun i hio => ?_⟩
    · have := hs.1 j
      split_ifs <;> omega
    · simp
    · rw [if_neg hio]
      omega
  · intro s hs
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range] at hs
    funext j
    by_cases hj : j = o
    · rw [if_pos hj, hj, hs.1.2]
    · rw [if_neg hj]
      have := hs.2 j hj
      dsimp only
      omega
  · intro s hs
    simp only [box, mem_filter, Fintype.mem_piFinset, mem_range] at hs
    funext j
    by_cases hj : j = o
    · simp only [if_pos hj]
      rw [hj, hs.2, Nat.zero_sub]
    · simp only [if_neg hj]
      omega
  · intro s hs
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range] at hs
    have hsum : ∑ i, s i = ∑ i, (s i - N) + N * (m - 1) := by
      have h1 : ∀ i ∈ (univ : Finset (Fin m)), s i = (s i - N) + if i = o then 0 else N := by
        intro i _
        by_cases hi : i = o
        · rw [if_pos hi, hi, hs.1.2, Nat.zero_sub]
        · rw [if_neg hi]
          have := hs.2 i hi
          omega
      have h2 : ∑ i : Fin m, (if i = o then 0 else N) = N * (m - 1) := by
        rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, filter_ne',
          card_erase_of_mem (mem_univ o), card_univ, Fintype.card_fin, mul_comm]
      rw [sum_congr rfl h1, sum_add_distrib, h2]
    have hupd : Function.update s o N = shiftN N fun j => s j - N := by
      funext j
      by_cases hj : j = o
      · subst hj
        simp only [Function.update_self, shiftN]
        omega
      · simp only [Function.update_of_ne hj, shiftN]
        have := hs.2 j hj
        omega
    rw [hsum, hupd]

/-- A product over all positions, split at two positions. -/
theorem prod_eq_mul_mul_prod_sdiff {p q : Fin m} (hpq : p ≠ q) (f : Fin m → R) :
    ∏ i, f i = f p * f q * ∏ i ∈ univ \ ({p, q} : Finset (Fin m)), f i := by
  rw [← prod_sdiff (subset_univ ({p, q} : Finset (Fin m))), prod_pair hpq, mul_comm]

/-- An integer sum over all positions, split at two positions. -/
theorem sum_int_eq_add_add_sum_sdiff {p q : Fin m} (hpq : p ≠ q) (f : Fin m → ℤ) :
    ∑ i, f i = f p + f q + ∑ i ∈ univ \ ({p, q} : Finset (Fin m)), f i := by
  rw [← sum_sdiff (subset_univ ({p, q} : Finset (Fin m))), sum_pair hpq, add_comm]

/-- The gauge potential that relates the amplitudes at `t = Q ^ N` of the labellings raised by
`N` to the amplitudes at `t = Q ^ (-N)`. -/
def linkGauge (Q : Rˣ) (N : ℕ) (s : Fin m → ℕ) : R :=
  ((Q ^ (-(N : ℤ) * ∑ j : Fin m, (j.val : ℤ) * (s j : ℤ)) : Rˣ) : R) *
    ∏ i, gammaProd (Q : R) N (s i)

/-- The gauge potential of a labelling changed at two positions. -/
theorem linkGauge_set2 (Q : Rˣ) (N : ℕ) {p q : Fin m} (hpq : p ≠ q) (s : Fin m → ℕ) (a b : ℕ) :
    linkGauge Q N (set2 s p q a b) =
      ((Q ^ (-(N : ℤ) * ((p.val : ℤ) * a + (q.val : ℤ) * b +
          ∑ j ∈ univ \ ({p, q} : Finset (Fin m)), (j.val : ℤ) * (s j : ℤ))) : Rˣ) : R) *
        (gammaProd (Q : R) N a * gammaProd (Q : R) N b *
          ∏ i ∈ univ \ ({p, q} : Finset (Fin m)), gammaProd (Q : R) N (s i)) := by
  unfold linkGauge
  rw [sum_int_eq_add_add_sum_sdiff hpq, prod_eq_mul_mul_prod_sdiff hpq, set2_left hpq, set2_right]
  have h1 : ∑ j ∈ univ \ ({p, q} : Finset (Fin m)), (j.val : ℤ) * (set2 s p q a b j : ℤ) =
      ∑ j ∈ univ \ ({p, q} : Finset (Fin m)), (j.val : ℤ) * (s j : ℤ) := by
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hj
    rw [set2_of_ne hj.1 hj.2]
  have h2 : ∏ i ∈ univ \ ({p, q} : Finset (Fin m)), gammaProd (Q : R) N (set2 s p q a b i) =
      ∏ i ∈ univ \ ({p, q} : Finset (Fin m)), gammaProd (Q : R) N (s i) := by
    refine prod_congr rfl fun j hj => ?_
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hj
    rw [set2_of_ne hj.1 hj.2]
  rw [h1, h2]

/-- An auxiliary computation with a family `U` of powers. -/
theorem gauge_aux (U : ℤ → R) (hU : ∀ a b, U a * U b = U (a + b)) {A B g1 g2 P : R}
    {e0 e1 e2 e3 : ℤ} (h : A * g1 = U e3 * (B * g2)) (he : e1 + e3 = e0 + e2) :
    A * (U e1 * (g1 * P)) = U e0 * (B * (U e2 * (g2 * P))) := by
  have h1 := hU e1 e3
  have h2 := hU e0 e2
  rw [he] at h1
  linear_combination (U e1 * P) * h + (P * B * g2) * h1 - (P * B * g2) * h2

/-- The gauge relation between the weights at `t = Q ^ N` of the labellings raised by `N` and
the weights at `t = Q ^ (-N)`, for a crossing at adjacent positions. -/
theorem weight_shiftN_mul_linkGauge (Q : Rˣ) (N : ℕ) (c : Crossing (Fin m))
    (hc : c.right.val = c.left.val + 1) (s : Fin m → ℕ) (n : ℕ) (hn : n ≤ c.bound s) :
    c.weight (Q ^ N) Q (shiftN N s) n * linkGauge Q N s =
      (if c.pos then ((Q ^ (-(N : ℤ)) : Rˣ) : R) else ((Q ^ (N : ℤ) : Rˣ) : R)) *
        (c.weight (Q ^ N)⁻¹ Q s n * linkGauge Q N (c.move s n)) := by
  have hpq : c.left ≠ c.right := c.ne
  have hU : ∀ a b : ℤ, ((Q ^ a : Rˣ) : R) * ((Q ^ b : Rˣ) : R) = ((Q ^ (a + b) : Rˣ) : R) :=
    fun a b => by rw [← Units.val_mul, ← zpow_add]
  have hs : linkGauge Q N s = linkGauge Q N (set2 s c.left c.right (s c.left) (s c.right)) := by
    rw [set2_self hpq]
  have hq : ((c.right.val : ℕ) : ℤ) = (c.left.val : ℤ) + 1 := by
    rw [hc]; push_cast; ring
  by_cases hpos : c.pos = true
  · -- a positive crossing
    have hn' : n ≤ s c.left := by
      simpa [Crossing.bound, hpos] using hn
    have hmove : c.move s n = set2 s c.left c.right (s c.right + n) (s c.left - n) := by
      rw [Crossing.move, if_pos hpos, set2]
    rw [hs, hmove, linkGauge_set2 Q N hpq, linkGauge_set2 Q N hpq, Crossing.weight_eq,
      Crossing.weight_eq]
    simp only [if_pos hpos]
    refine gauge_aux (fun e => ((Q ^ e : Rˣ) : R)) hU
      (wpos_shift Q N (s c.left) (s c.right) n hn') ?_
    rw [hq]
    push_cast [Nat.cast_sub hn']
    ring
  · -- a negative crossing
    have hn' : n ≤ s c.right := by
      simpa [Crossing.bound, hpos] using hn
    have hmove : c.move s n = set2 s c.left c.right (s c.right - n) (s c.left + n) := by
      rw [Crossing.move, if_neg hpos, set2]
    rw [hs, hmove, linkGauge_set2 Q N hpq, linkGauge_set2 Q N hpq, Crossing.weight_eq,
      Crossing.weight_eq]
    simp only [if_neg hpos]
    refine gauge_aux (fun e => ((Q ^ e : Rˣ) : R)) hU
      (wneg_shift Q N (s c.left) (s c.right) n hn') ?_
    rw [hq]
    push_cast [Nat.cast_sub hn']
    ring

/-- The product of the gauge factors of the crossings of a word is a power of `Q`. -/
theorem prod_map_gauge_factor (Q : Rˣ) (N : ℕ) (w : List (Crossing (Fin m))) :
    (w.map fun c : Crossing (Fin m) =>
      if c.pos then ((Q ^ (-(N : ℤ)) : Rˣ) : R) else ((Q ^ (N : ℤ) : Rˣ) : R)).prod =
      ((Q ^ (-(N : ℤ) * exponentSum w) : Rˣ) : R) := by
  induction w with
  | nil => simp [exponentSum]
  | cons c w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have he : exponentSum (c :: w) = c.sign + exponentSum w := by
      simp [exponentSum]
    rw [he]
    cases hpos : c.pos
    · simp only [Bool.false_eq_true, if_false, Crossing.sign, hpos]
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    · simp only [if_true, Crossing.sign, hpos]
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring

/-- Linkage. At `t = Q ^ N` the amplitudes between the labellings raised by `N` are, up to the
gauge potential and a power of `Q`, the amplitudes at `t = Q ^ (-N)`. -/
theorem amp_shiftN_mul_linkGauge (Q : Rˣ) (N : ℕ) (w : List (Crossing (Fin m)))
    (hw : ∀ c ∈ w, c.right.val = c.left.val + 1) (s s' : Fin m → ℕ) :
    amp (Q ^ N) Q w (shiftN N s) (shiftN N s') * linkGauge Q N s =
      ((Q ^ (-(N : ℤ) * exponentSum w) : Rˣ) : R) *
        (amp (Q ^ N)⁻¹ Q w s s' * linkGauge Q N s') := by
  rw [amp_shiftN, ← prod_map_gauge_factor]
  exact ampOf_mul_gauge_of_mem (W := fun c => c.weight (Q ^ N)⁻¹ Q)
    (W' := fun c s n => c.weight (Q ^ N) Q (shiftN N s) n) (G := linkGauge Q N)
    (κ := fun b => if b then ((Q ^ (-(N : ℤ)) : Rˣ) : R) else ((Q ^ (N : ℤ) : Rˣ) : R)) w
    (fun c hc s n hn => weight_shiftN_mul_linkGauge Q N c (hw c hc) s n hn) s s'

section PowerSeriesInt

open PowerSeries

/-- `(1 + X) ^ e - 1` is `X` times the geometric sum. -/
theorem one_add_X_pow_sub_one (e : ℕ) :
    ((1 + X : PowerSeries ℤ) ^ e - 1) = X * ∑ i ∈ range e, (1 + X : PowerSeries ℤ) ^ i := by
  rw [← mul_geom_sum, add_sub_cancel_left]

/-- The geometric sum of `1 + X` has constant coefficient `e`. -/
theorem constantCoeff_geom_sum (e : ℕ) :
    constantCoeff (∑ i ∈ range e, (1 + X : PowerSeries ℤ) ^ i) = e := by
  simp [map_sum]

/-- `X` does not divide the geometric sum of `1 + X` with at least one term. -/
theorem not_X_dvd_geom_sum {e : ℕ} (he : 0 < e) :
    ¬ (X : PowerSeries ℤ) ∣ ∑ i ∈ range e, (1 + X : PowerSeries ℤ) ^ i := by
  rw [X_dvd_iff, constantCoeff_geom_sum]
  exact_mod_cast he.ne'

/-- `(1 + X) ^ e` is not `1` for `e ≥ 1`. -/
theorem one_sub_one_add_X_pow_ne_zero {e : ℕ} (he : 0 < e) :
    (1 - (1 + X : PowerSeries ℤ) ^ e) ≠ 0 := by
  intro h
  have h1 : ((1 + X : PowerSeries ℤ) ^ e - 1) = 0 := by
    rw [← neg_sub, h, neg_zero]
  rw [one_add_X_pow_sub_one, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact X_ne_zero h1
  · exact not_X_dvd_geom_sum he (h1 ▸ dvd_zero _)

variable (Q : (PowerSeries ℤ)ˣ) (hQ : (Q : PowerSeries ℤ) = 1 + X)
include hQ

/-- The gauge potential does not vanish over `ℤ⟦X⟧` at `Q = 1 + X`. -/
theorem linkGauge_ne_zero (N : ℕ) (s : Fin m → ℕ) : linkGauge Q N s ≠ 0 := by
  unfold linkGauge
  refine mul_ne_zero (Units.ne_zero _) (prod_ne_zero_iff.mpr fun i _ => ?_)
  unfold gammaProd
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  rw [hQ]
  exact one_sub_one_add_X_pow_ne_zero (by omega)

/-- Linkage for the diagonal amplitudes over `ℤ⟦X⟧`. -/
theorem amp_shiftN_diag (N : ℕ) (w : List (Crossing (Fin m)))
    (hw : ∀ c ∈ w, c.right.val = c.left.val + 1) (s : Fin m → ℕ) :
    amp (Q ^ N) Q w (shiftN N s) (shiftN N s) =
      ((Q ^ (-(N : ℤ) * exponentSum w) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        amp (Q ^ N)⁻¹ Q w s s := by
  have h := amp_shiftN_mul_linkGauge Q N w hw s s
  rw [← mul_assoc] at h
  exact mul_right_cancel₀ (linkGauge_ne_zero Q hQ N s) h

/-- Over `ℤ⟦X⟧` at `Q = 1 + X` and `t = Q ^ N` the ideal `(t - 1, Q - 1)` lies in `(X)`. -/
theorem augIdeal_le_span_X (N : ℕ) :
    augIdeal (Q ^ N) Q ≤ Ideal.span {(X : PowerSeries ℤ)} := by
  unfold augIdeal
  rw [Ideal.span_le]
  intro y hy
  rcases hy with rfl | rfl
  · rw [SetLike.mem_coe, Ideal.mem_span_singleton, Units.val_pow_eq_pow_val, hQ,
      one_add_X_pow_sub_one]
    exact dvd_mul_right _ _
  · rw [SetLike.mem_coe, Ideal.mem_span_singleton, hQ, add_sub_cancel_left]

/-- Centrality over `ℤ⟦X⟧`: the partial traces at the labels `a` and `a + 1` of the first
position agree modulo `X ^ E`, as soon as the box is large enough. -/
theorem X_pow_dvd_traceAt_succ_sub (N : ℕ) (w : List (Crossing (Fin m)))
    (hw : ∀ c ∈ w, c.right.val = c.left.val + 1)
    (hcyc : (wordPerm w).IsCycleOn (Set.univ : Set (Fin m))) {o : Fin m}
    (ho : ∀ j, j ≠ o → o < j) (a E M : ℕ) (hM : a + 1 + (E + 1) * m < M) :
    (X : PowerSeries ℤ) ^ E ∣ traceAt (Q ^ N) Q w o (a + 1) M - traceAt (Q ^ N) Q w o a M := by
  have h1 := traceAt_succ_sub_mem (Q ^ N) Q w hw hcyc ho a (E + 1) M hM
  have h2 := Ideal.pow_right_mono (augIdeal_le_span_X Q hQ N) (E + 1) h1
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hQ, one_add_X_pow_sub_one, pow_succ',
    mul_assoc] at h2
  have h3 := (mul_dvd_mul_iff_left (X_ne_zero (R := ℤ))).mp h2
  exact Prime.pow_dvd_of_dvd_mul_left X_prime E (not_X_dvd_geom_sum (by omega)) h3

/-- Centrality over `ℤ⟦X⟧`: the partial trace at the label `a` of the first position agrees
with the partial state sum modulo `X ^ E`, as soon as the box is large enough. -/
theorem X_pow_dvd_traceAt_sub_stateSum (N : ℕ) (w : List (Crossing (Fin m)))
    (hw : ∀ c ∈ w, c.right.val = c.left.val + 1)
    (hcyc : (wordPerm w).IsCycleOn (Set.univ : Set (Fin m))) {o : Fin m}
    (ho : ∀ j, j ≠ o → o < j) (a E M : ℕ) (hM : a + (E + 1) * m < M) :
    (X : PowerSeries ℤ) ^ E ∣ traceAt (Q ^ N) Q w o a M - stateSum (Q ^ N) Q w o M := by
  induction a with
  | zero => rw [traceAt_zero, sub_self]; exact dvd_zero _
  | succ a ih =>
    have h1 := X_pow_dvd_traceAt_succ_sub Q hQ N w hw hcyc ho a E M (by omega)
    have h2 := ih (by omega)
    have h3 := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- The Weyl symmetry of the state sum over `ℤ⟦X⟧`: for a word of crossings at adjacent positions
whose permutation is a single cycle, the normalised state sum at `t = Q ^ (-N)` agrees modulo
`X ^ E` with the normalised state sum at `t = Q ^ N`, the coloured Jones polynomial, as soon as
the box is large enough. -/
theorem X_pow_dvd_normalisedStateSum_inv_sub (N : ℕ) (hN : 1 ≤ N) (w : List (Crossing (Fin m)))
    (hw : ∀ c ∈ w, c.right.val = c.left.val + 1)
    (hcyc : (wordPerm w).IsCycleOn (Set.univ : Set (Fin m)))
    (heven : Even ((m : ℤ) - 1 - exponentSum w)) {o : Fin m}
    (ho : ∀ j, j ≠ o → o < j) (E M : ℕ) (hM : (E + 1) * m < M) :
    (X : PowerSeries ℤ) ^ E ∣ normalisedStateSum (Q ^ N)⁻¹ Q w o M -
      normalisedStateSum (Q ^ N) Q w o (N - 1) := by
  obtain ⟨k, hk⟩ := heven
  have hk2 : ((Fintype.card (Fin m) : ℤ) - 1 - exponentSum w) / 2 = k := by
    rw [Fintype.card_fin, hk]
    omega
  have h1 := X_pow_dvd_traceAt_sub_stateSum Q hQ N w hw hcyc ho N E (M + N) (by omega)
  rw [stateSum_eq_of_le Q N hN w hcyc o (M + N) (by omega)] at h1
  -- the partial trace at the label `N` is the state sum at `t = Q ^ (-N)`
  have h2 : traceAt (Q ^ N) Q w o N (M + N) =
      ((Q ^ ((N : ℤ) * ((m : ℤ) - 1) - (N : ℤ) * exponentSum w) : (PowerSeries ℤ)ˣ) :
        PowerSeries ℤ) * stateSum (Q ^ N)⁻¹ Q w o M := by
    rw [traceAt_eq_sum_shiftN Q N (M + N) (by omega) w hcyc o, Nat.add_sub_cancel, stateSum,
      mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [amp_shiftN_diag Q hQ N w hw s, pow_add, sub_eq_add_neg, zpow_add, Units.val_mul,
      ← neg_mul]
    have h3 : ((Q ^ ((N : ℤ) * ((m : ℤ) - 1)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
        (Q : PowerSeries ℤ) ^ (N * (m - 1)) := by
      have hm : ((N : ℤ) * ((m : ℤ) - 1)) = ((N * (m - 1) : ℕ) : ℤ) := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0
          exact absurd (Fin.pos o) (lt_irrefl _)
        · push_cast [Nat.cast_sub h0]
          ring
      rw [hm, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [h3]
    ring
  have h4 : normalisedStateSum (Q ^ N)⁻¹ Q w o M - normalisedStateSum (Q ^ N) Q w o (N - 1) =
      ((Q ^ ((1 - (N : ℤ)) * k) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (traceAt (Q ^ N) Q w o N (M + N) - stateSum (Q ^ N) Q w o (N - 1)) := by
    rw [h2, normalisedStateSum, normalisedStateSum, hk2, mul_sub, ← mul_assoc, ← Units.val_mul]
    congr 3
    · rw [inv_inv, ← zpow_natCast Q N, ← zpow_one_add, ← zpow_mul, ← zpow_add]
      congr 1
      have : (m : ℤ) - 1 - exponentSum w = k + k := hk
      linear_combination (-(N : ℤ)) * this
    · rw [← zpow_natCast Q N, ← zpow_neg, ← zpow_one_add, ← zpow_mul]
      rfl
  rw [h4]
  exact Dvd.dvd.mul_left h1 _

end PowerSeriesInt

/-- The Weyl symmetry of the coloured Jones function of a braid word whose closure is a knot:
over `ℤ⟦X⟧`, at `Q = 1 + X`, the coefficients of the normalised state sum at `t = Q ^ (-N)`
agree with those of the normalised state sum at `t = Q ^ N`, the coloured Jones polynomial of
the `N`-dimensional representation, as soon as the box is large enough. -/
theorem exists_coeff_normalisedStateSum_inv_eq {m : ℕ} (hm : 0 < m)
    (u : List (Fin (m - 1) × Bool))
    (hu : (wordPerm (u.map ColoredJones.toCrossing)).IsCycleOn (Set.univ : Set (Fin m)))
    (N : ℕ) (hN : 1 ≤ N) (E : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, j < E →
      PowerSeries.coeff j
          (normalisedStateSum (onePlusX ^ N)⁻¹ onePlusX (u.map ColoredJones.toCrossing)
            (⟨0, hm⟩ : Fin m) M) =
        PowerSeries.coeff j
          (normalisedStateSum (onePlusX ^ N) onePlusX (u.map ColoredJones.toCrossing)
            (⟨0, hm⟩ : Fin m) (N - 1)) := by
  refine ⟨(E + 1) * m + 1, fun M hM j hj => ?_⟩
  have hadj : ∀ c ∈ u.map ColoredJones.toCrossing, c.right.val = c.left.val + 1 := by
    intro c hc
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
    rfl
  have heven : Even ((m : ℤ) - 1 - exponentSum (u.map ColoredJones.toCrossing)) := by
    rw [ColoredJones.exponentSum_map_toCrossing]
    exact ColoredJones.even_of_isCycleOn hm u (by rwa [← ColoredJones.wordPerm_map_toCrossing])
  have ho : ∀ j : Fin m, j ≠ (⟨0, hm⟩ : Fin m) → (⟨0, hm⟩ : Fin m) < j := by
    intro i hi
    rw [Fin.lt_def]
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    change 0 < i.val
    omega
  have h := X_pow_dvd_normalisedStateSum_inv_sub onePlusX rfl N hN _ hadj hu heven ho E M
    (by omega)
  have h2 := PowerSeries.X_pow_dvd_iff.mp h j hj
  rw [map_sub, sub_eq_zero] at h2
  exact h2

end MelvinMorton
