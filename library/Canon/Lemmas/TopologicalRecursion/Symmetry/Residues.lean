/-
Double residues with the kernel of the topological recursion.
-/
import Canon.Lemmas.TopologicalRecursion.Symmetry.Support

/-!
# Double residues of the topological recursion

Two residues with the recursion kernel that are joined by the Bergman kernel depend on their order.
At different ramification points they do not.  At one point the difference is a sum of single
residues, with the structure constants of a Lie algebra of vector fields.

## Main definitions

* `TopologicalRecursion.Symmetry.exchange`: the difference.
* `TopologicalRecursion.Symmetry.bracket`: the sum of single residues.

## Main results

* `TopologicalRecursion.Symmetry.exchange_of_ne`: the case of different points.
* `TopologicalRecursion.Symmetry.exchange_add_exchange`: the case of one point.
* `TopologicalRecursion.Symmetry.sum_mode_mul_mode`: the same with two Bergman kernels.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open Finset

/-- A coefficient of the product with a power series. -/
theorem coeff_ofPowerSeries_mul (f : PowerSeries ℂ) {g : LaurentSeries ℂ} {N n : ℤ} {L : ℕ}
    (hg : g ∈ orderGE N) (hn : n < L + N) : (HahnSeries.ofPowerSeries ℤ ℂ f * g).coeff n =
      ∑ l ∈ range L, PowerSeries.coeff l f * g.coeff (n - l) := by
  set p : LaurentSeries ℂ := ∑ l ∈ range L, HahnSeries.single (l : ℤ) (PowerSeries.coeff l f)
  have h1 : HahnSeries.ofPowerSeries ℤ ℂ f - p ∈ orderGE L := fun k hk => by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    rcases lt_or_ge k 0 with h | h
    · rw [ofPowerSeries_mem_orderGE f k h, sum_eq_zero fun l _ =>
        HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    · lift k to ℕ using h
      rw [HahnSeries.ofPowerSeries_apply_coeff, sum_eq_single_of_mem k (by simpa using hk)
        fun l _ hl => HahnSeries.coeff_single_of_ne (by exact_mod_cast hl.symm),
        HahnSeries.coeff_single_same, sub_self]
  have h2 := mul_mem_orderGE h1 hg n hn
  rw [sub_mul, HahnSeries.coeff_sub, sub_eq_zero] at h2
  rw [h2, sum_mul, HahnSeries.coeff_sum]
  exact sum_congr rfl fun l _ => HahnSeries.coeff_single_mul ..

/-- A coefficient of the product of two Laurent series. -/
theorem coeff_mul_eq_sum {f g : LaurentSeries ℂ} {K N a b : ℤ} (hf : f ∈ orderGE (-K))
    (hg : g ∈ orderGE (-K)) (ha : a ≤ -K) (hb : N + K < b) :
    (f * g).coeff N = ∑ u ∈ Ico a b, f.coeff u * g.coeff (N - u) := by
  rw [HahnSeries.coeff_mul]
  refine sum_of_injOn Prod.fst (fun p hp q hq h => ?_) (fun p hp => ?_) (fun u _ hu => ?_)
    fun p hp => ?_
  · have h1 := (Finset.mem_antidiagonal.1 hp).2.2
    have h2 := (Finset.mem_antidiagonal.1 hq).2.2
    exact Prod.ext h (by omega)
  · have h1 := Finset.mem_antidiagonal.1 hp
    have h2 : -K ≤ p.1 := not_lt.1 fun h => h1.1 (hf _ h)
    have h3 : -K ≤ p.2 := not_lt.1 fun h => h1.2.1 (hg _ h)
    exact mem_coe.2 (mem_Ico.2 ⟨by omega, by omega⟩)
  · by_contra h
    exact hu ⟨(u, N - u), mem_coe.2 (Finset.mem_antidiagonal.2
      ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, by simp⟩), rfl⟩
  · rw [← (Finset.mem_antidiagonal.1 hp).2.2, add_sub_cancel_left]

theorem sum_Ico_eq_sum_range (F : ℤ → ℂ) (s : ℤ) (M : ℕ) :
    ∑ u ∈ Ico (s - M) (s + M), F u = ∑ n ∈ range M, (F (s + n) + F (s - 1 - n)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h : Ico (s - (M + 1 : ℕ)) (s + (M + 1 : ℕ)) =
        insert (s + M) (insert (s - 1 - M) (Ico (s - M) (s + M))) := by
      ext u
      simp only [mem_insert, mem_Ico]
      omega
    rw [h, sum_insert (by simp; omega), sum_insert (by simp), ih, sum_range_succ]
    ring

/-- The commutation relation of the Virasoro algebra, for the coefficients of two series. -/
theorem sum_coeff_mul_coeff {f g : LaurentSeries ℂ} {K M : ℕ} (hf : f ∈ orderGE (-K))
    (hg : g ∈ orderGE (-K)) (hM : K < M) (m m' : ℕ) :
    ∑ n ∈ range M, (2 * (n : ℂ) + 1) *
      (f.coeff (n + 1 - m) * g.coeff (-m' - n) - f.coeff (-m - n) * g.coeff (n + 1 - m') +
        (g.coeff (n + 1 - m) * f.coeff (-m' - n) - g.coeff (-m - n) * f.coeff (n + 1 - m'))) =
      2 * ((m : ℂ) - m') * (f * g).coeff (1 - m - m') := by
  set G : ℤ → ℂ := fun u => f.coeff u * g.coeff (1 - m - m' - u) with hG
  set B : Finset ℤ := Ico (1 - m - m' - M) (1 + M)
  have h0 : ∀ u : ℤ, u < -K ∨ 1 - m - m' + K < u → G u = 0 := fun u hu => by
    simp only [hG]
    rcases hu with hu | hu
    · rw [hf u hu, zero_mul]
    · rw [hg _ (by omega), mul_zero]
  have h1 : ∀ (w : ℤ → ℂ) (k : ℕ), k ≤ m + m' → ∑ n ∈ range M, (w (1 - k + n) * G (1 - k + n) +
      w (1 - k - 1 - n) * G (1 - k - 1 - n)) = ∑ u ∈ B, w u * G u := fun w k hk => by
    rw [← sum_Ico_eq_sum_range fun u => w u * G u]
    refine sum_subset (Ico_subset_Ico (by omega) (by omega)) fun u _ hu => ?_
    rw [h0 u (by simp only [mem_Ico] at hu; omega), mul_zero]
  have h2 : ∑ u ∈ B, 2 * ((m : ℂ) - m') * G u = ∑ u ∈ B, (2 * ((u : ℂ) + m) - 1) * G u +
      ∑ u ∈ B, (1 - 2 * ((u : ℂ) + m')) * G u := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [coeff_mul_eq_sum hf hg (a := 1 - m - m' - M) (b := 1 + M) (by omega) (by omega), mul_sum, h2,
    ← h1 (fun u => 2 * ((u : ℂ) + m) - 1) m (by omega),
    ← h1 (fun u => 1 - 2 * ((u : ℂ) + m')) m' (by omega), ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [hG]
  rw [show (1 : ℤ) - m - m' - (1 - m + n) = -m' - n by ring,
    show (1 : ℤ) - m - m' - (1 - m - 1 - n) = n + 1 - m' by ring,
    show (1 : ℤ) - m - m' - (1 - m' + n) = -m - n by ring,
    show (1 : ℤ) - m - m' - (1 - m' - 1 - n) = n + 1 - m by ring,
    show (1 : ℤ) - m + n = n + 1 - m by ring, show (1 : ℤ) - m' + n = n + 1 - m' by ring,
    show (1 : ℤ) - m - 1 - n = -m - n by ring, show (1 : ℤ) - m' - 1 - n = -m' - n by ring]
  push_cast
  ring

variable {ι : Type*} {c : ι → PowerSeries ℂ} {β : ι × ℕ → ι × ℕ → ℂ}

theorem mode_add (i : ι × ℕ) (f g : LaurentSeries ℂ) :
    mode c i (f + g) = mode c i f + mode c i g := by
  rw [mode, mul_add, HahnSeries.coeff_add, mul_add, mode, mode]

theorem mode_C_mul (i : ι × ℕ) (r : ℂ) (f : LaurentSeries ℂ) :
    mode c i (HahnSeries.C r * f) = r * mode c i f := by
  rw [mode, mul_left_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    mul_left_comm, mode]

theorem mode_sum {κ : Type*} (i : ι × ℕ) (s : Finset κ) (f : κ → LaurentSeries ℂ) :
    mode c i (∑ j ∈ s, f j) = ∑ j ∈ s, mode c i (f j) := by
  simp only [mode, mul_sum, HahnSeries.coeff_sum]

theorem mode_dual_mul (i : ι × ℕ) (l : ℕ) (f : LaurentSeries ℂ) :
    mode c i (dual (i.1, l) i.1 * f) =
      (2 * (i.2 : ℂ) + 1)⁻¹ * (HahnSeries.ofPowerSeries ℤ ℂ (c i.1) * f).coeff (-i.2 - l) := by
  rw [mode, dual, if_pos rfl, mul_left_comm, HahnSeries.coeff_single_mul, one_mul]

theorem mode_dual_mul_of_ne {i j : ι × ℕ} (h : j.1 ≠ i.1) (f : LaurentSeries ℂ) :
    mode c i (dual j i.1 * f) = 0 := by
  rw [mode, dual, if_neg h, zero_mul, mul_zero, HahnSeries.coeff_zero, mul_zero]

open Classical in
theorem mode_field_mul {i : ι × ℕ} {f : LaurentSeries ℂ} {K M : ℕ} (hf : f ∈ orderGE (-K))
    (hM : K < M) (j : ι × ℕ) : mode c i (field β j i.1 * f) =
      (if j.1 = i.1 then (2 * (j.2 : ℂ) + 1) * ((2 * (i.2 : ℂ) + 1)⁻¹ *
        (HahnSeries.ofPowerSeries ℤ ℂ (c i.1) * f).coeff (j.2 + 1 - i.2)) else 0) +
      ∑ l ∈ range M, β j (i.1, l) * mode c i (dual (i.1, l) i.1 * f) := by
  have h0 : HahnSeries.ofPowerSeries ℤ ℂ (c i.1) * f ∈ orderGE (0 + -K) :=
    mul_mem_orderGE (ofPowerSeries_mem_orderGE _) hf
  simp only [mode_dual_mul]
  rw [mode, mul_left_comm, field, add_mul, HahnSeries.coeff_add, mul_add,
    coeff_ofPowerSeries_mul _ h0 (L := M) (by omega), mul_sum]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun l _ => ?_)
  · split_ifs with h
    · rw [HahnSeries.coeff_single_mul, show -(i.2 : ℤ) - (-(j.2 : ℤ) - 1) = j.2 + 1 - i.2 by ring,
        mul_left_comm]
    · rw [zero_mul, HahnSeries.coeff_zero, mul_zero]
  · rw [PowerSeries.coeff_mk, mul_left_comm]

/-- The structure constants of the Lie algebra of the residues at `a`. -/
def structureConstant (c : ι → PowerSeries ℂ) (a : ι) (m m' l : ℕ) : ℂ :=
  2 * ((m : ℂ) - m') / ((2 * m + 1) * (2 * m' + 1)) *
    (PowerSeries.coeff l (c a) * (2 * ((l + (m + m' - 1) : ℕ) : ℂ) + 1))

/-- The bracket of the residues with the indices `m` and `m'` at `a`.  It does not depend on `L`, if
this is large enough for `f`. -/
def bracket (c : ι → PowerSeries ℂ) (a : ι) (m m' L : ℕ) (f : LaurentSeries ℂ) : ℂ :=
  ∑ l ∈ range L, structureConstant c a m m' l * mode c (a, l + (m + m' - 1)) f

theorem bracket_add (a : ι) (m m' L : ℕ) (f g : LaurentSeries ℂ) :
    bracket c a m m' L (f + g) = bracket c a m m' L f + bracket c a m m' L g := by
  simp only [bracket, mode_add, mul_add, sum_add_distrib]

theorem bracket_C_mul (a : ι) (m m' L : ℕ) (r : ℂ) (f : LaurentSeries ℂ) :
    bracket c a m m' L (HahnSeries.C r * f) = r * bracket c a m m' L f := by
  simp only [bracket, mode_C_mul, mul_sum, mul_left_comm]

theorem bracket_sum {κ : Type*} (a : ι) (m m' L : ℕ) (s : Finset κ) (f : κ → LaurentSeries ℂ) :
    bracket c a m m' L (∑ j ∈ s, f j) = ∑ j ∈ s, bracket c a m m' L (f j) := by
  simp only [bracket, mode_sum, mul_sum]
  exact sum_comm

theorem bracket_eq {a : ι} {m m' L : ℕ} (hm : 0 < m + m') {f : LaurentSeries ℂ} {N : ℤ}
    (hf : f ∈ orderGE N) (hL : 0 < L + N) : bracket c a m m' L f =
      2 * ((m : ℂ) - m') / ((2 * m + 1) * (2 * m' + 1)) * (HahnSeries.ofPowerSeries ℤ ℂ (c a) *
        (HahnSeries.ofPowerSeries ℤ ℂ (c a) * f)).coeff (1 - m - m') := by
  have h : HahnSeries.ofPowerSeries ℤ ℂ (c a) * f ∈ orderGE N := by
    simpa using mul_mem_orderGE (ofPowerSeries_mem_orderGE (c a)) hf
  rw [coeff_ofPowerSeries_mul _ h (L := L) (by omega), mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have h0 : 2 * ((l + (m + m' - 1) : ℕ) : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (2 * (l + (m + m' - 1)))
  rw [structureConstant, mode, show (1 : ℤ) - m - m' - l = -((l + (m + m' - 1) : ℕ) : ℤ) by omega,
    mul_assoc, mul_assoc, mul_inv_cancel_left₀ h0]

theorem mode_field_mul_field_of_ne {i : ι × ℕ} {b : ι} (h : b ≠ i.1) :
    mode c i (field β (b, 0) i.1 * field β (b, 0) i.1) =
      if i.2 = 0 then PowerSeries.coeff 0 (c i.1) * β (b, 0) (i.1, 0) ^ 2 else 0 := by
  rw [field, if_neg h, zero_add, mode, ← map_mul, ← map_mul]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, Nat.cast_zero, neg_zero, ← Nat.cast_zero (R := ℤ),
      HahnSeries.ofPowerSeries_apply_coeff]
    simp [sq]
  · rw [ofPowerSeries_mem_orderGE _ _ (by omega), mul_zero]

theorem mode_field_mul_field (a : ι) {m : ℕ} (hm : 0 < m) :
    mode c (a, m) (field β (a, 0) a * field β (a, 0) a) * PowerSeries.coeff 0 (c a) =
      2 * (m : ℂ) / (2 * m + 1) * (HahnSeries.ofPowerSeries ℤ ℂ (c a) *
        (HahnSeries.ofPowerSeries ℤ ℂ (c a) * (HahnSeries.single (-1) (1 / 4) +
          HahnSeries.single 0 (β (a, 0) (a, 0))))).coeff (1 - m) := by
  set f : PowerSeries ℂ := PowerSeries.mk fun m => β (a, 0) (a, m) with hf
  have h1 : HahnSeries.ofPowerSeries ℤ ℂ (c a) * (field β (a, 0) a * field β (a, 0) a) =
      HahnSeries.single (-2) 1 * HahnSeries.ofPowerSeries ℤ ℂ (c a) +
        HahnSeries.single (-1) 2 * HahnSeries.ofPowerSeries ℤ ℂ (c a * f) +
          HahnSeries.ofPowerSeries ℤ ℂ (c a * f * f) := by
    have h2 : HahnSeries.single (-2 : ℤ) (1 : ℂ) =
        HahnSeries.single (-1) 1 * HahnSeries.single (-1) 1 := by
      rw [HahnSeries.single_mul_single]
      norm_num
    have h3 : HahnSeries.single (-1 : ℤ) (2 : ℂ) =
        HahnSeries.single (-1) 1 + HahnSeries.single (-1) 1 := by
      rw [← HahnSeries.single_add]
      norm_num
    rw [field, if_pos rfl, h2, h3]
    simp only [map_mul, Nat.cast_zero, neg_zero, zero_sub, mul_zero, zero_add]
    ring
  have h4 : HahnSeries.ofPowerSeries ℤ ℂ (c a) * (HahnSeries.ofPowerSeries ℤ ℂ (c a) *
      (HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β (a, 0) (a, 0)))) =
      HahnSeries.single (-1) (1 / 4) * HahnSeries.ofPowerSeries ℤ ℂ (c a * c a) +
        HahnSeries.single 0 (β (a, 0) (a, 0)) * HahnSeries.ofPowerSeries ℤ ℂ (c a * c a) := by
    rw [map_mul]
    ring
  have h5 : ∀ (g : PowerSeries ℂ) (n : ℕ), (HahnSeries.ofPowerSeries ℤ ℂ g).coeff n =
      PowerSeries.coeff n g := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
  rw [mode, h1, h4]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single_mul]
  rw [ofPowerSeries_mem_orderGE (c a * f * f) _ (by omega)]
  obtain _ | _ | _ | m := m
  · omega
  · have h6 : PowerSeries.coeff 1 (c a * c a) =
        2 * (PowerSeries.coeff 0 (c a) * PowerSeries.coeff 1 (c a)) := by
      simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
      ring
    rw [show -((0 + 1 : ℕ) : ℤ) - -2 = (1 : ℕ) by norm_num,
      show -((0 + 1 : ℕ) : ℤ) - -1 = (0 : ℕ) by norm_num,
      show 1 - ((0 + 1 : ℕ) : ℤ) - -1 = (1 : ℕ) by norm_num,
      show 1 - ((0 + 1 : ℕ) : ℤ) - 0 = (0 : ℕ) by norm_num, h5, h5, h5, h5, h6]
    simp [hf]
    ring
  · rw [show -((0 + 1 + 1 : ℕ) : ℤ) - -2 = (0 : ℕ) by norm_num,
      show 1 - ((0 + 1 + 1 : ℕ) : ℤ) - -1 = (0 : ℕ) by norm_num, h5, h5,
      ofPowerSeries_mem_orderGE _ _ (by norm_num), ofPowerSeries_mem_orderGE _ _ (by norm_num)]
    simp
    ring
  · rw [ofPowerSeries_mem_orderGE _ _ (by omega), ofPowerSeries_mem_orderGE _ _ (by omega),
      ofPowerSeries_mem_orderGE _ _ (by omega), ofPowerSeries_mem_orderGE _ _ (by omega)]
    simp

variable [Fintype ι]

theorem sum_mul_mode_dual_mul_dual {M : ℕ} (hM : 0 < M) (k : ι × ℕ) (f : ι × ℕ → ι × ℕ → ℂ) :
    ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M, f j l * mode c k (dual j k.1 * dual l k.1) =
      if k.2 = 0 then f (k.1, 0) (k.1, 0) * PowerSeries.coeff 0 (c k.1) else 0 := by
  have h0 : ∀ j l, 0 < k.2 ∨ j ≠ (k.1, 0) ∨ l ≠ (k.1, 0) →
      f j l * mode c k (dual j k.1 * dual l k.1) = 0 := fun j l h => by
    rcases eq_or_ne j.1 k.1 with hj | hj
    · rcases eq_or_ne l.1 k.1 with hl | hl
      · have h1 : 0 < k.2 + (j.2 + l.2) := by
          contrapose! h
          exact ⟨by omega, Prod.ext hj (by dsimp only; omega), Prod.ext hl (by dsimp only; omega)⟩
        rw [mode_eq_zero (mul_mem_orderGE (dual_mem_orderGE j k.1) (dual_mem_orderGE l k.1))
          (by omega), mul_zero]
      · rw [mul_comm (dual j _), mode_dual_mul_of_ne hl, mul_zero]
    · rw [mode_dual_mul_of_ne hj, mul_zero]
  split_ifs with hk
  · have hmem : (k.1, 0) ∈ (univ : Finset ι) ×ˢ range M := by simpa using hM
    rw [sum_eq_single_of_mem _ hmem fun j _ hj => sum_eq_zero fun l _ => h0 j l (.inr (.inl hj)),
      sum_eq_single_of_mem _ hmem fun l _ hl => h0 _ l (.inr (.inr hl))]
    have h1 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (c k.1) 0
    simp_all [mode, dual]
  · exact sum_eq_zero fun j _ => sum_eq_zero fun l _ => h0 j l (.inl (Nat.pos_of_ne_zero hk))

/-- The difference of the double residues of `f` and `g` that are joined by the Bergman kernel. -/
def exchange (c : ι → PowerSeries ℂ) (β : ι × ℕ → ι × ℕ → ℂ) (M : ℕ) (i k : ι × ℕ)
    (f g : LaurentSeries ℂ) : ℂ :=
  ∑ j ∈ univ ×ˢ range M, (mode c i (field β j i.1 * f) * mode c k (dual j k.1 * g) -
    mode c i (dual j i.1 * f) * mode c k (field β j k.1 * g))

open Classical in
theorem exchange_eq (hβ : ∀ i j, β i j = β j i) {i k : ι × ℕ} {f g : LaurentSeries ℂ} {K M : ℕ}
    (hf : f ∈ orderGE (-K)) (hg : g ∈ orderGE (-K)) (hM : K < M) :
    exchange c β M i k f g = if i.1 = k.1 then ∑ n ∈ range M, (2 * (n : ℂ) + 1) *
      ((2 * (i.2 : ℂ) + 1)⁻¹ * (HahnSeries.ofPowerSeries ℤ ℂ (c i.1) * f).coeff (n + 1 - i.2) *
          mode c k (dual (k.1, n) k.1 * g) -
        mode c i (dual (i.1, n) i.1 * f) * ((2 * (k.2 : ℂ) + 1)⁻¹ *
          (HahnSeries.ofPowerSeries ℤ ℂ (c k.1) * g).coeff (n + 1 - k.2))) else 0 := by
  have h1 : ∀ (k : ι × ℕ) (g : LaurentSeries ℂ) (r : ι × ℕ → ℂ), ∑ j ∈ univ ×ˢ range M, r j *
      mode c k (dual j k.1 * g) = ∑ n ∈ range M, r (k.1, n) * mode c k (dual (k.1, n) k.1 * g) :=
    fun k g r => by
      rw [sum_product, sum_eq_single_of_mem k.1 (mem_univ _) fun a _ ha => sum_eq_zero fun n _ => by
        rw [mode_dual_mul_of_ne ha, mul_zero]]
  have h2 : ∑ n ∈ range M, (∑ l ∈ range M, β (k.1, n) (i.1, l) * mode c i (dual (i.1, l) i.1 * f)) *
      mode c k (dual (k.1, n) k.1 * g) = ∑ n ∈ range M, (∑ l ∈ range M, β (i.1, n) (k.1, l) *
        mode c k (dual (k.1, l) k.1 * g)) * mode c i (dual (i.1, n) i.1 * f) := by
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun l _ => by rw [hβ, mul_right_comm]
  rw [exchange, sum_sub_distrib, h1,
    sum_congr rfl fun j _ => mul_comm (mode c i (dual j i.1 * f)) _, h1,
    sum_congr rfl fun n _ => (congrArg (· * mode c k (dual (k.1, n) k.1 * g))
      (mode_field_mul hf hM (k.1, n))).trans (add_mul _ _ _),
    sum_congr rfl fun n _ => (congrArg (· * mode c i (dual (i.1, n) i.1 * f))
      (mode_field_mul hg hM (i.1, n))).trans (add_mul _ _ _), sum_add_distrib, sum_add_distrib, h2,
    add_sub_add_right_eq_sub, ← sum_sub_distrib]
  by_cases h : i.1 = k.1
  · rw [if_pos h]
    refine sum_congr rfl fun n _ => ?_
    rw [if_pos h.symm, if_pos h]
    ring
  · rw [if_neg h]
    refine sum_eq_zero fun n _ => ?_
    rw [if_neg (Ne.symm h), if_neg h, zero_mul, zero_mul, sub_zero]

/-- At different ramification points the order of the residues does not matter. -/
theorem exchange_of_ne (hβ : ∀ i j, β i j = β j i) {i k : ι × ℕ} {f g : LaurentSeries ℂ} {K M : ℕ}
    (hf : f ∈ orderGE (-K)) (hg : g ∈ orderGE (-K)) (hM : K < M) (h : i.1 ≠ k.1) :
    exchange c β M i k f g = 0 := by
  rw [exchange_eq hβ hf hg hM, if_neg h]

/-- At one ramification point the difference of the double residues is a sum of single residues. -/
theorem exchange_add_exchange (hβ : ∀ i j, β i j = β j i) {a : ι} {m m' : ℕ} (hm : 0 < m + m')
    {f g : LaurentSeries ℂ} {K M L : ℕ} (hf : f ∈ orderGE (-K)) (hg : g ∈ orderGE (-K)) (hM : K < M)
    (hL : 2 * K < L) :
    exchange c β M (a, m) (a, m') f g + exchange c β M (a, m) (a, m') g f =
      bracket c a m m' L (f * g) := by
  have h1 : ∀ f ∈ orderGE (-K), HahnSeries.ofPowerSeries ℤ ℂ (c a) * f ∈ orderGE (-K) :=
    fun f hf => by simpa using mul_mem_orderGE (ofPowerSeries_mem_orderGE (c a)) hf
  rw [bracket_eq hm (mul_mem_orderGE hf hg) (by omega), mul_left_comm _ f,
    ← mul_assoc, exchange_eq hβ hf hg hM, exchange_eq hβ hg hf hM, if_pos rfl, if_pos rfl,
    ← sum_add_distrib, div_mul_eq_mul_div, ← sum_coeff_mul_coeff (h1 f hf) (h1 g hg) hM,
    div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun n _ => ?_
  simp only [mode_dual_mul (a, m), mode_dual_mul (a, m')]
  rw [mul_inv]
  ring

/-- Double residues at different ramification points that are joined by two Bergman kernels. -/
theorem sum_mode_mul_mode_of_ne (hβ : ∀ i j, β i j = β j i) {M : ℕ} (hM : 0 < M) {i k : ι × ℕ}
    (h : i.1 ≠ k.1) : ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
      (mode c i (field β j i.1 * field β l i.1) * mode c k (dual j k.1 * dual l k.1) -
        mode c k (field β j k.1 * field β l k.1) * mode c i (dual j i.1 * dual l i.1)) = 0 := by
  simp only [sum_sub_distrib]
  rw [sum_mul_mode_dual_mul_dual hM k fun j l => mode c i (field β j i.1 * field β l i.1),
    sum_mul_mode_dual_mul_dual hM i fun j l => mode c k (field β j k.1 * field β l k.1),
    mode_field_mul_field_of_ne h.symm, mode_field_mul_field_of_ne h, hβ (i.1, 0)]
  split_ifs <;> ring

/-- Double residues at one ramification point that are joined by two Bergman kernels. -/
theorem sum_mode_mul_mode {M : ℕ} (hM : 0 < M) {a : ι} {m m' L : ℕ} (hm : m ≠ m') (hL : 1 < L) :
    ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
      (mode c (a, m) (field β j a * field β l a) * mode c (a, m') (dual j a * dual l a) -
        mode c (a, m') (field β j a * field β l a) * mode c (a, m) (dual j a * dual l a)) =
      bracket c a m m' L
        (HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β (a, 0) (a, 0))) := by
  have h0 : HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β (a, 0) (a, 0)) ∈ orderGE (-1) :=
    Submodule.add_mem _ (single_mem_orderGE _ _)
      (orderGE_antitone (by norm_num) (single_mem_orderGE 0 _))
  have h1 := sum_mul_mode_dual_mul_dual (c := c) hM (a, m') fun j l =>
    mode c (a, m) (field β j a * field β l a)
  have h2 := sum_mul_mode_dual_mul_dual (c := c) hM (a, m) fun j l =>
    mode c (a, m') (field β j a * field β l a)
  dsimp only at h1 h2
  simp only [sum_sub_distrib]
  rw [h1, h2, bracket_eq (by omega) h0 (by omega)]
  rcases Nat.eq_zero_or_pos m' with rfl | h3
  · rw [if_pos rfl, if_neg hm, mode_field_mul_field a (Nat.pos_of_ne_zero hm), sub_zero]
    simp
  · rw [if_neg h3.ne', zero_sub]
    rcases Nat.eq_zero_or_pos m with rfl | h4
    · rw [if_pos rfl, mode_field_mul_field a h3]
      simp [neg_div]
    · rw [if_neg h4.ne', neg_zero, mul_mem_orderGE (ofPowerSeries_mem_orderGE _)
        (mul_mem_orderGE (ofPowerSeries_mem_orderGE _) h0) _ (by omega), mul_zero]

end TopologicalRecursion.Symmetry
