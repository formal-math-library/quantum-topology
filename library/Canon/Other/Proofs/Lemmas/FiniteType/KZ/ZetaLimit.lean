import Canon.Other.Proofs.FiniteType.Associator.KZ
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polylogarithms of words and their values at one

For a word `u` in `A = 0` and `B = 1` that is empty or ends with `B`, `polylog u` is the solution
of `d/dt L (0 :: u) = L u / t` and `d/dt L (1 :: u) = L u / (t - 1)` that vanishes at zero. It is
given by its power series on the unit interval. At one it tends, for a convergent word, to
`(-1) ^ (number of B) * ζ(zetaArgs u)`.
-/

noncomputable section

namespace Canon.FiniteType.KZ

open Filter Topology Finset

/-- The Taylor coefficients at zero of the polylogarithm of a word. -/
def polylogCoeff : List (Fin 2) → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | c :: u, n =>
    if c = 0 then polylogCoeff u n / n else -(∑ m ∈ range n, polylogCoeff u m) / n

/-- The polylogarithm of a word, as a function on the unit interval. -/
def polylog (u : List (Fin 2)) (t : ℝ) : ℝ := ∑' n, polylogCoeff u n * t ^ n

theorem polylogCoeff_zero {u : List (Fin 2)} (hu : u ≠ []) : polylogCoeff u 0 = 0 := by
  cases u with
  | nil => simp at hu
  | cons c u => simp [polylogCoeff]

theorem abs_polylogCoeff_le_one : ∀ (u : List (Fin 2)) (n : ℕ), |polylogCoeff u n| ≤ 1
  | [], n => by rw [polylogCoeff]; split_ifs <;> simp
  | c :: u, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [polylogCoeff_zero]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [polylogCoeff]
    split_ifs
    · rw [abs_div, Nat.abs_cast, div_le_one (by positivity)]
      exact (abs_polylogCoeff_le_one u n).trans hn'
    · rw [abs_div, abs_neg, Nat.abs_cast, div_le_one (by positivity)]
      calc |∑ m ∈ range n, polylogCoeff u m| ≤ ∑ m ∈ range n, |polylogCoeff u m| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ range n, (1 : ℝ) := sum_le_sum fun m _ => abs_polylogCoeff_le_one u m
        _ = n := by simp

theorem summable_polylogCoeff_mul_pow (u : List (Fin 2)) {t : ℝ} (ht : |t| < 1) :
    Summable fun n => polylogCoeff u n * t ^ n :=
  .of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg t) ht) fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_left (by positivity) (abs_polylogCoeff_le_one u n)

@[simp] theorem polylog_nil (t : ℝ) : polylog [] t = 1 := by
  rw [polylog, tsum_eq_single 0 fun n hn => by simp [polylogCoeff, hn]]
  simp [polylogCoeff]

/-- Term-by-term differentiation. -/
theorem hasDerivAt_polylog_series (u : List (Fin 2)) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (polylog u) (∑' n, polylogCoeff u n * (n * t ^ (n - 1))) t := by
  obtain ⟨r, htr, hr⟩ := exists_between ht
  have hr0 : 0 < r := (abs_nonneg t).trans_lt htr
  have hsum : Summable fun n : ℕ => (n : ℝ) * r ^ (n - 1) := by
    rw [← summable_mul_left_iff hr0.ne']
    refine (summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr0])).congr fun n => ?_
    rcases n with _ | n
    · simp
    · rw [pow_one, Nat.add_sub_cancel, pow_succ]; ring
  show HasDerivAt (fun z => ∑' n, polylogCoeff u n * z ^ n) _ t
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n z => polylogCoeff u n * z ^ n)
    (g' := fun n z => polylogCoeff u n * (n * z ^ (n - 1))) (y₀ := (0 : ℝ)) hsum
    (Metric.isOpen_ball (x := (0 : ℝ)) (ε := r)) (convex_ball (0 : ℝ) r).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (polylogCoeff u n)) (fun n y hy => ?_)
    (Metric.mem_ball_self hr0) (summable_polylogCoeff_mul_pow u (by simp))
    (mem_ball_zero_iff.mpr htr)
  have hy' : |y| ≤ r := (mem_ball_zero_iff.mp hy).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
  exact (mul_le_of_le_one_left (by positivity) (abs_polylogCoeff_le_one u n)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy' _) n.cast_nonneg)

theorem hasDerivAt_polylog_zero_cons {u : List (Fin 2)} (hu : u ≠ []) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) : HasDerivAt (polylog (0 :: u)) (polylog u t / t) t := by
  convert hasDerivAt_polylog_series (0 :: u) (by rwa [abs_of_pos h0]) using 1
  rw [polylog, ← tsum_div_const]
  refine tsum_congr fun n => ?_
  rcases n with _ | n
  · simp [polylogCoeff_zero hu]
  · simp only [polylogCoeff, if_pos, Nat.add_sub_cancel, pow_succ]
    field_simp

theorem hasDerivAt_polylog_one_cons (u : List (Fin 2)) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (polylog (1 :: u)) (polylog u t / (t - 1)) t := by
  have ht : |t| < 1 := by rwa [abs_of_pos h0]
  convert hasDerivAt_polylog_series (1 :: u) ht using 1
  set S : ℕ → ℝ := fun n => ∑ m ∈ range n, polylogCoeff u m
  have hterm : ∀ n : ℕ, polylogCoeff (1 :: u) n * (n * t ^ (n - 1)) = -(S n * t ^ n) / t := by
    rintro (_ | n)
    · simp [S]
    · simp only [polylogCoeff, show (1 : Fin 2) ≠ 0 by decide, if_false, Nat.add_sub_cancel,
        pow_succ, S]
      field_simp
  have hS : Summable fun n => S n * t ^ n := by
    refine .of_norm_bounded (g := fun n : ℕ => (n : ℝ) * t ^ n) ?_ fun n => ?_
    · simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := t) (by simpa using ht)
    · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos h0]
      gcongr
      calc |S n| ≤ ∑ m ∈ range n, |polylogCoeff u m| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ range n, (1 : ℝ) := sum_le_sum fun m _ => abs_polylogCoeff_le_one u m
        _ = n := by simp
  have hshift : ∑' n, S n * t ^ n =
      t * ∑' n, S n * t ^ n + t * ∑' n, polylogCoeff u n * t ^ n := by
    nth_rw 1 [hS.tsum_eq_zero_add]
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hS.mul_left t).tsum_add
      ((summable_polylogCoeff_mul_pow u ht).mul_left t)]
    simp only [S, range_zero, sum_empty, zero_mul, zero_add]
    exact tsum_congr fun n => by rw [sum_range_succ, pow_succ]; ring
  rw [tsum_congr hterm, tsum_div_const, tsum_neg, polylog]
  rw [div_eq_div_iff (by linarith) h0.ne']
  linarith

theorem abs_polylog_le {u : List (Fin 2)} (hu : u ≠ []) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    |polylog u t| ≤ 2 * t := by
  have ht : |t| < 1 := by rw [abs_of_nonneg h0]; linarith
  rw [polylog, (summable_polylogCoeff_mul_pow u ht).tsum_eq_zero_add, polylogCoeff_zero hu,
    zero_mul, zero_add, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded ((hasSum_geometric_of_lt_one h0 (by linarith)).mul_right t)
    fun n => ?_).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0, pow_succ]
    exact mul_le_of_le_one_left (by positivity) (abs_polylogCoeff_le_one u _)
  · exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ two_pos (by linarith)) h0

/-! ### Multiple zeta values as iterated sums -/

/-- The sum of the terms of a multiple zeta value whose largest index is `n`; the exponent of the
largest index is at the head of the list. -/
def nestedTerm : List ℕ → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | a :: l, n => (∑ m ∈ range n, nestedTerm l m) / (n : ℝ) ^ a

/-- The largest index of an increasing tuple, zero for the empty one. -/
def maxIndex {r : ℕ} (k : IncreasingTuple r) : ℕ := univ.sup fun i => (k.1 i : ℕ)

theorem maxIndex_succ {r : ℕ} (k : IncreasingTuple (r + 1)) :
    maxIndex k = k.1 (Fin.last r) :=
  le_antisymm (Finset.sup_le fun i _ => k.2.monotone (Fin.le_last i))
    (Finset.le_sup (f := fun i => (k.1 i : ℕ)) (mem_univ _))

/-- An increasing tuple with last entry `n` is an increasing tuple with all entries below `n`. -/
def lastIndexEquiv (r : ℕ) (n : ℕ+) :
    {k : IncreasingTuple (r + 1) // maxIndex k = n} ≃
      {k : IncreasingTuple r // maxIndex k < n} where
  toFun k := ⟨⟨fun i => k.1.1 i.castSucc, k.1.2.comp Fin.strictMono_castSucc⟩,
    (Finset.sup_lt_iff n.pos).mpr fun i _ => by
      have h : (k.1.1 i.castSucc : ℕ) < k.1.1 (Fin.last r) := k.1.2 (Fin.castSucc_lt_last i)
      exact h.trans_eq ((maxIndex_succ k.1).symm.trans k.2)⟩
  invFun k := ⟨⟨Fin.snoc k.1.1 n, fun i j hij => by
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact (Finset.sup_lt_iff n.pos).mp k.2 i (mem_univ i)
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (Fin.le_last _).not_gt
        | cast i => simpa only [Fin.snoc_castSucc] using k.1.2 hij⟩,
    by rw [maxIndex_succ]; simp⟩
  left_inv k := Subtype.ext (Subtype.ext (funext fun i => by
    induction i using Fin.lastCases with
    | last => simpa using PNat.coe_injective (k.2.symm.trans (maxIndex_succ k.1))
    | cast i => simp))
  right_inv k := Subtype.ext (Subtype.ext (funext fun i => by simp))

/-- A sum over the tuples with all entries below `n`, from the sums over the fibres of the
largest index. -/
theorem hasSum_lt_maxIndex {r : ℕ} (f : IncreasingTuple r → ℝ) (g : ℕ → ℝ)
    (h : ∀ m, HasSum (fun k : {k : IncreasingTuple r // maxIndex k = m} => f k.1) (g m)) (n : ℕ) :
    HasSum (fun k : {k : IncreasingTuple r // maxIndex k < n} => f k.1) (∑ m ∈ range n, g m) := by
  have h' := hasSum_sum_disjoint (f := f) (range n)
    (t := fun m => {k : IncreasingTuple r | maxIndex k = m})
    (fun a _ c _ hac => Set.disjoint_left.mpr fun k ha hc => hac (ha.symm.trans hc))
    fun m _ => h m
  rwa [show (⋃ m ∈ range n, {k : IncreasingTuple r | maxIndex k = m}) =
    {k | maxIndex k < n} by ext k; simp] at h'

theorem hasSum_fibre : ∀ {r : ℕ} (b : Fin r → ℕ) (n : ℕ),
    HasSum (fun k : {k : IncreasingTuple r // maxIndex k = n} =>
      ∏ i, (((k.1.1 i : ℕ) : ℝ) ^ b i)⁻¹) (nestedTerm (List.ofFn b).reverse n)
  | 0, b, n => by
    rcases n with _ | n
    · have : Unique {k : IncreasingTuple 0 // maxIndex k = 0} :=
        { default := ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, rfl⟩
          uniq := fun k => Subtype.ext (Subtype.ext (funext fun i => i.elim0)) }
      simp [nestedTerm]
    · have : IsEmpty {k : IncreasingTuple 0 // maxIndex k = n + 1} :=
        ⟨fun k => by simpa [maxIndex] using k.2⟩
      simp [nestedTerm, hasSum_empty]
  | r + 1, b, n => by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, nestedTerm]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty {k : IncreasingTuple (r + 1) // maxIndex k = 0} :=
        ⟨fun k => (k.1.1 (Fin.last r)).pos.ne' ((maxIndex_succ k.1).symm.trans k.2)⟩
      simp [hasSum_empty]
    lift n to ℕ+ using hn
    rw [div_eq_mul_inv, ← (lastIndexEquiv r n).symm.hasSum_iff]
    refine ((?_ : HasSum (fun k : {k : IncreasingTuple r // maxIndex k < n} =>
      ∏ i, (((k.1.1 i : ℕ) : ℝ) ^ b i.castSucc)⁻¹) _).mul_right _).congr_fun fun k => ?_
    · exact hasSum_lt_maxIndex (fun k : IncreasingTuple r =>
        ∏ i, (((k.1 i : ℕ) : ℝ) ^ b i.castSucc)⁻¹) _ (hasSum_fibre fun i => b i.castSucc) n
    · simp [Fin.prod_univ_castSucc, lastIndexEquiv, mul_comm]

/-- A multiple zeta value with positive arguments and last argument at least two converges. -/
theorem summable_multipleZeta {a : List ℕ} (h1 : ∀ x ∈ a, 1 ≤ x)
    (h2 : ∀ x ∈ a.getLast?, 2 ≤ x) :
    Summable fun k : IncreasingTuple a.length => ∏ i, (((k.1 i : ℕ) : ℝ) ^ a[i.1])⁻¹ := by
  rcases eq_or_ne a [] with rfl | hne
  · have : Subsingleton (IncreasingTuple ([] : List ℕ).length) :=
      ⟨fun k k' => Subtype.ext (funext fun i => i.elim0)⟩
    exact Summable.of_finite
  have hr : 0 < a.length := List.length_pos_iff.mpr hne
  let s : ℝ := 1 + 1 / a.length
  have hg : Summable fun m : ℕ+ => (((m : ℕ) : ℝ) ^ s)⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by simp [s, hr])).comp_injective PNat.coe_injective
  have hpi : ∀ r : ℕ, Summable fun k : Fin r → ℕ+ => ∏ i, (((k i : ℕ) : ℝ) ^ s)⁻¹ := by
    intro r
    induction r with
    | zero => exact Summable.of_finite
    | succ r ih =>
      rw [← (Fin.consEquiv fun _ => ℕ+).summable_iff]
      refine (hg.mul_of_nonneg ih (fun m => by positivity) fun k => by positivity).congr fun x => ?_
      simp [Fin.prod_univ_succ, mul_comm]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((hpi a.length).comp_injective Subtype.val_injective)
  let top : Fin a.length := ⟨a.length - 1, by omega⟩
  have hlast : 2 ≤ a[top.1] := h2 _ (by simp [top, List.getLast?_eq_getElem?])
  simp only [Function.comp_apply, prod_inv_distrib]
  refine inv_anti₀ (prod_pos fun i _ => Real.rpow_pos_of_pos (by simp) _) ?_
  have hsplit : ∏ i, ((k.1 i : ℕ) : ℝ) ^ s =
      (∏ i, ((k.1 i : ℕ) : ℝ)) * ∏ i, ((k.1 i : ℕ) : ℝ) ^ (1 / a.length : ℝ) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [Real.rpow_add (by simp), Real.rpow_one]
  have htop : ∏ i, ((k.1 i : ℕ) : ℝ) ^ (1 / a.length : ℝ) ≤ ((k.1 top : ℕ) : ℝ) := by
    refine (prod_le_prod (fun i _ => by positivity) fun i _ => Real.rpow_le_rpow (by positivity)
      (y := ((k.1 top : ℕ) : ℝ)) (Nat.cast_le.mpr (k.2.monotone (Fin.mk_le_mk.mpr (by omega))))
      (by positivity)).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by simp)]
    simp [hr.ne']
  have hone : ∀ i, (1 : ℝ) ≤ ((k.1 i : ℕ) : ℝ) := fun i => by exact_mod_cast (k.1 i).pos
  rw [hsplit, ← mul_prod_erase univ (fun i : Fin a.length => ((k.1 i : ℕ) : ℝ) ^ a[i.1])
    (mem_univ top), ← mul_prod_erase univ (fun i => ((k.1 i : ℕ) : ℝ)) (mem_univ top)]
  calc _ ≤ ((k.1 top : ℕ) : ℝ) * (∏ i ∈ univ.erase top, ((k.1 i : ℕ) : ℝ)) * (k.1 top : ℕ) :=
        mul_le_mul_of_nonneg_left htop (by positivity)
    _ = ((k.1 top : ℕ) : ℝ) ^ 2 * ∏ i ∈ univ.erase top, ((k.1 i : ℕ) : ℝ) := by ring
    _ ≤ _ := by
      refine mul_le_mul (pow_le_pow_right₀ (hone top) hlast) (prod_le_prod
        (fun i _ => by positivity) fun i _ => ?_) (by positivity) (by positivity)
      exact le_self_pow₀ (hone i) (Nat.one_le_iff_ne_zero.mp (h1 _ (List.getElem_mem i.2)))

theorem hasSum_nestedTerm {a : List ℕ} (h1 : ∀ x ∈ a, 1 ≤ x)
    (h2 : ∀ x ∈ a.getLast?, 2 ≤ x) : HasSum (nestedTerm a.reverse) (multipleZeta a) := by
  refine (((Equiv.sigmaFiberEquiv (maxIndex (r := a.length))).hasSum_iff).mpr
    (summable_multipleZeta h1 h2).hasSum).sigma fun n => ?_
  simpa [List.ofFn_getElem] using hasSum_fibre (fun i : Fin a.length => a[i.1]) n

/-! ### The value at one -/

theorem polylogCoeff_div_pow : ∀ (u : List (Fin 2)) (k n : ℕ), u.getLast? ≠ some 0 →
    (u ≠ [] ∨ k = 0) → polylogCoeff u n / (n : ℝ) ^ k =
      (-1) ^ u.count 1 * nestedTerm (zetaArgsAux k u) n
  | [], k, n, _, h => by
    obtain rfl : k = 0 := h.resolve_left (by simp)
    simp [polylogCoeff, zetaArgsAux, nestedTerm]
  | c :: u, k, n, hl, _ => by
    have hl' : u.getLast? ≠ some 0 := by
      intro h; apply hl; simp [List.getLast?_cons, h]
    rw [polylogCoeff, zetaArgsAux]
    split_ifs with hc
    · have hu : u ≠ [] := by rintro rfl; simp [hc] at hl
      rw [div_div, ← pow_succ', polylogCoeff_div_pow u (k + 1) n hl' (.inl hu), hc,
        List.count_cons_of_ne (by decide)]
    · obtain rfl : c = 1 := Fin.eq_one_of_ne_zero c hc
      rw [nestedTerm, List.count_cons_self, pow_succ, div_div, ← pow_succ',
        sum_congr rfl fun m _ => (by simpa using polylogCoeff_div_pow u 0 m hl' (.inr rfl) :
          polylogCoeff u m = (-1) ^ u.count 1 * nestedTerm (zetaArgsAux 0 u) m), ← mul_sum]
      ring

theorem one_le_zetaArgsAux : ∀ (u : List (Fin 2)) (k : ℕ), ∀ x ∈ zetaArgsAux k u, 1 ≤ x
  | [], _, x, hx => by simp [zetaArgsAux] at hx
  | c :: u, k, x, hx => by
    rw [zetaArgsAux] at hx
    split_ifs at hx
    · exact one_le_zetaArgsAux u _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact one_le_zetaArgsAux u _ x hx

theorem le_head_zetaArgsAux : ∀ (u : List (Fin 2)) (k : ℕ),
    ∀ x ∈ (zetaArgsAux k u).head?, k + 1 ≤ x
  | [], _, x, hx => by simp [zetaArgsAux] at hx
  | c :: u, k, x, hx => by
    rw [zetaArgsAux] at hx
    split_ifs at hx
    · exact (Nat.le_succ _).trans (le_head_zetaArgsAux u _ x hx)
    · exact le_of_eq (by simpa using hx)

theorem one_le_zetaArgs (u : List (Fin 2)) : ∀ x ∈ zetaArgs u, 1 ≤ x := fun x hx =>
  one_le_zetaArgsAux u 0 x (List.mem_reverse.mp hx)

theorem two_le_getLast_zetaArgs {u : List (Fin 2)} (hu : IsConvergent u) :
    ∀ x ∈ (zetaArgs u).getLast?, 2 ≤ x := by
  intro x hx
  rw [zetaArgs, List.getLast?_reverse] at hx
  cases u with
  | nil => simp [zetaArgsAux] at hx
  | cons c u =>
    obtain rfl : c = 0 := by
      by_contra hc
      exact hu.1 (by simp [Fin.eq_one_of_ne_zero c hc])
    exact le_head_zetaArgsAux u 1 x (by simpa [zetaArgsAux] using hx)

theorem hasSum_polylogCoeff {u : List (Fin 2)} (hu : IsConvergent u) :
    HasSum (polylogCoeff u) ((-1) ^ u.count 1 * multipleZeta (zetaArgs u)) := by
  refine ((hasSum_nestedTerm (one_le_zetaArgs u) (two_le_getLast_zetaArgs hu)).mul_left
    _).congr_fun fun n => ?_
  rw [zetaArgs, List.reverse_reverse]
  simpa using polylogCoeff_div_pow u 0 n hu.2 (.inr rfl)

/-- At one the polylogarithm of a convergent word tends to its multiple zeta value, with the
sign `(-1)` to the number of `B`. -/
theorem tendsto_polylog {u : List (Fin 2)} (hu : IsConvergent u) :
    Tendsto (polylog u) (𝓝[<] 1) (𝓝 ((-1) ^ u.count 1 * multipleZeta (zetaArgs u))) :=
  Real.tendsto_tsum_powerSeries_nhdsWithin_lt (hasSum_polylogCoeff hu).tendsto_sum_nat

theorem tendsto_ofReal_polylog {u : List (Fin 2)} (hu : IsConvergent u) :
    Tendsto (fun t => (polylog u t : ℂ)) (𝓝[<] 1)
      (𝓝 ((-1 : ℂ) ^ u.count 1 * (multipleZeta (zetaArgs u) : ℂ))) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp (tendsto_polylog hu)

end Canon.FiniteType.KZ
