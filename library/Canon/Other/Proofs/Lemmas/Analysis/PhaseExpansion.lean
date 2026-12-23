import Canon.Other.Proofs.QuantumInvariant.AsymptoticExpansion
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Expansions along finitely many phases with one leading exponent

A sequence has a phase expansion of degree `D` when for every order it differs by the expected
error from `∑ᵢ exp (2πi k cᵢ) ∑ₗ A i l k ^ ((D - l) / 2)`. These expansions can be added,
regrouped, multiplied by series in `k ^ (-1/2)` and shifted in the level, and each gives a uniform
expansion whose exponents are half-integers.

## Main definitions

* `Canon.HasPhaseExpansion`: the expansion;
* `Canon.HasHalfPowerSeries`: a series in `k ^ (-1/2)`.

## Main results

* `Canon.HasPhaseExpansion.exists_hasUniformExpansion`: the expansion in normal form.
-/

noncomputable section

open Filter Asymptotics Finset
open scoped Topology

namespace Canon

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Z W : ℕ → ℂ} {c : ι → UnitAddCircle} {D : ℤ}
  {A : ι → ℕ → ℂ}

/-- The power `k ^ (x / 2)` of the level. -/
def halfPower (x : ℤ) (k : ℕ) : ℂ := (((k : ℝ) ^ ((x : ℝ) / 2) : ℝ) : ℂ)

/-- The terms of a phase expansion of order less than `N`. -/
def phasePartialSum (c : ι → UnitAddCircle) (D : ℤ) (A : ι → ℕ → ℂ) (N k : ℕ) : ℂ :=
  ∑ i, (AddCircle.toCircle (k • c i) : ℂ) * ∑ l ∈ range N, A i l * halfPower (D - l) k

/-- The sequence differs for every `N` from the terms of order less than `N` by
`O (k ^ ((D - N) / 2))`. -/
def HasPhaseExpansion (Z : ℕ → ℂ) (c : ι → UnitAddCircle) (D : ℤ) (A : ι → ℕ → ℂ) : Prop :=
  ∀ N : ℕ, (fun k => Z k - phasePartialSum c D A N k) =O[atTop] halfPower (D - N)

/-- The sequence has the asymptotic series `∑ₗ G l k ^ (-l / 2)`. -/
def HasHalfPowerSeries (g : ℕ → ℂ) (G : ℕ → ℂ) : Prop :=
  ∀ N : ℕ, (fun k => g k - ∑ l ∈ range N, G l * halfPower (-(l : ℤ)) k) =O[atTop]
    halfPower (-(N : ℤ))

theorem halfPower_add {x y : ℤ} {k : ℕ} (hk : 0 < k) :
    halfPower (x + y) k = halfPower x k * halfPower y k := by
  rw [halfPower, halfPower, halfPower, ← Complex.ofReal_mul,
    ← Real.rpow_add (by exact_mod_cast hk), Int.cast_add, add_div]

theorem isBigO_halfPower {x y : ℤ} (h : x ≤ y) : halfPower x =O[atTop] halfPower y := by
  refine .of_bound' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [halfPower, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hk') _)]
  exact Real.rpow_le_rpow_of_exponent_le hk' (by gcongr)

theorem isBigO_phase_mul (u : UnitAddCircle) (f : ℕ → ℂ) :
    (fun k : ℕ => (AddCircle.toCircle (k • u) : ℂ) * f k) =O[atTop] f :=
  .of_bound' (Eventually.of_forall fun k => by rw [norm_mul, Circle.norm_coe, one_mul])

theorem isBigO_halfPower_mul (x y : ℤ) :
    (fun k => halfPower x k * halfPower y k) =O[atTop] halfPower (x + y) :=
  EventuallyEq.isBigO <| by
    filter_upwards [eventually_gt_atTop 0] with k hk using (halfPower_add hk).symm

theorem HasPhaseExpansion.isBigO (h : HasPhaseExpansion Z c D A) : Z =O[atTop] halfPower D := by
  simpa [phasePartialSum] using h 0

theorem phasePartialSum_isBigO (N : ℕ) :
    phasePartialSum c D A N =O[atTop] halfPower D := by
  unfold phasePartialSum
  exact IsBigO.fun_sum fun i _ => (isBigO_phase_mul _ _).trans
    (IsBigO.fun_sum fun l _ => ((isBigO_halfPower (by omega)).const_mul_left _))

theorem HasPhaseExpansion.congr (h : HasPhaseExpansion Z c D A) (e : W =ᶠ[atTop] Z) :
    HasPhaseExpansion W c D A := fun N => by
  refine IsBigO.congr' (h N) ?_ EventuallyEq.rfl
  filter_upwards [e] with k hk using by rw [hk]

theorem hasPhaseExpansion_zero (c : ι → UnitAddCircle) (D : ℤ) :
    HasPhaseExpansion 0 c D 0 := fun N => by
  simp [phasePartialSum, isBigO_zero]

theorem HasPhaseExpansion.add {B : ι → ℕ → ℂ} (h : HasPhaseExpansion Z c D A)
    (h' : HasPhaseExpansion W c D B) : HasPhaseExpansion (Z + W) c D (A + B) := fun N => by
  refine ((h N).add (h' N)).congr_left fun k => ?_
  simp only [phasePartialSum, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  ring

theorem HasPhaseExpansion.sum {σ : Type*} (s : Finset σ) {Zs : σ → ℕ → ℂ}
    {As : σ → ι → ℕ → ℂ} (h : ∀ x ∈ s, HasPhaseExpansion (Zs x) c D (As x)) :
    HasPhaseExpansion (∑ x ∈ s, Zs x) c D (∑ x ∈ s, As x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasPhaseExpansion_zero c D
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (h x (mem_insert_self x s)).add (ih fun y hy => h y (mem_insert_of_mem hy))

/-- Phases are regrouped along a map of their indices. -/
theorem HasPhaseExpansion.regroup [DecidableEq κ] (h : HasPhaseExpansion Z c D A)
    {q : κ → UnitAddCircle} (e : ι → κ) (he : ∀ i, c i = q (e i)) :
    HasPhaseExpansion Z q D (fun j l => ∑ i ∈ univ with e i = j, A i l) := fun N => by
  refine (h N).congr_left fun k => ?_
  rw [phasePartialSum, phasePartialSum, ← sum_fiberwise univ e]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun i hi => by rw [he i, (mem_filter.1 hi).2], ← mul_sum, sum_comm]
  simp_rw [sum_mul]

/-- Phases whose coefficients vanish may be dropped: the others are regrouped along `q`. -/
theorem HasPhaseExpansion.exists_restrict [Nonempty κ] (h : HasPhaseExpansion Z c D A)
    (q : κ → UnitAddCircle) (hA : ∀ i, c i ∉ Set.range q → A i = 0) :
    ∃ B, HasPhaseExpansion Z q D B := by
  classical
  choose e he using fun i => show ∃ j, c i ∈ Set.range q → q j = c i from
    if hi : c i ∈ Set.range q then ⟨hi.choose, fun _ => hi.choose_spec⟩
    else ⟨Classical.arbitrary κ, fun hi' => absurd hi' hi⟩
  have h' : HasPhaseExpansion Z (fun i => q (e i)) D A := fun N => by
    refine (h N).congr_left fun k => ?_
    simp only [phasePartialSum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : c i ∈ Set.range q
    · rw [he i hi]
    · simp [hA i hi]
  exact ⟨_, h'.regroup e fun _ => rfl⟩

/-- The degree may be raised. -/
theorem HasPhaseExpansion.raise (h : HasPhaseExpansion Z c D A) (j : ℕ) :
    HasPhaseExpansion Z c (D + j) (fun i l => if l < j then 0 else A i (l - j)) := fun N => by
  rcases le_or_gt N j with hN | hN
  · have e : phasePartialSum c (D + j) (fun i l => if l < j then 0 else A i (l - j)) N = 0 := by
      ext k
      exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ <| sum_eq_zero fun l hl => by
        simp only [if_pos ((mem_range.1 hl).trans_le hN), zero_mul]
    simpa [e] using h.isBigO.trans (isBigO_halfPower (by omega))
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN.le
    refine ((h M).trans (isBigO_halfPower (by omega))).congr_left fun k => ?_
    simp only [phasePartialSum, sum_range_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_zero (s := range j) fun l hl => by rw [if_pos (mem_range.1 hl), zero_mul], zero_add]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    congr 2
    push_cast
    ring

/-- A sequence with a phase expansion times one with a series. -/
theorem HasPhaseExpansion.mul_series (h : HasPhaseExpansion Z c D A) {g G : ℕ → ℂ}
    (hg : HasHalfPowerSeries g G) :
    HasPhaseExpansion (fun k => g k * Z k) c D
      (fun i l => ∑ p ∈ antidiagonal l, G p.1 * A i p.2) := fun N => by
  have hg0 : g =O[atTop] halfPower 0 := by simpa using hg 0
  have h1 : (fun k => g k * (Z k - phasePartialSum c D A N k)) =O[atTop] halfPower (D - N) := by
    refine (hg0.mul (h N)).trans ((isBigO_halfPower_mul _ _).trans ?_)
    rw [zero_add]; exact isBigO_refl _ _
  have h2 : (fun k => (g k - ∑ l ∈ range N, G l * halfPower (-(l : ℤ)) k) *
      phasePartialSum c D A N k) =O[atTop] halfPower (D - N) := by
    refine ((hg N).mul (phasePartialSum_isBigO N)).trans ((isBigO_halfPower_mul _ _).trans ?_)
    exact isBigO_halfPower (by omega)
  have h3 : (fun k => (∑ l ∈ range N, G l * halfPower (-(l : ℤ)) k) * phasePartialSum c D A N k -
      phasePartialSum c D (fun i l => ∑ p ∈ antidiagonal l, G p.1 * A i p.2) N k)
      =O[atTop] halfPower (D - N) := by
    have e : ∀ᶠ k in atTop,
        (∑ l ∈ range N, G l * halfPower (-(l : ℤ)) k) * phasePartialSum c D A N k -
          phasePartialSum c D (fun i l => ∑ p ∈ antidiagonal l, G p.1 * A i p.2) N k =
        ∑ i, (AddCircle.toCircle (k • c i) : ℂ) *
          ∑ p ∈ (range N ×ˢ range N).filter (fun p => ¬ p.1 + p.2 < N),
            G p.1 * A i p.2 * halfPower (D - (p.1 + p.2 : ℕ)) k := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      simp only [phasePartialSum]
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← mul_sub]
      congr 1
      rw [sum_mul_sum, ← sum_product', sub_eq_iff_eq_add', ← sum_filter_add_sum_filter_not
        (range N ×ˢ range N) (fun p => p.1 + p.2 < N)]
      congr 1
      · simp_rw [sum_mul]
        rw [sum_sigma']
        refine sum_nbij' (fun p => ⟨p.1 + p.2, p⟩) (fun x => x.2) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp_all [mem_sigma, mem_antidiagonal]
        · rintro ⟨l, p⟩ hp
          simp only [mem_sigma, mem_range, mem_antidiagonal] at hp
          simp only [mem_filter, mem_product, mem_range]
          omega
        · intro p _; rfl
        · rintro ⟨l, p⟩ hp
          simp only [mem_sigma, mem_range, mem_antidiagonal] at hp
          simp [hp.2]
        · intro p _
          have e' : (D - (p.1 + p.2 : ℕ) : ℤ) = -(p.1 : ℤ) + (D - p.2) := by push_cast; ring
          rw [e', halfPower_add hk]
          ring
      · refine sum_congr rfl fun p _ => ?_
        have e' : (D - (p.1 + p.2 : ℕ) : ℤ) = -(p.1 : ℤ) + (D - p.2) := by push_cast; ring
        rw [e', halfPower_add hk]
        ring
    refine IsBigO.congr' ?_ (EventuallyEq.symm e) EventuallyEq.rfl
    exact IsBigO.fun_sum fun i _ => (isBigO_phase_mul _ _).trans <| IsBigO.fun_sum fun p hp =>
      (isBigO_halfPower (by simp only [mem_filter] at hp; omega)).const_mul_left _
  exact ((h1.add h2).add h3).congr_left fun k => by ring

/-- Multiplication by a power of the root of the level. -/
theorem HasPhaseExpansion.mul_halfPower (h : HasPhaseExpansion Z c D A) (x : ℤ) :
    HasPhaseExpansion (fun k => halfPower x k * Z k) c (x + D) A := fun N => by
  refine IsBigO.congr' (((isBigO_refl (halfPower x) atTop).mul (h N)).trans
    ((isBigO_halfPower_mul _ _).trans (isBigO_halfPower (by omega)))) ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [phasePartialSum, mul_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [add_sub_assoc, halfPower_add hk]
  ring

/-- The values at `1 / k` of a function analytic at zero have a series. -/
theorem exists_hasHalfPowerSeries {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∃ G, HasHalfPowerSeries (fun k => F ((k : ℂ)⁻¹)) G := by
  obtain ⟨p, hp⟩ := hF
  refine ⟨fun l => if Even l then p.coeff (l / 2) else 0, fun N => ?_⟩
  have ht : Tendsto (fun k : ℕ => ((k : ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have h1 : (fun k : ℕ => F (k : ℂ)⁻¹ - p.partialSum N (k : ℂ)⁻¹) =O[atTop]
      halfPower (-(2 * N : ℤ)) := by
    have := (hp.isBigO_sub_partialSum_pow N).comp_tendsto ht
    refine (by simpa [Function.comp_def] using this : _ =O[atTop] _).trans (.of_bound' ?_)
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [halfPower, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
    rw [abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ)),
      show (((-(2 * N : ℤ) : ℤ) : ℝ) / 2) = -(N : ℝ) by push_cast; ring,
      Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_natCast]
  have h2 : (fun k : ℕ => p.partialSum N (k : ℂ)⁻¹ -
      ∑ l ∈ range N, (if Even l then p.coeff (l / 2) else 0) * halfPower (-(l : ℤ)) k)
      =O[atTop] halfPower (-(N : ℤ)) := by
    have e : ∀ᶠ k : ℕ in atTop, p.partialSum N (k : ℂ)⁻¹ -
        ∑ l ∈ range N, (if Even l then p.coeff (l / 2) else 0) * halfPower (-(l : ℤ)) k =
        ∑ i ∈ (range N).filter (fun i => ¬ 2 * i < N), p.coeff i * halfPower (-(2 * i : ℤ)) k := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hi : ∀ i : ℕ, (p i fun _ => (k : ℂ)⁻¹) = p.coeff i * halfPower (-(2 * i : ℤ)) k := by
        clear h1
        intro i
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm, halfPower,
          show (((-(2 * i : ℤ) : ℤ) : ℝ) / 2) = -(i : ℝ) by push_cast; ring,
          Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_natCast]
        push_cast
        rw [inv_pow]
      rw [FormalMultilinearSeries.partialSum, sum_congr rfl fun i _ => hi i, sub_eq_iff_eq_add',
        ← sum_filter_add_sum_filter_not (range N) (fun i => 2 * i < N)]
      congr 1
      simp_rw [ite_mul, zero_mul]
      rw [← sum_filter]
      refine sum_nbij' (fun i => 2 * i) (fun l => l / 2) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_range] at hi ⊢
        exact ⟨hi.2, even_two_mul i⟩
      · intro l hl
        simp only [mem_filter, mem_range] at hl ⊢
        obtain ⟨⟨j, rfl⟩⟩ := hl.2, hl
        omega
      · intro i _; omega
      · intro l hl
        exact Nat.two_mul_div_two_of_even (mem_filter.1 hl).2
      · intro i _
        rw [Nat.mul_div_cancel_left i two_pos]
        push_cast; rfl
    refine IsBigO.congr' ?_ (EventuallyEq.symm e) EventuallyEq.rfl
    exact IsBigO.fun_sum fun i hi =>
      (isBigO_halfPower (by simp only [mem_filter] at hi; omega)).const_mul_left _
  exact ((h1.trans (isBigO_halfPower (by omega))).add h2).congr_left fun k => by ring

/-- The expansion at the shifted level. -/
theorem HasPhaseExpansion.comp_add (h : HasPhaseExpansion Z c D A) (n : ℕ) :
    ∃ B, HasPhaseExpansion (fun k => Z (k + n)) c D B := by
  have key : ∀ x : ℤ, ∃ G, HasHalfPowerSeries
      (fun k => (1 + (n : ℂ) * (k : ℂ)⁻¹) ^ ((x : ℂ) / 2)) G := fun x =>
    exists_hasHalfPowerSeries (F := fun t => (1 + (n : ℂ) * t) ^ ((x : ℂ) / 2)) <|
      AnalyticAt.cpow (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) analyticAt_const
        (by simp [Complex.one_mem_slitPlane])
  choose G hG using key
  refine ⟨fun i m => ∑ l ∈ range (m + 1),
    A i l * (AddCircle.toCircle (n • c i) : ℂ) * G (D - l) (m - l), fun N => ?_⟩
  have hsum : (fun k => phasePartialSum c D A N (k + n) - phasePartialSum c D
      (fun i m => ∑ l ∈ range (m + 1),
        A i l * (AddCircle.toCircle (n • c i) : ℂ) * G (D - l) (m - l)) N k)
      =O[atTop] halfPower (D - N) := by
    have e : ∀ᶠ k in atTop, phasePartialSum c D A N (k + n) - phasePartialSum c D
        (fun i m => ∑ l ∈ range (m + 1),
          A i l * (AddCircle.toCircle (n • c i) : ℂ) * G (D - l) (m - l)) N k =
        ∑ i, (AddCircle.toCircle (k • c i) : ℂ) * ∑ l ∈ range N,
          A i l * (AddCircle.toCircle (n • c i) : ℂ) * (halfPower (D - l) k *
            ((1 + (n : ℂ) * (k : ℂ)⁻¹) ^ (((D - l : ℤ) : ℂ) / 2) -
              ∑ j ∈ range (N - l), G (D - l) j * halfPower (-(j : ℤ)) k)) := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hp : ∀ x : ℤ, halfPower x (k + n) =
          halfPower x k * (1 + (n : ℂ) * (k : ℂ)⁻¹) ^ ((x : ℂ) / 2) := fun x => by
        have e1 : ((k + n : ℕ) : ℝ) = k * (1 + n / k) := by push_cast; field_simp
        rw [halfPower, halfPower, e1, Real.mul_rpow hk'.le (by positivity), Complex.ofReal_mul,
          Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ) / k)]
        push_cast
        rw [div_eq_mul_inv (n : ℂ)]
      simp only [phasePartialSum, add_nsmul, AddCircle.toCircle_add, Circle.coe_mul, hp]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← mul_sub]
      congr 1
      simp only [mul_sub, sum_sub_distrib, mul_sum, sum_mul]
      congr 1
      · exact sum_congr rfl fun l _ => by ring
      · rw [sum_sigma', sum_sigma']
        refine sum_nbij' (fun x => ⟨x.2, x.1 - x.2⟩) (fun x => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨m, l⟩ hx
          simp only [mem_sigma, mem_range] at hx ⊢
          omega
        · rintro ⟨l, j⟩ hx
          simp only [mem_sigma, mem_range] at hx ⊢
          omega
        · rintro ⟨m, l⟩ hx
          simp only [mem_sigma, mem_range] at hx
          simp only [Nat.add_sub_cancel' (Nat.le_of_lt_succ hx.2)]
        · rintro ⟨l, j⟩ _
          simp
        · rintro ⟨m, l⟩ hx
          simp only [mem_sigma, mem_range] at hx
          have e' : (D - m : ℤ) = (D - l) + -((m - l : ℕ) : ℤ) := by omega
          rw [e', halfPower_add hk]
          ring
    refine IsBigO.congr' ?_ (EventuallyEq.symm e) EventuallyEq.rfl
    refine IsBigO.fun_sum fun i _ => (isBigO_phase_mul _ _).trans <| IsBigO.fun_sum fun l hl => ?_
    refine IsBigO.const_mul_left ?_ _
    refine ((isBigO_refl _ _).mul (hG (D - l) (N - l))).trans ((isBigO_halfPower_mul _ _).trans
      (isBigO_halfPower ?_))
    simp only [mem_range] at hl
    omega
  have h1 : (fun k => Z (k + n) - phasePartialSum c D A N (k + n)) =O[atTop]
      halfPower (D - N) := by
    refine ((h N).comp_tendsto (tendsto_add_atTop_nat n)).trans ?_
    have hg := (hG (D - N) 0)
    simp only [range_zero, sum_empty, sub_zero, Nat.cast_zero, neg_zero] at hg
    refine IsBigO.congr' (((isBigO_refl (halfPower (D - N)) atTop).mul hg).trans
      ((isBigO_halfPower_mul _ _).trans (isBigO_halfPower (by omega)))) ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have e1 : ((k + n : ℕ) : ℝ) = k * (1 + n / k) := by push_cast; field_simp
    simp only [Function.comp_apply, halfPower]
    rw [e1, Real.mul_rpow hk'.le (by positivity), Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ) / k)]
    push_cast
    rw [div_eq_mul_inv (n : ℂ)]
  exact (h1.add hsum).congr_left fun k => by ring

/-- A phase expansion is a uniform expansion with half-integral exponents, each series factored
by its leading term, which may be zero. -/
theorem HasPhaseExpansion.exists_hasUniformExpansion {m : ℕ} {q : Fin (m + 1) → UnitAddCircle}
    {A : Fin (m + 1) → ℕ → ℂ} (h : HasPhaseExpansion Z q D A) :
    ∃ (d : Fin (m + 1) → ℝ) (b : Fin (m + 1) → ℂ) (a : Fin (m + 1) → ℕ → ℂ),
      (∀ j, ∃ i : ℤ, d j = (i : ℝ) / 2) ∧
        HasUniformExpansion Z q d fun j l ↦ if l = 0 then b j else b j * a j l := by
  classical
  -- The order of the first nonzero coefficient of each phase, and the least of them.
  let P : Fin (m + 1) → Prop := fun j => ∃ l, A j l ≠ 0
  let o : Fin (m + 1) → ℕ := fun j => if hj : P j then Nat.find hj else 0
  have ho : ∀ j, P j → A j (o j) ≠ 0 := fun j hj => by
    simp only [o, dif_pos hj]
    exact Nat.find_spec hj
  have hlt : ∀ j l, l < o j → A j l = 0 := fun j l hl => by
    by_cases hj : P j
    · simp only [o, dif_pos hj] at hl
      exact not_not.1 (Nat.find_min hj hl)
    · simp [o, dif_neg hj] at hl
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ j, P j → P j₀ ∧ o j₀ ≤ o j := by
    rcases (univ.filter P).eq_empty_or_nonempty with he | hne
    · exact ⟨0, fun j hj => absurd (mem_filter.2 ⟨mem_univ j, hj⟩) (he ▸ notMem_empty j)⟩
    · obtain ⟨j₀, h₀, hmin⟩ := exists_min_image _ o hne
      exact ⟨j₀, fun j hj => ⟨(mem_filter.1 h₀).2, hmin j (mem_filter.2 ⟨mem_univ j, hj⟩)⟩⟩
  let e : Fin (m + 1) → ℕ := fun j => if P j then o j else o j₀
  refine ⟨fun j => ((D - e j : ℤ) : ℝ) / 2, fun j => A j (e j),
    fun j l => A j (e j + l) / A j (e j), fun j => ⟨_, rfl⟩, fun L => ?_⟩
  have hcoef : ∀ j l, (if l = 0 then A j (e j) else A j (e j) * (A j (e j + l) / A j (e j))) =
      A j (e j + l) := fun j l => by
    by_cases hl : l = 0
    · simp [hl]
    · by_cases hj : P j
      · rw [if_neg hl, mul_div_cancel₀ _ (by simp only [e, if_pos hj]; exact ho j hj)]
      · simp only [P, ne_eq, not_exists, not_not] at hj
        simp [hl, hj]
  have hzero : ∀ j l, l < e j → A j l = 0 := fun j l hl => by
    by_cases hj : P j
    · exact hlt j l (by simpa [e, if_pos hj] using hl)
    · simp only [P, ne_eq, not_exists, not_not] at hj
      exact hj l
  have hmin : ∀ j, e j₀ ≤ e j := fun j => by
    by_cases hj : P j
    · simp only [e, if_pos hj, if_pos (hj₀ j hj).1]
      exact (hj₀ j hj).2
    · by_cases h₀ : P j₀ <;> simp [e, hj]
  have hsup : univ.sup' univ_nonempty (fun j => ((D - e j : ℤ) : ℝ) / 2) =
      ((D - e j₀ : ℤ) : ℝ) / 2 := by
    refine le_antisymm (sup'_le _ _ fun j _ => ?_) (le_sup' (fun j => ((D - e j : ℤ) : ℝ) / 2)
      (mem_univ j₀))
    gcongr
    exact hmin j
  rw [hsup]
  have hpow : ∀ k : ℕ, ((k : ℝ) ^ (((D - e j₀ : ℤ) : ℝ) / 2 - ((L : ℝ) + 1) / 2) : ℝ) =
      (k : ℝ) ^ (((D - (e j₀ + L + 1 : ℕ) : ℤ) : ℝ) / 2) := fun k => by
    congr 1; push_cast; ring
  simp only [hpow]
  suffices hs : (fun k => Z k - expansionPartialSum q (fun j => ((D - e j : ℤ) : ℝ) / 2)
      (fun j l => if l = 0 then A j (e j) else A j (e j) * (A j (e j + l) / A j (e j))) L k)
      =O[atTop] halfPower (D - (e j₀ + L + 1 : ℕ)) from hs.trans <| .of_bound' <|
    Eventually.of_forall fun k => by
      simp only [halfPower, Complex.norm_real, le_refl]
  set N := ∑ j, (e j + L + 1) with hN
  have hle : ∀ j, e j + L + 1 ≤ N := fun j =>
    single_le_sum (f := fun j => e j + L + 1) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h1 : (fun k => phasePartialSum q D A N k - expansionPartialSum q
      (fun j => ((D - e j : ℤ) : ℝ) / 2)
      (fun j l => if l = 0 then A j (e j) else A j (e j) * (A j (e j + l) / A j (e j))) L k)
      =O[atTop] halfPower (D - (e j₀ + L + 1 : ℕ)) := by
    have he : ∀ᶠ k in atTop, phasePartialSum q D A N k - expansionPartialSum q
        (fun j => ((D - e j : ℤ) : ℝ) / 2)
        (fun j l => if l = 0 then A j (e j) else A j (e j) * (A j (e j + l) / A j (e j))) L k =
        ∑ j, (AddCircle.toCircle (k • q j) : ℂ) *
          ∑ l ∈ Ico (e j + (L + 1)) N, A j l * halfPower (D - l) k := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      simp only [phasePartialSum, expansionPartialSum, hcoef]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← mul_sub]
      congr 1
      rw [← sum_range_add_sum_Ico _ (show e j + (L + 1) ≤ N by have := hle j; omega),
        sum_range_add, sum_eq_zero fun l hl => by rw [hzero j l (mem_range.1 hl), zero_mul],
        zero_add, mul_sum, add_sub_right_comm, add_eq_right, sub_eq_zero]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_left_comm, halfPower, ← Complex.ofReal_mul, ← Real.rpow_add hk']
      congr 3
      push_cast
      ring
    refine IsBigO.congr' ?_ (EventuallyEq.symm he) EventuallyEq.rfl
    exact IsBigO.fun_sum fun j _ => (isBigO_phase_mul _ _).trans <| IsBigO.fun_sum fun l hl =>
      (isBigO_halfPower (by have := hmin j; simp only [mem_Ico] at hl; omega)).const_mul_left _
  refine (((h N).trans (isBigO_halfPower ?_)).add h1).congr_left fun k => by ring
  have := hle j₀
  omega

end Canon

end
