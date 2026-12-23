/-
The Sobolev embedding of the class L^2_1 in L^4 on the flat torus of dimension three, by Fourier
series, and integration by parts for a product of three functions of class L^2_1.
-/
import Canon.Lemmas.Manifold.TorusSobolevFourier
import Canon.Lemmas.Manifold.TorusProductRule
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# The Sobolev embedding `L²_1 ⊆ L⁴` on the flat torus of dimension three

A function of Sobolev class `L²_1` (`Manifold.MemFrameL2Sobolev`, for the coordinate frame) on the
flat torus `ℝ³ / ℤ³` is of class `L⁴`.  The proof is on the Fourier side.  For a trigonometric
polynomial `P = ∑ m ∈ F, a m * torusPhase m`, Parseval's identity for `P²` gives
`∫ |P|⁴ = ∑ n, |c n|²` with `c n = ∑ m, a m * a (n - m)`, and a weighted Young inequality bounds
this by `K (∑ m ∈ F, (1 + |m|²) |a m|²)²`, where `K = ∑ (1 + |m|²)⁻²` converges over `ℤ³`.  The
partial sums of the Fourier series of a square integrable function converge to it almost
everywhere along a sequence of finite sets, and Fatou's lemma carries the estimate to every
function with `∑ (1 + |m|²) |f̂ m|² < ∞`.  Applied to the differences, the estimate shows that
the partial sums converge in `L⁴`.

As an application, integration by parts holds for a product of three functions of class `L²_1`:
`∫ a (dp q + p dq) = -∫ da (p q)`, although `p q` is not of class `L²_1` in general.

## Main results

* `Manifold.FlatTorus.mFourierCoeff_torusPhase`, `Manifold.FlatTorus.mFourierCoeff_sum_torusPhase`,
  `Manifold.FlatTorus.mFourierCoeff_sum_torusPhase_mul`: the Fourier coefficients of characters,
  of trigonometric polynomials and of their products with integrable functions.
* `Manifold.FlatTorus.summable_sq_sum_mul_and_tsum_le`: the weighted Young inequality.
* `Manifold.FlatTorus.summable_inv_one_add_sum_sq_sq`: the family `(1 + |m|²)⁻²` is summable
  over `ℤ³`.
* `Manifold.FlatTorus.exists_seq_tendsto_ae_sum_torusPhase`: almost everywhere convergence of
  the Fourier series of a square integrable function along a sequence of finite sets.
* `Manifold.FlatTorus.memLp_four_and_integral_norm_pow_four_le`: the Sobolev inequality
  `∫ |f|⁴ ≤ K (∑ (1 + |m|²) |f̂ m|²)²` on the flat torus of dimension three.
* `Manifold.FlatTorus.memLp_four_of_memFrameL2Sobolev_one`,
  `Manifold.FlatTorus.memLp_four_of_memFrameL2Sobolev_one_real`: functions of class `L²_1` on the
  flat torus of dimension three are of class `L⁴`.
* `Manifold.FlatTorus.tendsto_eLpNorm_four_sub_sum_torusPhase`: the Fourier series of such a
  function converges to it in `L⁴`.
* `Manifold.FlatTorus.enorm_integral_mul_mul_le`: Hölder's inequality for the integral of a
  product of three functions, with the exponents `4`, `2`, `4`.
* `Manifold.FlatTorus.integral_mul_deriv_mul_eq_neg`,
  `Manifold.FlatTorus.integral_mul_deriv_mul_eq_neg_complex`: integration by parts for a product
  of three functions of class `L²_1`.
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal Real ComplexConjugate

noncomputable section

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The Fourier coefficients of a character: the coefficient of index `n` of the character of
frequency `m` is `1` if `n = m` and `0` otherwise. -/
theorem mFourierCoeff_torusPhase (m n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusPhase (d := d) m) n = if n = m then 1 else 0 := by
  have h1 := UnitAddTorus.mFourierBasis_repr (UnitAddTorus.mFourierLp 2 m) n
  have h2 := UnitAddTorus.mFourierCoeff_toLp (UnitAddTorus.mFourier m) n
  have h3 : UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierLp 2 m) =
      lp.single 2 m (1 : ℂ) := by
    rw [← UnitAddTorus.coe_mFourierBasis]
    exact UnitAddTorus.mFourierBasis.repr_self m
  rw [h3] at h1
  have h4 : UnitAddTorus.mFourierCoeff (torusPhase (d := d) m) n =
      UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) n := rfl
  rw [h4, ← h2, ← h1, lp.single_apply]
  by_cases h : n = m
  · subst h
    simp
  · simp [h]

/-- The Fourier coefficients of a trigonometric polynomial. -/
theorem mFourierCoeff_sum_torusPhase (F : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => ∑ m ∈ F, a m * torusPhase m q) n =
      if n ∈ F then a n else 0 := by
  rw [mFourierCoeff_eq_integral_haar]
  have h1 : (fun q : FlatTorus d => torusPhase (-n) q * ∑ m ∈ F, a m * torusPhase m q) =
      fun q : FlatTorus d => ∑ m ∈ F, a m * (torusPhase (-n) q * torusPhase m q) := by
    funext q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h1, integral_finsetSum]
  · have h2 : ∀ m ∈ F, ∫ q, a m * (torusPhase (-n) q * torusPhase m q) ∂haar d =
        if n = m then a m else 0 := by
      intro m _
      rw [integral_const_mul, ← mFourierCoeff_eq_integral_haar, mFourierCoeff_torusPhase]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
  · intro m _
    exact ((memLp_haar_of_continuous ((continuous_torusPhase (-n)).mul
      (continuous_torusPhase m)) 1).integrable le_rfl).const_mul _

/-- The Fourier coefficients of the product of a trigonometric polynomial and an integrable
function. -/
theorem mFourierCoeff_sum_torusPhase_mul (F : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    {u : FlatTorus d → ℂ} (hu : Integrable u (haar d)) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun q : FlatTorus d => (∑ m ∈ F, a m * torusPhase m q) * u q) n =
      ∑ m ∈ F, a m * UnitAddTorus.mFourierCoeff u (n - m) := by
  rw [mFourierCoeff_eq_integral_haar]
  have h1 : (fun q : FlatTorus d => torusPhase (-n) q * ((∑ m ∈ F, a m * torusPhase m q) * u q)) =
      fun q : FlatTorus d => ∑ m ∈ F, a m * (torusPhase (-n) q * (torusPhase m q * u q)) := by
    funext q
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h1, integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, ← mFourierCoeff_eq_integral_haar, mFourierCoeff_torusPhase_mul]
  · intro m _
    exact (integrable_torusPhase_mul (integrable_torusPhase_mul hu m) (-n)).const_mul _

/-- A weighted Young inequality for finitely supported families.  Let `V` be a square summable
positive weight on a commutative group, `W` its inverse, and `a` a family of nonnegative numbers.
Then the self-convolution `c n = ∑ m ∈ F, a m * a (n - m)` of the restriction of `a` to a finite
set `F` is square summable, with `∑ c² ≤ (∑ V²) (∑ m ∈ F, W m * a m ^ 2)²`. -/
theorem summable_sq_sum_mul_and_tsum_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) {a V W : G → ℝ} (ha : ∀ m, 0 ≤ a m) (hV : ∀ m, 0 < V m)
    (hWV : ∀ m, W m * V m = 1) (hs : Summable fun m => V m ^ 2) :
    (Summable fun n => (∑ m ∈ F, a m * if n - m ∈ F then a (n - m) else 0) ^ 2) ∧
      ∑' n, (∑ m ∈ F, a m * if n - m ∈ F then a (n - m) else 0) ^ 2 ≤
        (∑' m, V m ^ 2) * (∑ m ∈ F, W m * a m ^ 2) ^ 2 := by
  have hW : ∀ m, 0 < W m := fun m => by
    have h1 := hWV m
    have h2 := hV m
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hg0 : ∀ m, 0 ≤ W m * a m ^ 2 := fun m => mul_nonneg (hW m).le (sq_nonneg _)
  have hc0 : ∀ n, 0 ≤ ∑ m ∈ F, a m * if n - m ∈ F then a (n - m) else 0 := fun n =>
    Finset.sum_nonneg fun m _ => mul_nonneg (ha m) (by split_ifs <;> simp [ha])
  -- the convolution is bounded by that of `W a²` and `V`
  have h1 : ∀ n, ∑ m ∈ F, a m * (if n - m ∈ F then a (n - m) else 0) ≤
      ∑ m ∈ F, W m * a m ^ 2 * V (n - m) := by
    intro n
    have e1 : ∑ m ∈ F, a m * (if n - m ∈ F then a (n - m) else 0) =
        ∑ m ∈ F.filter (fun m => n - m ∈ F), a m * a (n - m) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    have e2 : ∑ m ∈ F.filter (fun m => n - m ∈ F), W (n - m) * a (n - m) ^ 2 * V m =
        ∑ m ∈ F.filter (fun m => n - m ∈ F), W m * a m ^ 2 * V (n - m) := by
      refine Finset.sum_nbij' (fun m => n - m) (fun m => n - m) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.2, by rw [sub_sub_cancel]; exact hm.1⟩
      · intro m hm
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.2, by rw [sub_sub_cancel]; exact hm.1⟩
      · intro m _
        exact sub_sub_cancel n m
      · intro m _
        exact sub_sub_cancel n m
      · intro m _
        rw [sub_sub_cancel]
    have e3 : ∀ m, a m * a (n - m) ≤
        (W m * a m ^ 2 * V (n - m) + W (n - m) * a (n - m) ^ 2 * V m) / 2 := by
      intro m
      have ht : 0 < W m * V (n - m) := mul_pos (hW m) (hV _)
      have hts : W m * V (n - m) * (W (n - m) * V m) = 1 := by
        calc W m * V (n - m) * (W (n - m) * V m)
            = (W m * V m) * (W (n - m) * V (n - m)) := by ring
          _ = 1 := by rw [hWV, hWV, one_mul]
      have hsq := mul_nonneg ht.le (sq_nonneg (a m - W (n - m) * V m * a (n - m)))
      have hexp : W m * V (n - m) * (a m - W (n - m) * V m * a (n - m)) ^ 2 =
          W m * a m ^ 2 * V (n - m) -
            2 * (W m * V (n - m) * (W (n - m) * V m)) * (a m * a (n - m)) +
            (W m * V (n - m) * (W (n - m) * V m)) * (W (n - m) * a (n - m) ^ 2 * V m) := by
        ring
      rw [hexp, hts] at hsq
      linarith
    calc ∑ m ∈ F, a m * (if n - m ∈ F then a (n - m) else 0)
        = ∑ m ∈ F.filter (fun m => n - m ∈ F), a m * a (n - m) := e1
      _ ≤ ∑ m ∈ F.filter (fun m => n - m ∈ F),
            (W m * a m ^ 2 * V (n - m) + W (n - m) * a (n - m) ^ 2 * V m) / 2 :=
          Finset.sum_le_sum fun m _ => e3 m
      _ = ∑ m ∈ F.filter (fun m => n - m ∈ F), W m * a m ^ 2 * V (n - m) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, e2]
          ring
      _ ≤ ∑ m ∈ F, W m * a m ^ 2 * V (n - m) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun m _ _ => mul_nonneg (hg0 m) (hV _).le
  -- Cauchy-Schwarz
  have h2 : ∀ n, (∑ m ∈ F, W m * a m ^ 2 * V (n - m)) ^ 2 ≤
      (∑ m ∈ F, W m * a m ^ 2) * ∑ m ∈ F, W m * a m ^ 2 * V (n - m) ^ 2 := by
    intro n
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun m _ => hg0 m)
      (fun m _ => mul_nonneg (hg0 m) (sq_nonneg _)) (fun m _ => le_of_eq ?_)
    ring
  -- summation over `n`
  have hsm : ∀ m, Summable fun n => V (n - m) ^ 2 := fun m =>
    ((Equiv.subRight m).summable_iff (f := fun n => V n ^ 2)).2 hs
  have htm : ∀ m, ∑' n, V (n - m) ^ 2 = ∑' n, V n ^ 2 := fun m =>
    (Equiv.subRight m).tsum_eq (fun n => V n ^ 2)
  have hs3 : ∀ m ∈ F, Summable fun n => W m * a m ^ 2 * V (n - m) ^ 2 := fun m _ =>
    (hsm m).mul_left _
  have hsum3 : Summable fun n => ∑ m ∈ F, W m * a m ^ 2 * V (n - m) ^ 2 := summable_sum hs3
  have ht3 : ∑' n, ∑ m ∈ F, W m * a m ^ 2 * V (n - m) ^ 2 =
      (∑ m ∈ F, W m * a m ^ 2) * ∑' n, V n ^ 2 := by
    rw [Summable.tsum_finsetSum hs3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(hsm m).tsum_mul_left, htm]
  have hle : ∀ n, (∑ m ∈ F, a m * if n - m ∈ F then a (n - m) else 0) ^ 2 ≤
      (∑ m ∈ F, W m * a m ^ 2) * ∑ m ∈ F, W m * a m ^ 2 * V (n - m) ^ 2 := fun n =>
    (pow_le_pow_left₀ (hc0 n) (h1 n) 2).trans (h2 n)
  have hsum4 : Summable fun n =>
      (∑ m ∈ F, W m * a m ^ 2) * ∑ m ∈ F, W m * a m ^ 2 * V (n - m) ^ 2 := hsum3.mul_left _
  have hsumc : Summable fun n => (∑ m ∈ F, a m * if n - m ∈ F then a (n - m) else 0) ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hle hsum4
  refine ⟨hsumc, ?_⟩
  calc ∑' n, (∑ m ∈ F, a m * if n - m ∈ F then a (n - m) else 0) ^ 2
      ≤ ∑' n, (∑ m ∈ F, W m * a m ^ 2) * ∑ m ∈ F, W m * a m ^ 2 * V (n - m) ^ 2 :=
        hsumc.tsum_le_tsum hle hsum4
    _ = (∑' m, V m ^ 2) * (∑ m ∈ F, W m * a m ^ 2) ^ 2 := by
        rw [hsum3.tsum_mul_left, ht3]
        ring

/-- The family `(1 + |m|²)⁻²` is summable over `m ∈ ℤ³`, where `|m|² = ∑ j, (m j)²`. -/
theorem summable_inv_one_add_sum_sq_sq :
    Summable fun m : Fin 3 → ℤ => ((1 + ∑ j, (m j : ℝ) ^ 2)⁻¹) ^ 2 := by
  set L : Submodule ℤ (Fin 3 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))
    with hL
  have hrank : Module.finrank ℤ L = 3 := by
    rw [ZLattice.rank ℝ L]
    simp
  have h1 : Summable fun z : L => ‖z‖⁻¹ ^ 4 :=
    ZLattice.summable_norm_pow_inv L 4 (by rw [hrank]; norm_num)
  have hmem : ∀ m : Fin 3 → ℤ, (fun j => (m j : ℝ)) ∈ L := by
    intro m
    rw [hL, (Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ]
    intro i
    exact ⟨m i, by simp⟩
  have hinj : Function.Injective fun m : Fin 3 → ℤ => (⟨fun j => (m j : ℝ), hmem m⟩ : L) := by
    intro m m' h
    have h' : (fun j => (m j : ℝ)) = fun j => (m' j : ℝ) := congrArg Subtype.val h
    funext j
    exact Int.cast_injective (congrFun h' j)
  have h2 : Summable fun m : Fin 3 → ℤ => ‖(⟨fun j => (m j : ℝ), hmem m⟩ : L)‖⁻¹ ^ 4 :=
    h1.comp_injective hinj
  have h3 : Summable fun m : Fin 3 → ℤ => ‖(⟨fun j => (m j : ℝ), hmem m⟩ : L)‖⁻¹ ^ 4 +
      if m = 0 then (1 : ℝ) else 0 := h2.add (hasSum_ite_eq (0 : Fin 3 → ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_) h3
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [if_neg hm, add_zero]
    have hS : 0 ≤ ∑ j, (m j : ℝ) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hnorm : ‖(⟨fun j => (m j : ℝ), hmem m⟩ : L)‖ = ‖fun j : Fin 3 => (m j : ℝ)‖ := rfl
    have hle : ‖fun j : Fin 3 => (m j : ℝ)‖ ≤ Real.sqrt (∑ j, (m j : ℝ) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (m j : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    have hpos : 0 < ‖fun j : Fin 3 => (m j : ℝ)‖ := by
      rw [norm_pos_iff]
      intro h0
      refine hm (funext fun j => ?_)
      have hj : (m j : ℝ) = 0 := congrFun h0 j
      exact Int.cast_eq_zero.1 hj
    have hsq : ‖fun j : Fin 3 => (m j : ℝ)‖ ^ 2 ≤ 1 + ∑ j, (m j : ℝ) ^ 2 := by
      have h4 := pow_le_pow_left₀ hpos.le hle 2
      rw [Real.sq_sqrt hS] at h4
      linarith
    rw [hnorm]
    have h5 : (1 + ∑ j, (m j : ℝ) ^ 2)⁻¹ ≤ (‖fun j : Fin 3 => (m j : ℝ)‖ ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hsq
    have h6 : ‖fun j : Fin 3 => (m j : ℝ)‖⁻¹ ^ 4 =
        ((‖fun j : Fin 3 => (m j : ℝ)‖ ^ 2)⁻¹) ^ 2 := by
      rw [inv_pow, inv_pow, ← pow_mul]
    rw [h6]
    exact pow_le_pow_left₀ (by positivity) h5 2

/-- The `L⁴` norm of a function of class `L⁴` as the fourth root of the integral of the fourth
power of its norm. -/
theorem eLpNorm_four_eq_ofReal {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 4 μ) :
    eLpNorm f 4 μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ 4 ∂μ) ^ (4⁻¹ : ℝ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4]
  congr 3
  funext x
  exact Real.rpow_ofNat _ 4

/-- A bound of the integral of the fourth power of the norm by `C` bounds the `L⁴` norm by the
fourth root of `C`. -/
theorem eLpNorm_four_le_of_integral_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 4 μ) {C : ℝ} (h : ∫ x, ‖f x‖ ^ 4 ∂μ ≤ C) :
    eLpNorm f 4 μ ≤ ENNReal.ofReal (C ^ (4⁻¹ : ℝ)) := by
  rw [eLpNorm_four_eq_ofReal hf]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun x => by positivity) h
    (by norm_num))

/-- Conversely a bound of the `L⁴` norm by the fourth root of `C ≥ 0` bounds the integral of the
fourth power of the norm by `C`, and the function is of class `L⁴` if it is measurable. -/
theorem integral_le_of_eLpNorm_four_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hm : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm f 4 μ ≤ ENNReal.ofReal (C ^ (4⁻¹ : ℝ))) :
    MemLp f 4 μ ∧ ∫ x, ‖f x‖ ^ 4 ∂μ ≤ C := by
  have hf : MemLp f 4 μ := ⟨hm, h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hf, ?_⟩
  rw [eLpNorm_four_eq_ofReal hf] at h
  have h1 := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hC _)).1 h
  exact (Real.rpow_le_rpow_iff (integral_nonneg fun x => by positivity) hC (by norm_num)).1 h1

/-- The Fourier series of a square integrable function on a product of circles converges to it
almost everywhere along a suitable sequence of finite sets of frequencies which exhausts `ℤᵈ`. -/
theorem exists_seq_tendsto_ae_sum_mFourier {f : UnitAddTorus (Fin d) → ℂ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ∃ F : ℕ → Finset (Fin d → ℤ), Tendsto F atTop atTop ∧
      ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin d))),
        Tendsto (fun N => ∑ m ∈ F N, UnitAddTorus.mFourierCoeff f m * UnitAddTorus.mFourier m t)
          atTop (𝓝 (f t)) := by
  have h := UnitAddTorus.hasSum_mFourier_series_L2 (hf.toLp f)
  obtain ⟨G, hG⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset (Fin d → ℤ)))
  have h0 : Tendsto (fun s : Finset (Fin d → ℤ) => ∑ i ∈ s,
      UnitAddTorus.mFourierCoeff (hf.toLp f) i • UnitAddTorus.mFourierLp 2 i) atTop
      (𝓝 (hf.toLp f)) := h
  have h1 : Tendsto (fun N => ∑ i ∈ G N, UnitAddTorus.mFourierCoeff (hf.toLp f) i •
      UnitAddTorus.mFourierLp 2 i) atTop (𝓝 (hf.toLp f)) := h0.comp hG
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  refine ⟨G ∘ ns, hG.comp hns.tendsto_atTop, ?_⟩
  have hco : ∀ i : Fin d → ℤ, UnitAddTorus.mFourierCoeff (hf.toLp f) i =
      UnitAddTorus.mFourierCoeff f i := by
    intro i
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
  have hcoe : ∀ s : Finset (Fin d → ℤ),
      ((∑ i ∈ s, UnitAddTorus.mFourierCoeff (hf.toLp f) i • UnitAddTorus.mFourierLp 2 i :
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ)
        =ᵐ[(volume : Measure (UnitAddTorus (Fin d)))]
      fun t => ∑ m ∈ s, UnitAddTorus.mFourierCoeff f m * UnitAddTorus.mFourier m t := by
    intro s
    have e1 : (∑ i ∈ s, UnitAddTorus.mFourierCoeff (hf.toLp f) i • UnitAddTorus.mFourierLp 2 i :
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) =
        ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
          (∑ i ∈ s, UnitAddTorus.mFourierCoeff f i • UnitAddTorus.mFourier i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hco i]
    rw [e1]
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
      (volume : Measure (UnitAddTorus (Fin d)))
      (∑ i ∈ s, UnitAddTorus.mFourierCoeff f i • UnitAddTorus.mFourier i)] with t ht
    rw [ht, ContinuousMap.coe_sum, Finset.sum_apply]
    rfl
  filter_upwards [hae, ae_all_iff.2 fun k => hcoe (G (ns k)), hf.coeFn_toLp] with t ht hall hft
  rw [← hft]
  refine ht.congr fun k => ?_
  exact hall k

/-- The Fourier series of a square integrable function on the flat torus converges to it almost
everywhere along a suitable sequence of finite sets of frequencies which exhausts `ℤᵈ`. -/
theorem exists_seq_tendsto_ae_sum_torusPhase {f : FlatTorus d → ℂ} (hf : MemLp f 2 (haar d)) :
    ∃ F : ℕ → Finset (Fin d → ℤ), Tendsto F atTop atTop ∧ ∀ᵐ q ∂haar d,
      Tendsto (fun N => ∑ m ∈ F N, UnitAddTorus.mFourierCoeff f m * torusPhase m q) atTop
        (𝓝 (f q)) :=
  exists_seq_tendsto_ae_sum_mFourier (f := f) hf

/-- **The `L⁴` estimate for trigonometric polynomials** on the flat torus of dimension three:
`∫ |P|⁴ ≤ K (∑ m ∈ F, (1 + |m|²) |a m|²)²` for `P = ∑ m ∈ F, a m * torusPhase m`, where
`K = ∑ (1 + |m|²)⁻²` over `ℤ³`. -/
theorem integral_norm_pow_four_sum_torusPhase_le (F : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → ℂ) :
    ∫ q, ‖∑ m ∈ F, a m * torusPhase m q‖ ^ 4 ∂haar 3 ≤
      (∑' m : Fin 3 → ℤ, ((1 + ∑ j, (m j : ℝ) ^ 2)⁻¹) ^ 2) *
        (∑ m ∈ F, (1 + ∑ j, (m j : ℝ) ^ 2) * ‖a m‖ ^ 2) ^ 2 := by
  have hPc : Continuous fun q : FlatTorus 3 => ∑ m ∈ F, a m * torusPhase m q :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_torusPhase m)
  have hPP : MemLp (fun q : FlatTorus 3 => (∑ m ∈ F, a m * torusPhase m q) *
      ∑ m ∈ F, a m * torusPhase m q) 2 (haar 3) := memLp_haar_of_continuous (hPc.mul hPc) 2
  have hpars := hasSum_conj_mFourierCoeff_mul hPP hPP
  have hc : ∀ n : Fin 3 → ℤ, UnitAddTorus.mFourierCoeff (fun q : FlatTorus 3 =>
      (∑ m ∈ F, a m * torusPhase m q) * ∑ m ∈ F, a m * torusPhase m q) n =
      ∑ m ∈ F, a m * if n - m ∈ F then a (n - m) else 0 := by
    intro n
    rw [mFourierCoeff_sum_torusPhase_mul F a ((memLp_haar_of_continuous hPc 1).integrable le_rfl) n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mFourierCoeff_sum_torusPhase]
  have hfun : (fun n : Fin 3 → ℤ => (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff
      (fun q : FlatTorus 3 => (∑ m ∈ F, a m * torusPhase m q) *
        ∑ m ∈ F, a m * torusPhase m q) n) * UnitAddTorus.mFourierCoeff
      (fun q : FlatTorus 3 => (∑ m ∈ F, a m * torusPhase m q) *
        ∑ m ∈ F, a m * torusPhase m q) n) = fun n : Fin 3 → ℤ =>
      ((‖∑ m ∈ F, a m * if n - m ∈ F then a (n - m) else 0‖ ^ 2 : ℝ) : ℂ) := by
    funext n
    rw [hc n, Complex.conj_mul']
    push_cast
    rfl
  have hint : ∫ q, (starRingEnd ℂ) ((∑ m ∈ F, a m * torusPhase m q) *
      ∑ m ∈ F, a m * torusPhase m q) * ((∑ m ∈ F, a m * torusPhase m q) *
      ∑ m ∈ F, a m * torusPhase m q) ∂haar 3 =
      ((∫ q, ‖∑ m ∈ F, a m * torusPhase m q‖ ^ 4 ∂haar 3 : ℝ) : ℂ) := by
    have key : ∀ z : ℂ, (starRingEnd ℂ) (z * z) * (z * z) = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
      intro z
      rw [Complex.conj_mul', norm_mul]
      push_cast
      ring
    exact (integral_congr_ae (ae_of_all _ fun q => key _)).trans integral_ofReal
  rw [hfun, hint] at hpars
  have hreal : HasSum (fun n : Fin 3 → ℤ =>
      ‖∑ m ∈ F, a m * if n - m ∈ F then a (n - m) else 0‖ ^ 2)
      (∫ q, ‖∑ m ∈ F, a m * torusPhase m q‖ ^ 4 ∂haar 3) := Complex.hasSum_ofReal.1 hpars
  have hW : ∀ m : Fin 3 → ℤ, 0 < 1 + ∑ j, (m j : ℝ) ^ 2 := fun m =>
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => sq_nonneg _)
  obtain ⟨hs, hle⟩ := summable_sq_sum_mul_and_tsum_le F (a := fun m => ‖a m‖)
    (V := fun m : Fin 3 → ℤ => (1 + ∑ j, (m j : ℝ) ^ 2)⁻¹)
    (W := fun m : Fin 3 → ℤ => 1 + ∑ j, (m j : ℝ) ^ 2) (fun m => norm_nonneg _)
    (fun m => inv_pos.2 (hW m)) (fun m => mul_inv_cancel₀ (hW m).ne')
    summable_inv_one_add_sum_sq_sq
  rw [← hreal.tsum_eq]
  refine (hreal.summable.tsum_le_tsum (fun n => ?_) hs).trans hle
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
  refine Finset.sum_le_sum fun m _ => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  split_ifs <;> simp

/-- **The Sobolev inequality on the flat torus of dimension three, in Fourier coefficients.**
A square integrable complex function `f` with `∑ (1 + |m|²) |f̂ m|² < ∞` is of class `L⁴`, and
`∫ |f|⁴ ≤ K (∑ (1 + |m|²) |f̂ m|²)²` with `K = ∑ (1 + |m|²)⁻²` over `ℤ³`. -/
theorem memLp_four_and_integral_norm_pow_four_le {f : FlatTorus 3 → ℂ} (hf : MemLp f 2 (haar 3))
    (hs : Summable fun m : Fin 3 → ℤ =>
      (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) :
    MemLp f 4 (haar 3) ∧ ∫ q, ‖f q‖ ^ 4 ∂haar 3 ≤
      (∑' m : Fin 3 → ℤ, ((1 + ∑ j, (m j : ℝ) ^ 2)⁻¹) ^ 2) *
        (∑' m : Fin 3 → ℤ,
          (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) ^ 2 := by
  obtain ⟨F, -, hae⟩ := exists_seq_tendsto_ae_sum_torusPhase hf
  have hW : ∀ m : Fin 3 → ℤ, 0 ≤ 1 + ∑ j, (m j : ℝ) ^ 2 := fun m =>
    add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hterm : ∀ m : Fin 3 → ℤ,
      0 ≤ (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2 := fun m =>
    mul_nonneg (hW m) (sq_nonneg _)
  have hK0 : 0 ≤ ∑' m : Fin 3 → ℤ, ((1 + ∑ j, (m j : ℝ) ^ 2)⁻¹) ^ 2 :=
    tsum_nonneg fun m => sq_nonneg _
  have hC : 0 ≤ (∑' m : Fin 3 → ℤ, ((1 + ∑ j, (m j : ℝ) ^ 2)⁻¹) ^ 2) *
      (∑' m : Fin 3 → ℤ,
        (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) ^ 2 :=
    mul_nonneg hK0 (sq_nonneg _)
  have hc : ∀ N, Continuous fun q : FlatTorus 3 =>
      ∑ m ∈ F N, UnitAddTorus.mFourierCoeff f m * torusPhase m q := fun N =>
    continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_torusPhase m)
  have hbound : ∀ N, eLpNorm (fun q : FlatTorus 3 =>
      ∑ m ∈ F N, UnitAddTorus.mFourierCoeff f m * torusPhase m q) 4 (haar 3) ≤
      ENNReal.ofReal (((∑' m : Fin 3 → ℤ, ((1 + ∑ j, (m j : ℝ) ^ 2)⁻¹) ^ 2) *
        (∑' m : Fin 3 → ℤ,
          (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) ^ 2) ^ (4⁻¹ : ℝ)) := by
    intro N
    refine eLpNorm_four_le_of_integral_le (memLp_haar_of_continuous (hc N) 4) ?_
    refine (integral_norm_pow_four_sum_torusPhase_le (F N) _).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun m _ => hterm m)
      (hs.sum_le_tsum (F N) fun m _ => hterm m) 2) hK0
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 4)
    (fun N => (hc N).aestronglyMeasurable) f hae
  exact integral_le_of_eLpNorm_four_le hf.1 hC
    (hlim.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbound)))

/-- The weighted family `(1 + |m|²) |f̂ m|²` of a function of Sobolev class `L²_1` on the flat
torus is summable. -/
theorem summable_one_add_sum_sq_mul_of_memFrameL2Sobolev_one {f : FlatTorus d → ℂ}
    (hf : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) 1 f) :
    Summable fun m : Fin d → ℤ =>
      (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2 := by
  obtain ⟨h2, hs⟩ := (memFrameL2Sobolev_torusFrame_iff_summable 1).1 hf
  refine ((summable_sq_norm_mFourierCoeff h2).add hs).congr fun m => ?_
  ring

/-- **The Sobolev embedding `L²_1 ⊆ L⁴` in dimension three.**  A complex function of Sobolev
class `L²_1` on the flat torus of dimension three, for the coordinate frame, is of class `L⁴`. -/
theorem memLp_four_of_memFrameL2Sobolev_one {f : FlatTorus 3 → ℂ}
    (hf : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 f) : MemLp f 4 (haar 3) :=
  (memLp_four_and_integral_norm_pow_four_le ((memFrameL2Sobolev_torusFrame_iff_summable 1).1 hf).1
    (summable_one_add_sum_sq_mul_of_memFrameL2Sobolev_one hf)).1

/-- **The Sobolev embedding `L²_1 ⊆ L⁴` in dimension three**, for real functions: a real
function of Sobolev class `L²_1` on the flat torus of dimension three is of class `L⁴`. -/
theorem memLp_four_of_memFrameL2Sobolev_one_real {f : FlatTorus 3 → ℝ}
    (hf : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 f) : MemLp f 4 (haar 3) :=
  (memLp_four_of_memFrameL2Sobolev_one (hf.clm_comp Complex.ofRealCLM)).re

/-- The exponents `4`, `4`, `2` form a Hölder triple: `1/4 + 1/4 = 1/2`. -/
theorem holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_add,
    ENNReal.inv_two_add_inv_two, mul_one]

/-- Hölder's inequality for the product of two functions, with exponents `4`, `4`, `2`. -/
theorem eLpNorm_two_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℂ}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x => u x * v x) 2 μ ≤ eLpNorm u 4 μ * eLpNorm v 4 μ := by
  have := holderTriple_four_four_two
  exact eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) (μ := μ) (f := v) hv (φ := u) hu

/-- The product of two functions of class `L⁴` is square integrable. -/
theorem memLp_two_mul_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℂ} (hu : MemLp u 4 μ) (hv : MemLp v 4 μ) : MemLp (fun x => u x * v x) 2 μ :=
  ⟨hu.1.mul hv.1, (eLpNorm_two_mul_le hu.1 hv.1).trans_lt
    (ENNReal.mul_lt_top hu.eLpNorm_lt_top hv.eLpNorm_lt_top)⟩

/-- The product of three functions of classes `L⁴`, `L²`, `L⁴` is integrable. -/
theorem integrable_mul_mul_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v w : α → ℂ} (hu : MemLp u 4 μ) (hv : MemLp v 2 μ) (hw : MemLp w 4 μ) :
    Integrable (fun x => u x * (v x * w x)) μ := by
  have h := (memLp_two_mul_of_memLp_four hu hw).integrable_mul hv
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply]
  ring

/-- Hölder's inequality for the integral of a product of three functions, with exponents `4`,
`2`, `4`. -/
theorem enorm_integral_mul_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v w : α → ℂ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) :
    ‖∫ x, u x * (v x * w x) ∂μ‖ₑ ≤ eLpNorm u 4 μ * eLpNorm v 2 μ * eLpNorm w 4 μ := by
  have h1 : ∫⁻ x, ‖u x * (v x * w x)‖ₑ ∂μ = eLpNorm (fun x => (u x * w x) * v x) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr fun x => ?_
    congr 1
    ring
  have h2 : eLpNorm (fun x => (u x * w x) * v x) 1 μ ≤
      eLpNorm (fun x => u x * w x) 2 μ * eLpNorm v 2 μ :=
    eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := μ) (f := v) hv
      (φ := fun x => u x * w x) (hu.mul hw)
  calc ‖∫ x, u x * (v x * w x) ∂μ‖ₑ ≤ ∫⁻ x, ‖u x * (v x * w x)‖ₑ ∂μ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ eLpNorm (fun x => u x * w x) 2 μ * eLpNorm v 2 μ := h1.le.trans h2
    _ ≤ eLpNorm u 4 μ * eLpNorm w 4 μ * eLpNorm v 2 μ :=
        mul_le_mul_left (eLpNorm_two_mul_le hu hw) _
    _ = eLpNorm u 4 μ * eLpNorm v 2 μ * eLpNorm w 4 μ := by ring

/-- The Fourier coefficients of the difference of an integrable function and a partial sum of
its Fourier series: they vanish on the set of frequencies of the partial sum. -/
theorem mFourierCoeff_sub_sum_torusPhase {f : FlatTorus d → ℂ} (hf : Integrable f (haar d))
    (F : Finset (Fin d → ℤ)) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun q : FlatTorus d =>
      f q - ∑ m ∈ F, UnitAddTorus.mFourierCoeff f m * torusPhase m q) n =
      if n ∈ F then 0 else UnitAddTorus.mFourierCoeff f n := by
  have hc : Continuous fun q : FlatTorus d =>
      ∑ m ∈ F, UnitAddTorus.mFourierCoeff f m * torusPhase m q :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_torusPhase m)
  have hP : Integrable (fun q : FlatTorus d =>
      (-1 : ℂ) * ∑ m ∈ F, UnitAddTorus.mFourierCoeff f m * torusPhase m q) (haar d) :=
    ((memLp_haar_of_continuous hc 1).integrable le_rfl).const_mul _
  have h1 : (fun q : FlatTorus d =>
      f q - ∑ m ∈ F, UnitAddTorus.mFourierCoeff f m * torusPhase m q) = fun q : FlatTorus d =>
      f q + (-1 : ℂ) * ∑ m ∈ F, UnitAddTorus.mFourierCoeff f m * torusPhase m q := by
    funext q
    ring
  rw [h1, mFourierCoeff_add_haar hf hP, mFourierCoeff_const_mul_haar,
    mFourierCoeff_sum_torusPhase]
  split_ifs <;> ring

/-- **Convergence of Fourier series in `L⁴`.**  On the flat torus of dimension three, the partial
sums of the Fourier series of a square integrable function `f` with
`∑ (1 + |m|²) |f̂ m|² < ∞` converge to `f` in `L⁴`, along the finite sets of frequencies. -/
theorem tendsto_eLpNorm_four_sub_sum_torusPhase {f : FlatTorus 3 → ℂ} (hf : MemLp f 2 (haar 3))
    (hs : Summable fun m : Fin 3 → ℤ =>
      (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) :
    Tendsto (fun F : Finset (Fin 3 → ℤ) => eLpNorm (fun q : FlatTorus 3 =>
      f q - ∑ m ∈ F, UnitAddTorus.mFourierCoeff f m * torusPhase m q) 4 (haar 3)) atTop
      (𝓝 0) := by
  have hfi : Integrable f (haar 3) := hf.integrable one_le_two
  have hK0 : 0 ≤ ∑' m : Fin 3 → ℤ, ((1 + ∑ j, (m j : ℝ) ^ 2)⁻¹) ^ 2 :=
    tsum_nonneg fun m => sq_nonneg _
  -- the weighted sums of the coefficients of the differences
  have hz : ∀ F : Finset (Fin 3 → ℤ), HasSum (fun m : Fin 3 → ℤ =>
      (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff (fun q : FlatTorus 3 =>
        f q - ∑ m ∈ F, UnitAddTorus.mFourierCoeff f m * torusPhase m q) m‖ ^ 2)
      ((∑' m : Fin 3 → ℤ, (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) -
        ∑ m ∈ F, (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) := by
    intro F
    have hy : HasSum (fun m : Fin 3 → ℤ => if m ∈ F then
        (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2 else 0)
        (∑ m ∈ F, (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) := by
      have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
        (f := fun m : Fin 3 → ℤ => if m ∈ F then
        (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2 else 0) (s := F)
        fun m hm => if_neg hm
      rwa [Finset.sum_congr rfl fun m hm => if_pos hm] at h
    refine (hs.hasSum.sub hy).congr_fun fun m => ?_
    rw [mFourierCoeff_sub_sum_torusPhase hfi]
    split_ifs <;> simp
  have hT : Tendsto (fun F : Finset (Fin 3 → ℤ) =>
      (∑' m : Fin 3 → ℤ, (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) -
        ∑ m ∈ F, (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) atTop
      (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' m : Fin 3 → ℤ,
      (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2)).sub hs.hasSum
    rwa [sub_self] at h
  have hB : Tendsto (fun F : Finset (Fin 3 → ℤ) => ENNReal.ofReal
      (((∑' m : Fin 3 → ℤ, ((1 + ∑ j, (m j : ℝ) ^ 2)⁻¹) ^ 2) *
        ((∑' m : Fin 3 → ℤ, (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) -
          ∑ m ∈ F, (1 + ∑ j, (m j : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) ^ 2) ^
        (4⁻¹ : ℝ))) atTop (𝓝 0) := by
    have h1 := ((hT.pow 2).const_mul
      (∑' m : Fin 3 → ℤ, ((1 + ∑ j, (m j : ℝ) ^ 2)⁻¹) ^ 2)).rpow_const
      (p := (4⁻¹ : ℝ)) (Or.inr (by norm_num))
    have h2 := ENNReal.tendsto_ofReal h1
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun F => bot_le)
    fun F => ?_
  have hc : Continuous fun q : FlatTorus 3 =>
      ∑ m ∈ F, UnitAddTorus.mFourierCoeff f m * torusPhase m q :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_torusPhase m)
  have hu2 : MemLp (fun q : FlatTorus 3 =>
      f q - ∑ m ∈ F, UnitAddTorus.mFourierCoeff f m * torusPhase m q) 2 (haar 3) :=
    hf.sub (memLp_haar_of_continuous hc 2)
  obtain ⟨h4, hle⟩ := memLp_four_and_integral_norm_pow_four_le hu2 (hz F).summable
  rw [(hz F).tsum_eq] at hle
  exact eLpNorm_four_le_of_integral_le h4 hle

/-- **Integration by parts for a product of three functions of class `L²_1`**, complex form.
Let `a`, `p`, `q` be complex functions of Sobolev class `L²_1` on the flat torus of dimension
three, with weak derivatives `da`, `dp`, `dq` along the `i`-th coordinate field.  Then
`∫ a (dp q + p dq) = -∫ da (p q)`; both integrands are integrable by Hölder's inequality with
the exponents `4`, `2`, `4`, since `L²_1 ⊆ L⁴`. -/
theorem integral_mul_deriv_mul_eq_neg_complex {i : Fin 3} {a da p dp q dq : FlatTorus 3 → ℂ}
    (ha : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 a)
    (hp : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 p)
    (hq : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 q)
    (hda : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i a da)
    (hda2 : MemLp da 2 (haar 3))
    (hdp : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i p dp)
    (hdp2 : MemLp dp 2 (haar 3))
    (hdq : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i q dq)
    (hdq2 : MemLp dq 2 (haar 3)) :
    ∫ x, a x * (dp x * q x + p x * dq x) ∂haar 3 = -∫ x, da x * (p x * q x) ∂haar 3 := by
  have ha2 : MemLp a 2 (haar 3) := ((memFrameL2Sobolev_torusFrame_iff_summable 1).1 ha).1
  have hp2 : MemLp p 2 (haar 3) := ((memFrameL2Sobolev_torusFrame_iff_summable 1).1 hp).1
  have hq2 : MemLp q 2 (haar 3) := ((memFrameL2Sobolev_torusFrame_iff_summable 1).1 hq).1
  have ha4 := memLp_four_of_memFrameL2Sobolev_one ha
  have hp4 := memLp_four_of_memFrameL2Sobolev_one hp
  have hq4 := memLp_four_of_memFrameL2Sobolev_one hq
  have hw2 : MemLp (fun x : FlatTorus 3 => p x * q x) 2 (haar 3) :=
    memLp_two_mul_of_memLp_four hp4 hq4
  have hh : Integrable (fun x : FlatTorus 3 => dp x * q x + p x * dq x) (haar 3) :=
    (hdp2.integrable_mul hq2).add (hp2.integrable_mul hdq2)
  -- the Fourier coefficients of `dp q + p dq`
  have hdq' : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun x : FlatTorus 3 => conj (q x)) (fun x : FlatTorus 3 => conj (dq x)) :=
    hdq.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hcoef : ∀ n : Fin 3 → ℤ,
      UnitAddTorus.mFourierCoeff (fun x : FlatTorus 3 => dp x * q x + p x * dq x) n =
        (2 * π * Complex.I * n i) *
          UnitAddTorus.mFourierCoeff (fun x : FlatTorus 3 => p x * q x) n := by
    intro n
    have h := mFourierCoeff_conj_mul_add_conj_mul (f := p)
      (f' := fun x : FlatTorus 3 => conj (q x)) (g := dp)
      (g' := fun x : FlatTorus 3 => conj (dq x)) hp2 hq2.star hdp2 hdq2.star hdp hdq' n
    simp only [Complex.conj_conj] at h
    have e1 : (fun x : FlatTorus 3 => dp x * q x + p x * dq x) =
        fun x : FlatTorus 3 => q x * dp x + dq x * p x := by
      funext x
      ring
    have e2 : (fun x : FlatTorus 3 => p x * q x) = fun x : FlatTorus 3 => q x * p x := by
      funext x
      ring
    rw [e1, e2]
    exact h
  -- Parseval's identity for `da` and `p q`
  have hB : HasSum (fun m : Fin 3 → ℤ => (2 * π * Complex.I * m i) *
      UnitAddTorus.mFourierCoeff a m *
      UnitAddTorus.mFourierCoeff (fun x : FlatTorus 3 => p x * q x) (-m))
      (∫ x, da x * (p x * q x) ∂haar 3) := by
    have h := hasSum_conj_mFourierCoeff_mul (u := fun x : FlatTorus 3 => conj (da x))
      (v := fun x : FlatTorus 3 => p x * q x) hda2.star hw2
    simp only [mFourierCoeff_conj_haar, Complex.conj_conj] at h
    refine ((Equiv.neg (Fin 3 → ℤ)).hasSum_iff.2 h).congr_fun fun m => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, neg_neg]
    rw [mFourierCoeff_of_isWeakFrameDeriv hda m]
  -- the identity for the partial sums of the Fourier series of `a`
  have hA : ∀ F : Finset (Fin 3 → ℤ),
      ∫ x, (∑ m ∈ F, UnitAddTorus.mFourierCoeff a m * torusPhase m x) *
        (dp x * q x + p x * dq x) ∂haar 3 =
      ∑ m ∈ F, -((2 * π * Complex.I * m i) * UnitAddTorus.mFourierCoeff a m *
        UnitAddTorus.mFourierCoeff (fun x : FlatTorus 3 => p x * q x) (-m)) := by
    intro F
    have h1 : (fun x : FlatTorus 3 => (∑ m ∈ F, UnitAddTorus.mFourierCoeff a m *
        torusPhase m x) * (dp x * q x + p x * dq x)) = fun x : FlatTorus 3 =>
        ∑ m ∈ F, UnitAddTorus.mFourierCoeff a m *
          (torusPhase m x * (dp x * q x + p x * dq x)) := by
      funext x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [h1, integral_finsetSum _ fun m _ => (integrable_torusPhase_mul hh m).const_mul _]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2 : ∫ x, torusPhase m x * (dp x * q x + p x * dq x) ∂haar 3 =
        UnitAddTorus.mFourierCoeff (fun x : FlatTorus 3 => dp x * q x + p x * dq x) (-m) := by
      rw [mFourierCoeff_eq_integral_haar, neg_neg]
    rw [integral_const_mul, h2, hcoef (-m)]
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  -- Hölder's inequality for `u (dp q + p dq)` with `u` of class `L⁴`
  have hG : ∀ u : FlatTorus 3 → ℂ, MemLp u 4 (haar 3) →
      Integrable (fun x : FlatTorus 3 => u x * (dp x * q x + p x * dq x)) (haar 3) ∧
      ‖∫ x, u x * (dp x * q x + p x * dq x) ∂haar 3‖ₑ ≤ eLpNorm u 4 (haar 3) *
        (eLpNorm dp 2 (haar 3) * eLpNorm q 4 (haar 3) +
          eLpNorm dq 2 (haar 3) * eLpNorm p 4 (haar 3)) := by
    intro u hu
    have i1 := integrable_mul_mul_of_memLp hu hdp2 hq4
    have i2 : Integrable (fun x : FlatTorus 3 => u x * (p x * dq x)) (haar 3) :=
      (integrable_mul_mul_of_memLp hu hdq2 hp4).congr (ae_of_all _ fun x => by ring)
    have e : (fun x : FlatTorus 3 => u x * (dp x * q x + p x * dq x)) =
        fun x : FlatTorus 3 => u x * (dp x * q x) + u x * (p x * dq x) := by
      funext x
      ring
    rw [e]
    refine ⟨i1.add i2, ?_⟩
    rw [integral_add i1 i2, mul_add]
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (enorm_integral_mul_mul_le hu.1 hdp2.1 hq4.1).trans_eq (by ring)
    · have e2 : ∫ x, u x * (p x * dq x) ∂haar 3 = ∫ x, u x * (dq x * p x) ∂haar 3 :=
        integral_congr_ae (ae_of_all _ fun x => by ring)
      rw [e2]
      exact (enorm_integral_mul_mul_le hu.1 hdq2.1 hp4.1).trans_eq (by ring)
  -- the partial sums converge in `L⁴`, so the integrals converge
  have hC : Tendsto (fun F : Finset (Fin 3 → ℤ) =>
      ∫ x, (∑ m ∈ F, UnitAddTorus.mFourierCoeff a m * torusPhase m x) *
        (dp x * q x + p x * dq x) ∂haar 3) atTop
      (𝓝 (∫ x, a x * (dp x * q x + p x * dq x) ∂haar 3)) := by
    have h4 := tendsto_eLpNorm_four_sub_sum_torusPhase ha2
      (summable_one_add_sum_sq_mul_of_memFrameL2Sobolev_one ha)
    have hfin : eLpNorm dp 2 (haar 3) * eLpNorm q 4 (haar 3) +
        eLpNorm dq 2 (haar 3) * eLpNorm p 4 (haar 3) ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hdp2.eLpNorm_ne_top hq4.eLpNorm_ne_top,
        ENNReal.mul_ne_top hdq2.eLpNorm_ne_top hp4.eLpNorm_ne_top⟩
    have h0 := ENNReal.Tendsto.mul_const h4 (Or.inr hfin)
    rw [zero_mul] at h0
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun F => bot_le)
      fun F => ?_
    have hc : Continuous fun x : FlatTorus 3 =>
        ∑ m ∈ F, UnitAddTorus.mFourierCoeff a m * torusPhase m x :=
      continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_torusPhase m)
    have hP4 := memLp_haar_of_continuous hc 4
    have hsub : ∫ x, (a x - ∑ m ∈ F, UnitAddTorus.mFourierCoeff a m * torusPhase m x) *
        (dp x * q x + p x * dq x) ∂haar 3 =
        ∫ x, a x * (dp x * q x + p x * dq x) ∂haar 3 -
          ∫ x, (∑ m ∈ F, UnitAddTorus.mFourierCoeff a m * torusPhase m x) *
            (dp x * q x + p x * dq x) ∂haar 3 := by
      rw [← integral_sub (hG a ha4).1 (hG _ hP4).1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [edist_comm, edist_eq_enorm_sub, ← hsub]
    exact (hG _ (ha4.sub hP4)).2
  have hB' : Tendsto (fun F : Finset (Fin 3 → ℤ) =>
      ∫ x, (∑ m ∈ F, UnitAddTorus.mFourierCoeff a m * torusPhase m x) *
        (dp x * q x + p x * dq x) ∂haar 3) atTop
      (𝓝 (-∫ x, da x * (p x * q x) ∂haar 3)) := by
    have h : Tendsto (fun F : Finset (Fin 3 → ℤ) => ∑ m ∈ F,
        -((2 * π * Complex.I * m i) * UnitAddTorus.mFourierCoeff a m *
          UnitAddTorus.mFourierCoeff (fun x : FlatTorus 3 => p x * q x) (-m))) atTop
        (𝓝 (-∫ x, da x * (p x * q x) ∂haar 3)) := hB.neg
    exact h.congr fun F => (hA F).symm
  exact tendsto_nhds_unique hC hB'

/-- **Integration by parts for a product of three functions of class `L²_1`.**  Let `a`, `p`,
`q` be real functions of Sobolev class `L²_1` on the flat torus of dimension three, with weak
derivatives `da`, `dp`, `dq` along the `i`-th coordinate field.  Then
`∫ a (dp q + p dq) = -∫ da (p q)`; both integrands are integrable by Hölder's inequality with
the exponents `4`, `2`, `4`, since `L²_1 ⊆ L⁴`. -/
theorem integral_mul_deriv_mul_eq_neg {i : Fin 3} {a da p dp q dq : FlatTorus 3 → ℝ}
    (ha : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 a)
    (hp : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 p)
    (hq : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 q)
    (hda : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i a da)
    (hda2 : MemLp da 2 (haar 3))
    (hdp : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i p dp)
    (hdp2 : MemLp dp 2 (haar 3))
    (hdq : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i q dq)
    (hdq2 : MemLp dq 2 (haar 3)) :
    ∫ x, a x * (dp x * q x + p x * dq x) ∂haar 3 = -∫ x, da x * (p x * q x) ∂haar 3 := by
  have h := integral_mul_deriv_mul_eq_neg_complex (ha.clm_comp Complex.ofRealCLM)
    (hp.clm_comp Complex.ofRealCLM) (hq.clm_comp Complex.ofRealCLM)
    (hda.clm_comp Complex.ofRealCLM) hda2.ofReal (hdp.clm_comp Complex.ofRealCLM) hdp2.ofReal
    (hdq.clm_comp Complex.ofRealCLM) hdq2.ofReal
  have e1 : ∫ x, Complex.ofRealCLM (a x) * (Complex.ofRealCLM (dp x) * Complex.ofRealCLM (q x) +
      Complex.ofRealCLM (p x) * Complex.ofRealCLM (dq x)) ∂haar 3 =
      ((∫ x, a x * (dp x * q x + p x * dq x) ∂haar 3 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp
  have e2 : ∫ x, Complex.ofRealCLM (da x) * (Complex.ofRealCLM (p x) *
      Complex.ofRealCLM (q x)) ∂haar 3 = ((∫ x, da x * (p x * q x) ∂haar 3 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp
  rw [e1, e2] at h
  exact_mod_cast h

end FlatTorus

end Manifold
