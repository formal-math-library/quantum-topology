/-
Laurent series that converge on the punctured unit disc.
-/
import Canon.Lemmas.StatementNotions.StateIntegral.LaurentCoefficients
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.LaurentSeries

/-!
# Laurent series on the punctured unit disc

The Laurent series that converge for `0 < |q| < 1` form a ring, on which the value at a point is a
ring homomorphism.  The sum is holomorphic, and it determines the series.

## Main results

* `Supplements.HasLaurentValue.mul`: the value of a product.
* `Supplements.HasLaurentValue.differentiableOn`: the sum is holomorphic.
* `Supplements.HasLaurentValue.eq_of_eqOn`: the sum determines the series.
-/

noncomputable section

open Set

namespace Supplements

/-- The Laurent series `x` converges on the punctured unit disc, and its sum is `f`. -/
def HasLaurentValue (x : LaurentSeries ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n : ℤ => x.coeff n * q ^ n) (f q)

namespace HasLaurentValue

variable {x y : LaurentSeries ℂ} {f g : ℂ → ℂ}

/-- The value of a sum. -/
theorem add (hx : HasLaurentValue x f) (hy : HasLaurentValue y g) :
    HasLaurentValue (x + y) (f + g) := fun q hq hq' => by
  refine ((hx q hq hq').add (hy q hq hq')).congr_fun fun n => ?_
  rw [HahnSeries.coeff_add, add_mul]

/-- The value of the opposite series. -/
theorem neg (hx : HasLaurentValue x f) : HasLaurentValue (-x) (-f) := fun q hq hq' => by
  refine (hx q hq hq').neg.congr_fun fun n => ?_
  rw [HahnSeries.coeff_neg, neg_mul]

/-- The value of a difference. -/
theorem sub (hx : HasLaurentValue x f) (hy : HasLaurentValue y g) :
    HasLaurentValue (x - y) (f - g) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

/-- The value of a constant. -/
theorem const (c : ℂ) : HasLaurentValue (HahnSeries.C c) fun _ => c := fun q _ _ => by
  convert hasSum_single (0 : ℤ)
    (f := fun n : ℤ => (HahnSeries.C c : LaurentSeries ℂ).coeff n * q ^ n) fun n hn => ?_ using 1
  · simp [HahnSeries.C_apply]
  · simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]

/-- The value of a finite sum. -/
theorem sum {κ : Type*} {s : Finset κ} {x : κ → LaurentSeries ℂ} {f : κ → ℂ → ℂ}
    (h : ∀ i ∈ s, HasLaurentValue (x i) (f i)) :
    HasLaurentValue (∑ i ∈ s, x i) fun q => ∑ i ∈ s, f i q := fun q hq hq' => by
  refine (hasSum_sum fun i hi => h i hi q hq hq').congr_fun fun n => ?_
  rw [HahnSeries.coeff_sum, Finset.sum_mul]

/-- A coefficient of a product as the sum of a finitely supported function. -/
theorem hasSum_coeff_mul (x y : LaurentSeries ℂ) (n : ℤ) :
    HasSum (fun k : ℤ => x.coeff k * y.coeff (n - k)) ((x * y).coeff n) := by
  set s := Finset.antidiagonal x.isPWO_support y.isPWO_support n
  have hs (p : ℤ × ℤ) (hp : p ∈ s) : p.2 = n - p.1 := by
    have := (Finset.mem_antidiagonal.1 hp).2.2
    omega
  have hi : Set.InjOn Prod.fst (s : Set (ℤ × ℤ)) := fun p hp p' hp' h => by
    refine Prod.ext h ?_
    rw [hs p hp, hs p' hp', h]
  have h : (x * y).coeff n = ∑ k ∈ s.image Prod.fst, x.coeff k * y.coeff (n - k) := by
    rw [HahnSeries.coeff_mul, Finset.sum_image hi]
    exact Finset.sum_congr rfl fun p hp => by rw [hs p hp]
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  by_contra h0
  refine hk (Finset.mem_image.2 ⟨(k, n - k), Finset.mem_antidiagonal.2 ⟨?_, ?_, ?_⟩, rfl⟩)
  · exact left_ne_zero_of_mul h0
  · exact right_ne_zero_of_mul h0
  · simp

/-- **The value of a product.** -/
theorem mul (hx : HasLaurentValue x f) (hy : HasLaurentValue y g) :
    HasLaurentValue (x * y) (f * g) := fun q hq hq' => by
  have h1 := hx q hq hq'
  have h2 := hy q hq hq'
  have h3 := summable_mul_of_summable_norm h1.summable.norm h2.summable.norm
  have h := h1.mul h2 h3
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p => (p.2, p.1 - p.2), fun p => (p.1 + p.2, p.1),
    fun p => by simp, fun p => by simp⟩
  refine (e.hasSum_iff.2 h).prod_fiberwise fun n => ?_
  refine ((hasSum_coeff_mul x y n).mul_right (q ^ n)).congr_fun fun k => ?_
  have h1 : q ^ n = q ^ k * q ^ (n - k) := by rw [← zpow_add₀ hq]; ring_nf
  simp only [e, Function.comp_apply, Equiv.coe_fn_mk, h1]
  ring

/-- **The sum determines the series.** -/
theorem eq_of_eqOn (hx : HasLaurentValue x f) (hy : HasLaurentValue y g)
    (h : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → f q = g q) : x = y := by
  refine sub_eq_zero.1 (HahnSeries.ext
    (StatementNotions.StateIntegral.eq_zero_of_hasSum_laurent_zero (N := (x - y).order.natAbs)
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)) fun q hq hq' => ?_))
  have := hx.sub hy q hq hq'
  rwa [Pi.sub_apply, h q hq hq', sub_self] at this

/-- **The sum is holomorphic** on the punctured unit disc. -/
theorem differentiableAt (hx : HasLaurentValue x f) {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    DifferentiableAt ℂ f q := by
  obtain ⟨r, hr, hrq⟩ := exists_between (norm_pos_iff.2 hq)
  obtain ⟨R, hRq, hR⟩ := exists_between hq'
  have hR₀ : 0 < R := (norm_nonneg q).trans_lt hRq
  set U : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < R} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hs (t : ℝ) (ht : 0 < t) (ht' : t < 1) : Summable fun n : ℤ => ‖x.coeff n‖ * t ^ n := by
    refine (hx t (by simpa using ht.ne') (by simpa [abs_of_pos ht] using ht')).summable.norm.congr
      fun n => ?_
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (u := fun n : ℤ => ‖x.coeff n‖ * r ^ n + ‖x.coeff n‖ * R ^ n)
    (F := fun (n : ℤ) z => x.coeff n * z ^ n) (U := U)
    ((hs r hr (hrq.trans hq')).add (hs R hR₀ hR)) (fun n z hz => ?_) hUo fun n z hz => ?_
  · refine ((h.differentiableAt (hUo.mem_nhds ⟨hrq, hRq⟩)).congr_of_eventuallyEq ?_)
    filter_upwards [hUo.mem_nhds ⟨hrq, hRq⟩] with z hz
    exact (hx z (norm_pos_iff.1 (hr.trans hz.1)) (hz.2.trans hR)).tsum_eq.symm
  · exact ((differentiableAt_zpow.2 (Or.inl (norm_pos_iff.1 (hr.trans hz.1)))).const_mul
      _).differentiableWithinAt
  · rw [norm_mul, norm_zpow, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hz₀ := hr.trans hz.1
    rcases le_total 0 n with hn | hn
    · exact (zpow_le_zpow_left₀ hn hz₀.le hz.2.le).trans (le_add_of_nonneg_left (by positivity))
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = -k := ⟨-n, (neg_neg n).symm⟩
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (zpow_pos hr _) (zpow_le_zpow_left₀ (neg_nonpos.1 hn) hr.le hz.1.le)

/-- The sum is holomorphic as a function of `τ` in the upper half-plane, for `q = exp (2 π i τ)`. -/
theorem differentiableOn_exp (hx : HasLaurentValue x f) :
    DifferentiableOn ℂ (fun τ => f (Complex.exp (2 * Real.pi * Complex.I * τ))) {τ | 0 < τ.im} :=
  fun τ hτ => by
    have hq : ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      have : 0 < 2 * Real.pi * τ.im := by have := Real.pi_pos; have : 0 < τ.im := hτ; positivity
      simpa using this
    exact (hx.differentiableAt (Complex.exp_ne_zero _) hq).comp_differentiableWithinAt τ
      (((differentiable_id.const_mul _).cexp) τ).differentiableWithinAt

end HasLaurentValue

end Supplements

end
