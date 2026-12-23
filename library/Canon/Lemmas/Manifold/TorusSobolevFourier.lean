import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.TorusFourierWeak
import Canon.Manifold.FrameSobolev
import Mathlib.Analysis.PSeries

/-!
# Sobolev classes on the flat torus in Fourier coefficients

On the flat torus `ℝᵈ / ℤᵈ` with its coordinate frame, the Sobolev class `L²_k` of
`Manifold.MemFrameL2Sobolev` is the classical one of Fourier analysis: a complex function `f` is of
class `L²_k` exactly when it is square integrable and the family `|n|^(2k) |f̂ n|²` is summable,
where `f̂ n` are the Fourier coefficients `UnitAddTorus.mFourierCoeff` of Mathlib and
`|n|² = ∑ j, (n j)²`.

## Main results

* `Manifold.FlatTorus.summable_sq_norm_mFourierCoeff`: Bessel's inequality, as summability of the
  squares of the Fourier coefficients of a square integrable function.
* `Manifold.FlatTorus.memFrameL2Sobolev_torusFrame_iff_summable`: the characterisation of the class
  `L²_k` on the flat torus by the summability of `|n|^(2k) |f̂ n|²`.
* `Manifold.FlatTorus.exists_memFrameL2Sobolev_torusFrame_iff_le`: for every `k` there is a
  function on the circle which is of class `L²_m` exactly for `m ≤ k`; so the classes `L²_k` of
  the circle are all different.
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The squares of the Fourier coefficients of a square integrable function on the flat torus are
summable (Bessel's inequality). -/
theorem summable_sq_norm_mFourierCoeff {u : FlatTorus d → ℂ} (hu : MemLp u 2 (haar d)) :
    Summable fun n : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff u n‖ ^ 2 := by
  have h := (hasSum_conj_mFourierCoeff_mul hu hu).summable
  have hfun : (fun n : Fin d → ℤ => (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff u n) *
      UnitAddTorus.mFourierCoeff u n) =
      fun n : Fin d → ℤ => ((‖UnitAddTorus.mFourierCoeff u n‖ ^ 2 : ℝ) : ℂ) := by
    funext n
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [hfun] at h
  exact Complex.summable_ofReal.mp h

/-- The square of the norm of `2 π i m c`. -/
theorem norm_sq_two_pi_I_mul (m : ℤ) (c : ℂ) :
    ‖(2 * π * Complex.I * m) * c‖ ^ 2 = (2 * π) ^ 2 * ((m : ℝ) ^ 2 * ‖c‖ ^ 2) := by
  have h : ‖(2 * (π : ℂ) * Complex.I * m)‖ = 2 * π * |(m : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, mul_pow, h, mul_pow, sq_abs]
  ring

/-- The square length `∑ j, (n j)²` of an integer vector is at most each of its powers with
positive exponent. -/
theorem sum_sq_le_pow_succ (n : Fin d → ℤ) (k : ℕ) :
    ∑ j, (n j : ℝ) ^ 2 ≤ (∑ j, (n j : ℝ) ^ 2) ^ (k + 1) := by
  have hcast : ∑ j, (n j : ℝ) ^ 2 = ((∑ j, n j ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  have h0 : (0 : ℤ) ≤ ∑ j, n j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases h0.eq_or_lt with h | h
  · rw [hcast, ← h]
    simp
  · have h1 : (1 : ℝ) ≤ ((∑ j, n j ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
    rw [hcast]
    exact le_self_pow₀ h1 (Nat.succ_ne_zero k)

/-- **Sobolev classes on the flat torus in Fourier coefficients.**  A complex function on the
flat torus is of class `L²_k` for the coordinate frame if and only if it is square integrable
and the family `|n|^(2k) |f̂ n|²` is summable over `n ∈ ℤᵈ`, where `|n|² = ∑ j, (n j)²`. -/
theorem memFrameL2Sobolev_torusFrame_iff_summable (k : ℕ) {f : FlatTorus d → ℂ} :
    MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) k f ↔
      MemLp f 2 (haar d) ∧ Summable fun n : Fin d → ℤ =>
        (∑ j, (n j : ℝ) ^ 2) ^ k * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2 := by
  induction k generalizing f with
  | zero =>
    simp only [MemFrameL2Sobolev, frameVolume_torusFrame_eq_haar, pow_zero, one_mul]
    exact ⟨fun h => ⟨h, summable_sq_norm_mFourierCoeff h⟩, fun h => h.1⟩
  | succ k ih =>
    simp only [MemFrameL2Sobolev, frameVolume_torusFrame_eq_haar]
    constructor
    · rintro ⟨hf, g, hg⟩
      refine ⟨hf, ?_⟩
      have hsum : ∀ i : Fin d, Summable fun n : Fin d → ℤ =>
          (∑ j, (n j : ℝ) ^ 2) ^ k * ((n i : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2) := by
        intro i
        have h1 := ((ih (f := g i)).1 (hg i).2).2
        have h2 : (fun n : Fin d → ℤ => (∑ j, (n j : ℝ) ^ 2) ^ k *
            ‖UnitAddTorus.mFourierCoeff (g i) n‖ ^ 2) = fun n : Fin d → ℤ => (2 * π) ^ 2 *
            ((∑ j, (n j : ℝ) ^ 2) ^ k *
              ((n i : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)) := by
          funext n
          rw [mFourierCoeff_of_isWeakFrameDeriv (hg i).1 n, norm_sq_two_pi_I_mul]
          ring
        rw [h2] at h1
        exact (summable_mul_left_iff (by positivity)).1 h1
      have htot := summable_sum fun i (_ : i ∈ Finset.univ) => hsum i
      refine htot.congr fun n => ?_
      rw [pow_succ (∑ j, (n j : ℝ) ^ 2) k, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    · rintro ⟨hf, hs⟩
      refine ⟨hf, ?_⟩
      have hW : ∀ n : Fin d → ℤ, 0 ≤ ∑ j, (n j : ℝ) ^ 2 := fun n =>
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hle : ∀ (i : Fin d) (n : Fin d → ℤ), (n i : ℝ) ^ 2 ≤ ∑ j, (n j : ℝ) ^ 2 := fun i n =>
        Finset.single_le_sum (f := fun j => (n j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      have hexi : ∀ i : Fin d, ∃ g : FlatTorus d → ℂ, MemLp g 2 (haar d) ∧
          ∀ n, UnitAddTorus.mFourierCoeff g n =
            (2 * π * Complex.I * n i) * UnitAddTorus.mFourierCoeff f n := by
        intro i
        refine exists_memLp_mFourierCoeff_eq ?_
        refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
          (hs.mul_left ((2 * π) ^ 2))
        rw [norm_sq_two_pi_I_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right ((hle i n).trans (sum_sq_le_pow_succ n k))
          (sq_nonneg _)
      choose g hg2 hgc using hexi
      refine ⟨g, fun i => ⟨isWeakFrameDeriv_of_mFourierCoeff hf (hg2 i) (hgc i), ?_⟩⟩
      refine (ih (f := g i)).2 ⟨hg2 i, ?_⟩
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (hW n) k) (sq_nonneg _))
        (fun n => ?_) (hs.mul_left ((2 * π) ^ 2))
      rw [hgc i n, norm_sq_two_pi_I_mul, pow_succ (∑ j, (n j : ℝ) ^ 2) k]
      have h1 : (∑ j, (n j : ℝ) ^ 2) ^ k * ((2 * π) ^ 2 *
          ((n i : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2)) = (2 * π) ^ 2 *
          ((∑ j, (n j : ℝ) ^ 2) ^ k * (n i : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2) := by
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hle i n) (pow_nonneg (hW n) k)) (sq_nonneg _)

/-- The family `z ^ (2 m) / z ^ (2 (k + 1))` over the integers, with the term `0` at `z = 0`, is
summable exactly when `m ≤ k`. -/
theorem summable_int_sq_pow_mul_inv_iff (k m : ℕ) :
    (Summable fun z : ℤ => ((z : ℝ) ^ 2) ^ m * ((z : ℝ) ^ (k + 1))⁻¹ ^ 2) ↔ m ≤ k := by
  constructor
  · intro h
    by_contra hmk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_not_le hmk)
    have h1 : Summable fun z : ℤ => ((z : ℝ) ^ 2) ^ (k + 1 + j) * ((z : ℝ) ^ (k + 1))⁻¹ ^ 2 +
        if z = 0 then (1 : ℝ) else 0 := h.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
    have h2 : Summable fun _ : ℤ => (1 : ℝ) := by
      refine Summable.of_nonneg_of_le (fun _ => zero_le_one) (fun z => ?_) h1
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · have hz' : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
        have hsq : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
          exact (one_le_sq_iff_one_le_abs _).2 this
        have hval : ((z : ℝ) ^ 2) ^ (k + 1 + j) * ((z : ℝ) ^ (k + 1))⁻¹ ^ 2 =
            ((z : ℝ) ^ 2) ^ j := by
          field_simp
          ring
        rw [hval, if_neg hz, add_zero]
        exact one_le_pow₀ hsq
    exact one_ne_zero ((summable_const_iff (1 : ℝ)).1 h2)
  · intro hmk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
    have h1 : Summable fun z : ℤ => 1 / (z : ℝ) ^ (2 * (j + 1)) :=
      Real.summable_one_div_int_pow.2 (by omega)
    refine h1.congr fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hz' : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz
      field_simp
      ring

/-- **The Sobolev classes of the circle are all different.**  For every `k` there is a square
integrable complex function on the circle `ℝ / ℤ` which is of class `L²_m` exactly for `m ≤ k`:
the function with the Fourier coefficients `1 / n ^ (k + 1)` for `n ≠ 0`. -/
theorem exists_memFrameL2Sobolev_torusFrame_iff_le (k : ℕ) :
    ∃ f : FlatTorus 1 → ℂ, ∀ m : ℕ,
      MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 1)) m f ↔ m ≤ k := by
  have hre : ∀ m : ℕ, (Summable fun n : Fin 1 → ℤ =>
      (∑ j, (n j : ℝ) ^ 2) ^ m * ‖(((n 0 : ℤ) : ℂ) ^ (k + 1))⁻¹‖ ^ 2) ↔ m ≤ k := by
    intro m
    rw [← summable_int_sq_pow_mul_inv_iff k m,
      ← (Equiv.funUnique (Fin 1) ℤ).summable_iff]
    refine summable_congr fun n => ?_
    have hn : ‖(((n 0 : ℤ) : ℂ) ^ (k + 1))⁻¹‖ ^ 2 = (((n 0 : ℤ) : ℝ) ^ (k + 1))⁻¹ ^ 2 := by
      rw [norm_inv, norm_pow, Complex.norm_intCast, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
        mul_comm (k + 1) 2, pow_mul |((n 0 : ℤ) : ℝ)|, sq_abs, ← pow_mul]
    simp only [Fin.sum_univ_one, hn, Function.comp_apply, Equiv.funUnique_apply,
      Fin.default_eq_zero]
  have ha : Summable fun n : Fin 1 → ℤ => ‖(((n 0 : ℤ) : ℂ) ^ (k + 1))⁻¹‖ ^ 2 := by
    have h0 := (hre 0).2 (Nat.zero_le k)
    simpa using h0
  obtain ⟨f, hf, hc⟩ := exists_memLp_mFourierCoeff_eq ha
  refine ⟨f, fun m => ?_⟩
  rw [memFrameL2Sobolev_torusFrame_iff_summable, ← hre m]
  simp only [hc, hf, true_and]

end FlatTorus

end Manifold
