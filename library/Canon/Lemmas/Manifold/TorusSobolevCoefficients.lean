/-
The Sobolev class `L²_1` of vector valued functions on the flat torus in cosine and sine
coefficients.
-/
import Canon.Lemmas.Manifold.TorusSobolevFourier

/-!
# The class `L²_1` on the flat torus in cosine and sine coefficients

For functions on the flat torus `ℝᵈ / ℤᵈ` with values in a finite-dimensional real vector space
the Sobolev class `L²_1` of the coordinate frame is the classical one of Fourier analysis: the
function is square integrable and the family `|n|² (|c n|² + |s n|²)` of its cosine and sine
coefficients `Manifold.FlatTorus.cosCoeff`, `Manifold.FlatTorus.sinCoeff` is summable.

## Main results

* `Manifold.FlatTorus.memFrameL2Sobolev_one_torusFrame_iff_summable_coeff`: the characterisation.
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The class `L²_1` on the flat torus in cosine and sine coefficients.**  A function `F` on
the flat torus with values in a finite-dimensional real vector space is of class `L²_1` for the
coordinate frame if and only if it is square integrable and the family
`|n|² (|c n|² + |s n|²)` is summable over `n ∈ ℤᵈ`, where `c n` and `s n` are the cosine and sine
coefficients of `F` and `|n|² = ∑ j, (n j)²`. -/
theorem memFrameL2Sobolev_one_torusFrame_iff_summable_coeff {F : FlatTorus d → V} :
    MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) 1 F ↔
      MemLp F 2 (haar d) ∧ Summable fun n : Fin d → ℤ =>
        (∑ j, (n j : ℝ) ^ 2) * (‖cosCoeff n F‖ ^ 2 + ‖sinCoeff n F‖ ^ 2) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hterm : ∀ (i : Fin d) (n : Fin d → ℤ),
      ‖(2 * π * n i) • sinCoeff n F‖ ^ 2 + ‖-((2 * π * n i) • cosCoeff n F)‖ ^ 2 =
        (2 * π) ^ 2 * ((n i : ℝ) ^ 2 * (‖cosCoeff n F‖ ^ 2 + ‖sinCoeff n F‖ ^ 2)) := by
    intro i n
    rw [norm_neg, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp only [MemFrameL2Sobolev, frameVolume_torusFrame_eq_haar]
  constructor
  · rintro ⟨hF, g, hg⟩
    refine ⟨hF, ?_⟩
    have hsum : ∀ i : Fin d, Summable fun n : Fin d → ℤ =>
        (n i : ℝ) ^ 2 * (‖cosCoeff n F‖ ^ 2 + ‖sinCoeff n F‖ ^ 2) := by
      intro i
      have h1 := summable_norm_sq_cosCoeff_add_sinCoeff (hg i).2
      have h2 : (fun n : Fin d → ℤ => ‖cosCoeff n (g i)‖ ^ 2 + ‖sinCoeff n (g i)‖ ^ 2) =
          fun n : Fin d → ℤ => (2 * π) ^ 2 *
            ((n i : ℝ) ^ 2 * (‖cosCoeff n F‖ ^ 2 + ‖sinCoeff n F‖ ^ 2)) := by
        funext n
        rw [cosCoeff_of_isWeakFrameDeriv (hg i).1 n, sinCoeff_of_isWeakFrameDeriv (hg i).1 n,
          hterm]
      rw [h2] at h1
      exact (summable_mul_left_iff (by positivity)).1 h1
    have htot := summable_sum fun i (_ : i ∈ Finset.univ) => hsum i
    refine htot.congr fun n => ?_
    rw [Finset.sum_mul]
  · rintro ⟨hF, hs⟩
    refine ⟨hF, ?_⟩
    have hle : ∀ (i : Fin d) (n : Fin d → ℤ), (n i : ℝ) ^ 2 ≤ ∑ j, (n j : ℝ) ^ 2 := fun i n =>
      Finset.single_le_sum (f := fun j => (n j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have hexi : ∀ i : Fin d, ∃ G : FlatTorus d → V, MemLp G 2 (haar d) ∧
        ∀ n, cosCoeff n G = (2 * π * n i) • sinCoeff n F ∧
          sinCoeff n G = -((2 * π * n i) • cosCoeff n F) := by
      intro i
      refine exists_memLp_cosCoeff_sinCoeff_eq ?_ (fun n => ?_) (fun n => ?_)
      · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
          (hs.mul_left ((2 * π) ^ 2))
        rw [hterm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (hle i n) (by positivity)
      · rw [sinCoeff_neg, Pi.neg_apply, smul_neg, ← neg_smul]
        congr 1
        push_cast
        ring
      · rw [cosCoeff_neg, Pi.neg_apply, neg_neg, ← neg_smul]
        congr 1
        push_cast
        ring
    choose G hG2 hGc using hexi
    exact ⟨G, fun i => ⟨isWeakFrameDeriv_of_cosCoeff_sinCoeff hF (hG2 i)
      (fun n => (hGc i n).1) (fun n => (hGc i n).2), hG2 i⟩⟩

end FlatTorus

end Manifold
