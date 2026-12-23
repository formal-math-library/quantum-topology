/-
The product-to-sum formula for Chebyshev-threaded curves in the twice-punctured disc, assembled
from a plumbing embedding of the thickened punctured torus and the images of four of its curves.
-/
import Canon.Lemmas.Skein.Punctured.ChebyshevProduct
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingImages

/-!
# Assembly of the product-to-sum formula for Chebyshev-threaded curves

Let `ξ ^ 4` be a primitive `N`-th root of unity.  The formula
`T_N(γ) = ξ ^ (-N²) T_N(y) + ξ ^ (N²) T_N(x₁) T_N(x₂)` in the skein algebra of the twice-punctured
disc follows from the identity
`T_N(x_(1,1)) T_N(x_(0,1)) = ξ ^ (N²) T_N(x_(1,2)) + ξ ^ (-N²) T_N(x_(1,0))` between the classes of
four curves of the once-punctured torus, pushed forward by an embedding of the thickened
punctured torus in the thickened disc under which the four curves become `x₁`, `x₂`, the loop `y`
with one kink and the figure-eight knot `γ`; threading `T_N` along the kinked loop gives
`(-1) ^ N ξ ^ (-(N² + 2 N)) T_N(y)`.  This file carries out the deduction, with the embedding
given by plumbing data in the plane and the four images as hypotheses.

## Main results

* `Skein.TwicePuncturedDisc.neg_zpow_sq_mul_eq`: the identity of roots of unity
  `-(ξ ^ (N²))² ((-1) ^ N ξ ^ (-(N² + 2 N))) = ξ ^ (-N²)`.
* `Skein.TwicePuncturedDisc.thread_eightLoop_of_linearMap`: the deduction for a linear map from
  any algebra.
* `Skein.TwicePuncturedDisc.thread_eightLoop_of_isPlumbingData`: the deduction from plumbing
  data and the images of the four curves.
-/

open Polynomial TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

open Skein.Punctured

/-- If `ξ ^ 4` is a primitive `N`-th root of unity, `N ≥ 1`, then `ξ ^ (2 N (N - 1))` is `1` for
odd `N` and `-1` for even `N`, in the form `(-1) ^ N ξ ^ (2 N²) = -ξ ^ (2 N)`. -/
theorem neg_one_pow_mul_pow_eq {N : ℕ} (hN : 0 < N) {ξ : ℂ}
    (hξ : IsPrimitiveRoot (ξ ^ 4) N) : (-1) ^ N * ξ ^ (2 * N ^ 2) = -ξ ^ (2 * N) := by
  have h1 : (ξ ^ (2 * N)) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * N * 2 = 4 * N by ring, pow_mul]
    exact hξ.pow_eq_one
  have h0 : ξ ^ (2 * N ^ 2) = (ξ ^ (2 * N)) ^ N := by
    rw [← pow_mul]
    congr 1
    ring
  rw [h0]
  rcases Nat.even_or_odd N with he | ho
  · obtain ⟨m, rfl⟩ := he
    have hm : 0 < m := by omega
    have h2 : ξ ^ (2 * (m + m)) = -1 := by
      have h3 : (ξ ^ 4) ^ m ≠ 1 := hξ.pow_ne_one_of_pos_of_lt hm.ne' (by omega)
      have h4 : (ξ ^ (2 * (m + m)) - 1) * (ξ ^ (2 * (m + m)) + 1) = 0 := by
        linear_combination h1
      rcases mul_eq_zero.1 h4 with h5 | h5
      · refine absurd ?_ h3
        rw [← pow_mul, show 4 * m = 2 * (m + m) by ring]
        exact sub_eq_zero.1 h5
      · exact eq_neg_of_add_eq_zero_left h5
    rw [h2, Even.neg_one_pow ⟨m, rfl⟩]
    norm_num
  · obtain ⟨m, rfl⟩ := ho
    rw [pow_succ (ξ ^ (2 * (2 * m + 1))) (2 * m), pow_mul (ξ ^ (2 * (2 * m + 1))) 2 m, h1, one_pow,
      one_mul, Odd.neg_one_pow ⟨m, rfl⟩]
    ring

/-- If `ξ ^ 4` is a primitive `N`-th root of unity, `N ≥ 1`, then
`-(ξ ^ (N²))² ((-1) ^ N ξ ^ (-(N² + 2 N))) = ξ ^ (-N²)`. -/
theorem neg_zpow_sq_mul_eq {N : ℕ} (hN : 0 < N) (ξ : ℂˣ)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    -((ξ : ℂ) ^ ((N : ℤ) ^ 2)) ^ 2 * ((-1) ^ N * (ξ : ℂ) ^ (-((N : ℤ) ^ 2 + 2 * N))) =
      (ξ : ℂ) ^ (-(N : ℤ) ^ 2) := by
  have h := neg_one_pow_mul_pow_eq hN hξ
  have hξ0 : (ξ : ℂ) ≠ 0 := ξ.ne_zero
  have e1 : ((ξ : ℂ) ^ ((N : ℤ) ^ 2)) ^ 2 = (ξ : ℂ) ^ (2 * N ^ 2) := by
    rw [← zpow_natCast (ξ : ℂ) (2 * N ^ 2), ← zpow_natCast _ 2, ← zpow_mul]
    congr 1
    push_cast
    ring
  have e2 : (ξ : ℂ) ^ (-((N : ℤ) ^ 2 + 2 * N)) =
      (ξ : ℂ) ^ (-(N : ℤ) ^ 2) * ((ξ : ℂ) ^ (2 * N))⁻¹ := by
    rw [← zpow_natCast (ξ : ℂ) (2 * N), ← zpow_neg, ← zpow_add₀ hξ0]
    congr 1
    push_cast
    ring
  have hne : (ξ : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ hξ0
  rw [e1, e2]
  field_simp
  linear_combination -h

/-- **Assembly of the product-to-sum formula, abstract form.**  Let `ξ ^ 4` be a primitive `N`-th
root of unity, `N ≥ 1`.  Let `K` be an algebra with elements `a`, `b`, `c`, `d` such that
`T_N(a) T_N(b) = ξ ^ (N²) T_N(c) + ξ ^ (-N²) T_N(d)`, and `Φ` a linear map from `K` to the skein
algebra of the twice-punctured disc at the parameter `ξ` which sends `T_N(a) T_N(b)` to
`T_N(x₁) T_N(x₂)`, `T_N(d)` to `T_N(γ)` for the figure-eight knot `γ`, and `T_N(c)` to
`(-1) ^ N ξ ^ (-(N² + 2 N)) T_N(y)`.  Then
`T_N(γ) = ξ ^ (-N²) T_N(y) + ξ ^ (N²) T_N(x₁) T_N(x₂)`. -/
theorem thread_eightLoop_of_linearMap {N : ℕ} (hN : 0 < N) (ξ : ℂˣ)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) {K : Type*} [Ring K] [Algebra ℂ K] {a b c d : K}
    (hK : aeval a (Chebyshev.C ℂ N) * aeval b (Chebyshev.C ℂ N) =
      (ξ : ℂ) ^ ((N : ℤ) ^ 2) • aeval c (Chebyshev.C ℂ N) +
        (ξ : ℂ) ^ (-(N : ℤ) ^ 2) • aeval d (Chebyshev.C ℂ N))
    (Φ : K →ₗ[ℂ] SkeinModule (thickenedOrientation orientation) ℂ ξ)
    (hab : Φ (aeval a (Chebyshev.C ℂ N) * aeval b (Chebyshev.C ℂ N)) =
      threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
          (fun _ => firstLoop) *
        threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
          fun _ => secondLoop)
    (hd : Φ (aeval d (Chebyshev.C ℂ N)) =
      threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        fun _ => eightLoop)
    (hc : Φ (aeval c (Chebyshev.C ℂ N)) =
      ((-1) ^ N * (ξ : ℂ) ^ (-((N : ℤ) ^ 2 + 2 * N))) •
        threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
          fun _ => outerLoop) :
    (threadFamily _ ξ (fun _ => Chebyshev.C ℂ N) (fun _ : Fin 1 => eightLoop) :
        SkeinModule (thickenedOrientation orientation) ℂ ξ) =
      (ξ : ℂ) ^ (-(N : ℤ) ^ 2) •
          threadFamily _ ξ (fun _ => Chebyshev.C ℂ N) (fun _ : Fin 1 => outerLoop) +
        (ξ : ℂ) ^ ((N : ℤ) ^ 2) •
          (threadFamily _ ξ (fun _ => Chebyshev.C ℂ N) (fun _ : Fin 1 => firstLoop) *
            threadFamily _ ξ (fun _ => Chebyshev.C ℂ N) (fun _ : Fin 1 => secondLoop)) := by
  have h := congrArg Φ hK
  rw [hab, map_add, map_smul, map_smul, hc, hd] at h
  have hξ0 : (ξ : ℂ) ≠ 0 := ξ.ne_zero
  have hinv : (ξ : ℂ) ^ ((N : ℤ) ^ 2) * (ξ : ℂ) ^ (-(N : ℤ) ^ 2) = 1 := by
    rw [← zpow_add₀ hξ0, add_neg_cancel, zpow_zero]
  rw [← neg_zpow_sq_mul_eq hN ξ hξ, h]
  simp only [smul_add, smul_smul]
  rw [show (ξ : ℂ) ^ ((N : ℤ) ^ 2) * (ξ : ℂ) ^ (-(N : ℤ) ^ 2) = 1 from hinv, one_smul]
  module

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}

/-- **Assembly of the product-to-sum formula from a plumbing embedding.**  Let `ξ ^ 4` be a
primitive `N`-th root of unity, `N ≥ 1`, and let `F`, `g`, `φ` be plumbing data, so that
`(x, t) ↦ (F q, g q + φ t)` is an orientation-preserving embedding of the thickened punctured
torus in the thickened twice-punctured disc.  Let `cX`, `cY`, `cC`, `cD` be lifts of simple closed
curves of the punctured torus of slopes `(1, 1)`, `(0, 1)`, `(1, 2)`, `(1, 0)`, and consider the
vertical bands over their images under `F`, with the heights `g` along the curve shifted by the
midpoint of `φ (m - r)` and `φ (m + r)` and half the distance of these two numbers as
half-height, the band of `cX` lying above that of `cY` wherever the two image curves meet.  If
threading `T_N` along these four bands gives `T_N(x₁)`, `T_N(x₂)`,
`(-1) ^ N ξ ^ (-(N² + 2 N)) T_N(y)` and `T_N(γ)`, then
`T_N(γ) = ξ ^ (-N²) T_N(y) + ξ ^ (N²) T_N(x₁) T_N(x₂)`.

The proof applies the homomorphism induced by the embedding to the identity
`T_N(x_(1,1)) T_N(x_(0,1)) = ξ ^ (N²) T_N(x_(1,2)) + ξ ^ (-N²) T_N(x_(1,0))` of the skein algebra
of the punctured torus. -/
theorem thread_eightLoop_of_isPlumbingData {N : ℕ} (hN : 0 < N) (ξ : ℂˣ)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) (h : IsPlumbingData F g φ)
    {cX cY cC cD : ℝ → ℝ × ℝ} (hcX : IsPLoop cX (1, 1)) (hcY : IsPLoop cY (0, 1))
    (hcC : IsPLoop cC (1, 2)) (hcD : IsPLoop cD (1, 0))
    {mX rX mY rY mC rC mD rD : ℝ} (hrX : 0 < rX) (hrY : 0 < rY) (hrC : 0 < rC) (hrD : 0 < rD)
    (hm : mY + rY < mX - rX)
    (habove : ∀ s s', F (cX s) = F (cY s') →
      g (cY s') + φ (mY + rY) < g (cX s) + φ (mX - rX))
    (hX : threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        (fun _ => verticalBand (fun s => toDisc (F (cX s)))
          (fun s => g (cX s) + (φ (mX + rX) + φ (mX - rX)) / 2)
          ((φ (mX + rX) - φ (mX - rX)) / 2)) =
      threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        fun _ => firstLoop)
    (hY : threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        (fun _ => verticalBand (fun s => toDisc (F (cY s)))
          (fun s => g (cY s) + (φ (mY + rY) + φ (mY - rY)) / 2)
          ((φ (mY + rY) - φ (mY - rY)) / 2)) =
      threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        fun _ => secondLoop)
    (hD : threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        (fun _ => verticalBand (fun s => toDisc (F (cD s)))
          (fun s => g (cD s) + (φ (mD + rD) + φ (mD - rD)) / 2)
          ((φ (mD + rD) - φ (mD - rD)) / 2)) =
      threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        fun _ => eightLoop)
    (hC : threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
        (fun _ => verticalBand (fun s => toDisc (F (cC s)))
          (fun s => g (cC s) + (φ (mC + rC) + φ (mC - rC)) / 2)
          ((φ (mC + rC) - φ (mC - rC)) / 2)) =
      ((-1) ^ N * (ξ : ℂ) ^ (-((N : ℤ) ^ 2 + 2 * N))) •
        threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Chebyshev.C ℂ N)
          fun _ => outerLoop) :
    (threadFamily _ ξ (fun _ => Chebyshev.C ℂ N) (fun _ : Fin 1 => eightLoop) :
        SkeinModule (thickenedOrientation orientation) ℂ ξ) =
      (ξ : ℂ) ^ (-(N : ℤ) ^ 2) •
          threadFamily _ ξ (fun _ => Chebyshev.C ℂ N) (fun _ : Fin 1 => outerLoop) +
        (ξ : ℂ) ^ ((N : ℤ) ^ 2) •
          (threadFamily _ ξ (fun _ => Chebyshev.C ℂ N) (fun _ : Fin 1 => firstLoop) *
            threadFamily _ ξ (fun _ => Chebyshev.C ℂ N) (fun _ : Fin 1 => secondLoop)) := by
  have hK := chebyshev_slopeClass_mul
    (Manifold.Orientation.restrictOpens_preserves Surface.torusOrientation Surface.puncturedTorus)
    ξ hN hξ (u := (1, 1)) (v := (0, 1)) (by norm_num)
  rw [show ((1 : ℤ), (1 : ℤ)) + (0, 1) = (1, 2) from rfl,
    show ((1 : ℤ), (1 : ℤ)) - (0, 1) = (1, 0) from rfl] at hK
  refine thread_eightLoop_of_linearMap hN ξ hξ hK
    (SkeinModule.map _ (thickenedOrientation orientation) ℂ ξ (plumbingMap F g φ)) ?_ ?_ ?_
  · rw [h.map_aeval_slopeClass_mul hcX hcY (by simp) (by simp) hrX hrY hm habove, hX, hY]
  · rw [h.map_aeval_slopeClass hcD (by simp) mD hrD, hD]
  · rw [h.map_aeval_slopeClass hcC (by simp) mC hrC, hC]

end Skein.TwicePuncturedDisc
