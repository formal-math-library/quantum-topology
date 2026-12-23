/-
The sign of a Chebyshev-threaded band at a flat event.
-/
import Canon.Lemmas.Skein.Transparency.FlatModel

/-!
# The sign of a flat event for Chebyshev polynomials

For a complex number `ξ` with `ξ ^ (4N) = 1`, `ξ ^ (2N)` is a square root of `1`, and a band
threaded by the Chebyshev polynomial `T_N` passes through the moving band of a flat event up to
the factor `ξ ^ (2N)`.  For `N = d k`, `d` the order of `ξ⁴`, this follows from the case of `T_d`
and `T_N = T_k ∘ T_d`.

## Main results

* `Skein.Transparency.pow_two_mul_mul_self`: `ξ ^ (2N)` is a square root of `1`.
* `Skein.Transparency.aeval_chebyshev_mul_of_skewCommute`: the polynomials `T_k` carry a skew
  commutation to the power `k` of its sign.
* `Skein.IsFlatEvent.exists_pos_germThread_chebyshev`: the sign of a flat event.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

/-- If `ξ⁴` is an `N`-th root of unity, then `ξ ^ (2N)` is a square root of `1`. -/
theorem Transparency.pow_two_mul_mul_self {ξ : ℂ} {N : ℕ} (hξ : (ξ ^ 4) ^ N = 1) :
    ξ ^ (2 * N) * ξ ^ (2 * N) = 1 := by
  rw [← hξ, ← pow_mul, ← pow_add]
  ring_nf

/-- If `x y = μ y x` with `μ² = 1`, then `T_k(x) y = μ ^ k y T_k(x)`. -/
theorem Transparency.aeval_chebyshev_mul_of_skewCommute {B : Type*} [Ring B] [Algebra ℂ B]
    {x y : B} {μ : ℂ} (hμ : μ * μ = 1) (h : x * y = μ • (y * x)) (k : ℕ) :
    aeval x (Chebyshev.C ℂ k) * y = μ ^ k • (y * aeval x (Chebyshev.C ℂ k)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [map_ofNat, two_mul, mul_two]
  | one => simpa using h
  | more n ih₁ ih₂ =>
    have hC : Chebyshev.C ℂ ((n + 2 : ℕ) : ℤ) =
        X * Chebyshev.C ℂ ((n + 1 : ℕ) : ℤ) - Chebyshev.C ℂ (n : ℤ) := by
      push_cast
      exact Chebyshev.C_add_two ℂ n
    have hμn : μ ^ (n + 2) = μ ^ n := by rw [pow_add, sq, hμ, mul_one]
    rw [hC, map_sub, map_mul, aeval_X, sub_mul, mul_assoc, ih₂, ih₁, mul_smul_comm, ← mul_assoc,
      h, smul_mul_assoc, mul_assoc, smul_smul, ← pow_succ, mul_sub, smul_sub, hμn]

/-- Threaded by `T_N`, a curve of the once-punctured torus passes through a curve crossing it
once at the cost of `ξ ^ (2N)`, for every positive `N` with `ξ ^ (4N) = 1`. -/
theorem Transparency.chebyshev_slopeClass_mul_comm_of_pow_eq_one
    {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : ((ξ : ℂ) ^ 4) ^ N = 1)
    {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1) :
    aeval (Punctured.slopeClass o' ℂ ξ u) (Chebyshev.C ℂ N) * Punctured.slopeClass o' ℂ ξ v =
      (ξ : ℂ) ^ (2 * N) • (Punctured.slopeClass o' ℂ ξ v *
        aeval (Punctured.slopeClass o' ℂ ξ u) (Chebyshev.C ℂ N)) := by
  obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one hξ
  have hd : 0 < orderOf ((ξ : ℂ) ^ 4) :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hξ⟩)
  have key := (Punctured.chebyshev_slopeClass_mul_comm hp ξ hd (IsPrimitiveRoot.orderOf _) h).1
  have hC : Chebyshev.C ℂ (N : ℤ) =
      (Chebyshev.C ℂ (k : ℤ)).comp (Chebyshev.C ℂ (orderOf ((ξ : ℂ) ^ 4) : ℤ)) := by
    rw [← Chebyshev.C_mul]
    exact congrArg _ (by rw [hk]; push_cast; ring)
  rw [hC, aeval_comp, Transparency.aeval_chebyshev_mul_of_skewCommute
    (Transparency.pow_two_mul_mul_self (IsPrimitiveRoot.orderOf _).pow_eq_one) key k, ← pow_mul,
    mul_assoc, ← hk]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ}
  {B : ℝ → Fin n → ℝ × ℝ → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n}
  {s₁ s₂ δ r : ℝ}

/-- **The sign of a flat event.**  With `T_N` threaded along the fixed band of a flat event and
the variable along the moving one, the threadings shortly after and shortly before the event
differ by the factor `ξ ^ (2N)`. -/
theorem IsFlatEvent.exists_pos_germThread_chebyshev (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (o : Manifold.Orientation I M) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : ((ξ : ℂ) ^ 4) ^ N = 1) (P : Fin n → ℂ[X])
    (hP₁ : P i₁ = Chebyshev.C ℂ N) (hP₂ : P i₂ = X) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ ∀ v ∈ Ioc 0 d,
      germThread o ξ P (B v) = (ξ : ℂ) ^ (2 * N) • germThread o ξ P (B (-v)) :=
  h.exists_pos_germThread_eq_smul o ξ
    (Transparency.chebyshev_slopeClass_mul_comm_of_pow_eq_one (o' := KCF.torusOr)
      (Manifold.Orientation.restrictOpens_preserves Surface.torusOrientation
        Surface.puncturedTorus) ξ hN hξ (u := (1, 0)) (v := (0, 1)) (by norm_num))
    (Transparency.pow_two_mul_mul_self hξ) P hP₁ hP₂

end Skein
