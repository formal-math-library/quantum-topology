/-
The skein relation for the threading of a Chebyshev polynomial at a crossing of two components.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossLambda
import Canon.Lemmas.Skein.Punctured.ChebyshevProduct
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Threading `T_N` at a crossing of two components

At a crossing of two different bands of a family, all threadings along the family, the family
with the crossing changed and the two smoothings are the images under one linear map of elements
of the skein algebra of the once-punctured torus (`Skein.KCF.exists_crossLambda`).  The product
formula `T_N(x₁₀) T_N(x₀₁) = ξ ^ N² T_N(x₁₁) + ξ ^ (-N²) T_N(x₁,₋₁)` of the torus
(`Skein.Punctured.chebyshev_slopeClass_mul`) is carried by this map to the skein relation, with
the scalar `ξ ^ N²`, for the threading of the Chebyshev polynomial `T_N`.

## Main results

* `Skein.KCF.thread_chebyshev_of_crossing_of_ne`: the relation at a crossing of two different
  bands.
-/

open Set Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The skein relation for the threading of `T_N` at a crossing of two different bands.**  Let
`ξ⁴` be a primitive `N`-th root of unity and let the bands `i₁ ≠ i₂` of the family `b` cross in
the ball `φ`.  For families of bands `b₀`, `b₁` sweeping out the `0`-smoothing and the
`∞`-smoothing of the crossing, the threading of the Chebyshev polynomial `T_N` along `b` is
`ξ ^ N²` times the threading along `b₀` plus `ξ ^ (-N²)` times the threading along `b₁`. -/
theorem thread_chebyshev_of_crossing_of_ne [T2Space M] (o : Manifold.Orientation I M)
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hne : i₁ ≠ i₂)
    {n₀ n₁ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → M} {b₁ : Fin n₁ → ℝ × ℝ → M}
    (hb₀ : IsBandFamily I b₀) (hb₁ : IsBandFamily I b₁)
    (h0 : bandSet b₀ = smoothingSet φ b zeroSmoothing)
    (h1 : bandSet b₁ = smoothingSet φ b inftySmoothing) :
    threadFamily o ξ (fun _ => Chebyshev.C ℂ N) b =
      (ξ : ℂ) ^ ((N : ℤ) ^ 2) • threadFamily o ξ (fun _ => Chebyshev.C ℂ N) b₀ +
        (ξ : ℂ) ^ (-(N : ℤ) ^ 2) • threadFamily o ξ (fun _ => Chebyshev.C ℂ N) b₁ := by
  obtain ⟨Λ, hΛ, -, hΛ0, hΛ1⟩ :=
    exists_crossLambda o ℂ ξ h hne (fun _ => Chebyshev.C ℂ N)
  have hp := Manifold.Orientation.restrictOpens_preserves Surface.torusOrientation
    Surface.puncturedTorus
  have key := Punctured.chebyshev_slopeClass_mul (o' := torusOr) hp ξ hN hξ
    (u := (1, 0)) (v := (0, 1)) (by norm_num)
  have hΛ' := hΛ (Chebyshev.C ℂ N) (Chebyshev.C ℂ N)
  rw [Function.update_eq_self_iff.2 rfl, Function.update_eq_self_iff.2 rfl] at hΛ'
  rw [← hΛ', key, map_add, map_smul, map_smul]
  have e1 : ((1 : ℤ), (0 : ℤ)) + (0, 1) = (1, 1) := by ext <;> simp
  have e2 : ((1 : ℤ), (0 : ℤ)) - (0, 1) = (1, -1) := by ext <;> simp
  rw [e1, e2, hΛ0 _ (fun _ _ _ => rfl) n₀ b₀ hb₀ h0, hΛ1 _ (fun _ _ _ => rfl) n₁ b₁ hb₁ h1]

end Skein.KCF
