/-
The skein relation for the threading of a Chebyshev polynomial at a skein triple whose crossing
is between two different bands.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingRelation
import Canon.Lemmas.Skein.ChebyshevFrobenius.SkeinTripleAt
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadLink

/-!
# Threading `T_N` along a skein triple of two components

The skein relation for the threading of the Chebyshev polynomial `T_N` at a crossing of two
different bands of a family (`Skein.KCF.thread_chebyshev_of_crossing_of_ne`) is read on framed
links: for a skein triple `L₊`, `L₀`, `L∞` whose crossing is between two different bands of
`L₊`, the threading along `L₊` is `ε` times the threading along `L₀` plus `ε⁻¹` times the
threading along `L∞`, with `ε = ξ ^ N²`.

## Main results

* `Skein.KCF.threadLink_chebyshev_of_isSkeinTripleAt_of_ne`: the relation on framed links.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **The skein relation for the threading of `T_N` along a skein triple of two components.**
Let `ξ⁴` be a primitive `N`-th root of unity and `ε = ξ ^ N²`.  For a skein triple `L₊`, `L₀`,
`L∞` at a crossing of two different bands `i₁ ≠ i₂` of `L₊`, threading the Chebyshev polynomial
`T_N` along `L₊` is `ε` times threading it along `L₀` plus `ε⁻¹` times threading it along
`L∞`. -/
theorem threadLink_chebyshev_of_isSkeinTripleAt_of_ne (o : Manifold.Orientation I M) (ξ : ℂˣ)
    {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) (hne : i₁ ≠ i₂) :
    threadLink o ξ (Chebyshev.C ℂ N) Lp =
      ((ξ ^ N ^ 2 : ℂˣ) : ℂ) • threadLink o ξ (Chebyshev.C ℂ N) L0 +
        (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • threadLink o ξ (Chebyshev.C ℂ N) Li := by
  obtain ⟨n₀, b₀, hb₀, hL0⟩ := L0.exists_bands
  obtain ⟨n₁, b₁, hb₁, hLi⟩ := Li.exists_bands
  have hL0' : (L0 : Set M) = bandSet b₀ := hL0
  have hLi' : (Li : Set M) = bandSet b₁ := hLi
  have key := thread_chebyshev_of_crossing_of_ne o ξ hN hξ h.isCrossing hne hb₀ hb₁
    (hL0'.symm.trans h.coe_zero) (hLi'.symm.trans h.coe_infty)
  have e1 : ((ξ ^ N ^ 2 : ℂˣ) : ℂ) = (ξ : ℂ) ^ ((N : ℤ) ^ 2) := by
    rw [Units.val_pow_eq_pow_val]
    exact_mod_cast (zpow_natCast (ξ : ℂ) (N ^ 2)).symm
  have e2 : (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) = (ξ : ℂ) ^ (-(N : ℤ) ^ 2) := by
    rw [zpow_neg, ← e1, Units.val_inv_eq_inv_val]
  rw [threadLink_eq o ξ _ h.bands h.coe_eq, threadLink_eq o ξ _ hb₀ hL0',
    threadLink_eq o ξ _ hb₁ hLi', key, e1, e2]

end Skein.KCF
