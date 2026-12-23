import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.Equality
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureKnot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.ConnectedSumGrowth
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.JSJSum
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot

/-!
# From Kashaev's conjecture to the growth of coloured Jones values

Kashaev's invariant is the reduced coloured Jones value at the root of unity, and a positive limit
of logarithms needs values that are not zero. So Kashaev's conjecture for the hyperbolic knots
gives non-vanishing and growth rate for them and, by multiplicativity, for their connected sums.
-/

noncomputable section

open Filter Topology Real

namespace Canon.Knot

/-- Kashaev's limit for the braids that close to a knot, with a positive volume, is the limit of
the coloured Jones values of all its diagrams, which are then eventually non-zero. -/
theorem tendsto_log_norm_of_kashaev {K : Knot} {v : ℝ} (hv : 0 < v)
    (h : ∀ (n : ℕ) (w : BraidWord (n + 1)), w.closureDiagram.Represents K.1 →
      Tendsto (fun N : ℕ => 2 * π * (log ‖w.kashaevInvariant N‖ / N)) atTop (𝓝 v)) :
    ∀ D : LinkDiagram, D.Represents K.1 →
      (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
      Tendsto (fun N : ℕ => log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖ / N)
        atTop (𝓝 (v / (2 * π))) := by
  intro D hD
  obtain ⟨m, w, hm, hw⟩ := MelvinMorton.exists_closureDiagram_represents K
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hw' := h n w hw
  have heq : ∀ᶠ N : ℕ in atTop,
      w.kashaevInvariant N = D.reducedColoredJonesValue N (2 * π * Complex.I / N) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact Kashaev.kashaevInvariant_eq_reducedColoredJonesValue hw hD (hw.isKnotDiagram_iff.2 K.2) hN
  refine ⟨?_, ?_⟩
  · filter_upwards [heq, hw'.eventually (eventually_gt_nhds hv)] with N hN hpos h0
    rw [hN, h0] at hpos
    simp at hpos
  · refine ((hw'.div_const (2 * π)).congr' ?_)
    filter_upwards [heq] with N hN
    rw [hN, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero pi_ne_zero)]

/-- Kashaev's conjecture gives the growth rate of a hyperbolic knot: its volume over `2π`. -/
theorem tendsto_log_norm_of_kashaev_of_isHyperbolicKnot
    (hKashaev : ∀ (K : Knot) (v : ℝ), IsHyperbolicKnot K.1.sphereImage →
      HasHyperbolicVolume ↥(K.1.sphereImage)ᶜ v →
        ∀ (n : ℕ) (w : BraidWord (n + 1)), w.closureDiagram.Represents K.1 →
          Tendsto (fun N : ℕ => 2 * π * (log ‖w.kashaevInvariant N‖ / N)) atTop (𝓝 v))
    {K : Knot} (hK : IsHyperbolicKnot K.1.sphereImage) {v : ℝ}
    (hv : HasHyperbolicVolume ↥(K.1.sphereImage)ᶜ v) :
    ∀ D : LinkDiagram, D.Represents K.1 →
      (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
      Tendsto (fun N : ℕ => log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖ / N)
        atTop (𝓝 (v / (2 * π))) :=
  tendsto_log_norm_of_kashaev hv.pos (hKashaev K v hK hv)

/-- Kashaev's conjecture gives the growth rate of a connected sum of hyperbolic knots: the sum of
their volumes over `2π`. -/
theorem IsConnectedSumList.tendsto_log_norm_of_kashaev
    (hKashaev : ∀ (K : Knot) (v : ℝ), IsHyperbolicKnot K.1.sphereImage →
      HasHyperbolicVolume ↥(K.1.sphereImage)ᶜ v →
        ∀ (n : ℕ) (w : BraidWord (n + 1)), w.closureDiagram.Represents K.1 →
          Tendsto (fun N : ℕ => 2 * π * (log ‖w.kashaevInvariant N‖ / N)) atTop (𝓝 v))
    {Ks : List Knot} {K : Knot} (hK : IsConnectedSumList Ks K)
    (hP : ∀ P ∈ Ks, IsHyperbolicKnot P.1.sphereImage) {vol : Knot → ℝ}
    (hvol : ∀ P ∈ Ks, HasHyperbolicVolume ↥(P.1.sphereImage)ᶜ (vol P)) :
    ∀ D : LinkDiagram, D.Represents K.1 →
      (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
      Tendsto (fun N : ℕ => log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖ / N)
        atTop (𝓝 ((Ks.map vol).sum / (2 * π))) := by
  rw [div_eq_mul_inv, ← List.sum_map_mul_right]
  refine hK.tendsto_log_norm (fun N => 2 * π * Complex.I / N) (fun P => vol P * (2 * π)⁻¹)
    fun P hPm => ?_
  rw [← div_eq_mul_inv]
  exact tendsto_log_norm_of_kashaev_of_isHyperbolicKnot hKashaev (hP P hPm) (hvol P hPm)

end Canon.Knot

end
