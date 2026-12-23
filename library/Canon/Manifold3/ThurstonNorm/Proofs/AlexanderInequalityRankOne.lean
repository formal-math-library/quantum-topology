/-
The Thurston norm bounds the breadth of the Alexander polynomial when `b₁ = 1`.
-/
import Canon.Lemmas.Alexander.McMullen.OrderRank
import Canon.Lemmas.Manifold3.BettiThree
import Canon.Manifold3.ThurstonNorm.Proofs.CyclicCoverRank

/-!
# The inequality of McMullen for rank one

Let `M` be a compact connected oriented 3-manifold whose boundary consists of tori and let the
surjective class `φ` generate the first cohomology.  An order of the Alexander module of `φ` has
breadth at most the norm of `φ` plus one plus the third Betti number of `M`.

* `Manifold3.breadth_le_thurstonNormOfHom_add`: the inequality.
-/

open scoped Manifold ContDiff
open LaurentPolynomial

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The inequality for `b₁ = 1`.**  The zero order has breadth `⊥`. -/
theorem breadth_le_thurstonNormOfHom_add (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) {x₀ : M} {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (hφ : Function.Surjective φ)
    (hgen : ∀ ψ : FundamentalGroup M x₀ →* Multiplicative ℤ, ∃ m : ℤ, ψ = φ ^ m)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ) :
    WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth ≤
      ((thurstonNormOfHom φ + (1 + (AlgebraicTopology.bettiNumber 3 M).toNat : ℕ) : ℕ∞) :
        WithBot ℕ∞) := by
  rcases eq_or_ne Δ 0 with rfl | h0
  · simp [LaurentPolynomial.breadth]
  obtain ⟨hfin, hb⟩ := Alexander.McMullen.finiteDimensional_and_breadth_le_of_isOrder _ hΔ h0
  have hrank : (Module.finrank ℚ (Alexander.Module φ hφ →+ ℚ) : ℕ∞) ≤
      thurstonNormOfHom φ + (1 + (AlgebraicTopology.bettiNumber 3 M).toNat : ℕ) := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [toNat_bettiNumber_three_of_boundary_eq_empty o
        (by rw [← τ.iUnion_range, Set.iUnion_of_empty])]
      exact finrank_le_thurstonNormOfHom_add_two hφ
    · rw [toNat_bettiNumber_three_of_boundary_nonempty]
      · exact finrank_le_thurstonNormOfHom_add_one o τ hk hφ hgen
      · rw [← τ.iUnion_range]
        exact ⟨τ.torus ⟨0, Nat.pos_of_ne_zero hk⟩ (1, 1),
          Set.mem_iUnion.2 ⟨_, Set.mem_range_self _⟩⟩
  cases hbr : Δ.breadth with
  | bot => simp
  | coe n =>
    rw [hbr] at hb
    rw [WithBot.map_coe]
    exact WithBot.coe_le_coe.2 ((Nat.cast_le.2 (WithBot.coe_le_coe.1 hb)).trans hrank)

end Manifold3
