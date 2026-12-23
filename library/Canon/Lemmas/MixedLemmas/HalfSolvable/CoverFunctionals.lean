/-
The functionals given by a cocycle on an infinite cyclic covering.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverDual
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverFilling
import Canon.Lemmas.MixedLemmas.HalfSolvable.RationalVectors

/-!
# The functionals given by a cocycle

Let `E` be an infinite cyclic covering of an oriented 4-manifold with cycles `l i` and dual cocycles
`α i` as in `MixedLemmas.HalfSolvable.IsCoverLagrangian`.  A cocycle of bounded height which vanishes
on the translates of the `l i` is a sum of translates of the `α i` up to the coboundary of a cochain
`ζ`.  So its values on the chains on which the translates of the `α i` vanish are values of `ζ` on
their boundaries.

## Main results

* `MixedLemmas.HalfSolvable.IsCoverLagrangian.exists_functionals`.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Matrix Module Opposite Set Simplicial

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}
  {hp : IsAddQuotientCoveringMap p ℤ} {O : singularChain X 4 → X → Prop} {L : Set X} {m r : ℕ}
  {α : Fin m → singularCochain E ℚ 2} {l : Fin m → singularChain E 2}

/-- **The functionals of a cocycle.**  Let `ω` be a cocycle of bounded height which vanishes on the
translates of the `l i`, and let `g i` be cycles.  There are functionals `φ k` of combinations of
the `g i`, only finitely many of them nonzero on a combination which bounds off the translates of
the `α i`, which give the values of `ω` on chains between combinations of the `g i` and of their
translates. -/
theorem IsCoverLagrangian.exists_functionals (h : IsCoverLagrangian hp O L α l) {θ : C(E, ℝ)}
    (hθ : IsTurnHeight θ) {ω : singularCochain E ℚ 2} (hω : singularCoboundary ℚ E ℚ 2 ω = 0)
    {K : Set E} (hK : Bornology.IsBounded (θ '' K)) (hωK : IsVanishingOn ω Kᶜ)
    (hωl : ∀ i k, Finsupp.linearCombination ℤ ω (singularChainPush 2 (deck hp k) (l i)) = 0)
    (g : Fin r → singularChain E 1) :
    ∃ φ : ℤ → Dual ℚ (Fin r → ℚ),
      (∀ x, (∀ ξ, IsTranslatePrimitive hp α ξ →
          x ⬝ᵥ (fun i => Finsupp.linearCombination ℤ ξ (g i)) = 0) → {k | φ k x ≠ 0}.Finite) ∧
      ∀ (x x' : Fin r → ℤ) (n : ℤ) (C : singularChain E 2), singularChainBoundary E 2 C =
          n • (∑ i, x' i • singularChainPush 1 (deck hp 1) (g i) - ∑ i, x i • g i) →
        (∀ i k, Finsupp.linearCombination ℤ (α i) (singularChainPush 2 (deck hp k) C) = 0) →
        ∀ k, Finsupp.linearCombination ℤ ω (singularChainPush 2 (deck hp (-k)) C) =
          n * (φ (k - 1) (fun i => (x' i : ℚ)) - φ k fun i => (x i : ℚ)) := by
  obtain ⟨K₀, hK₀, -, hα⟩ := h.support
  have hb₀ : Bornology.IsBounded (θ '' K₀) := (hK₀.image θ.continuous).isBounded
  -- the cocycle is a sum of translates up to a coboundary
  obtain ⟨c, ζ, hζ⟩ := hθ.exists_eq_translateSum_add hp hb₀ hα
    (h.orthogonal θ hθ K hK ω hωK hω hωl)
  have hωζ : ∀ B : singularChain E 2,
      (∀ i k, Finsupp.linearCombination ℤ (α i) (singularChainPush 2 (deck hp k) B) = 0) →
      ∀ k, Finsupp.linearCombination ℤ ω (singularChainPush 2 (deck hp k) B) =
        Finsupp.linearCombination ℤ ζ
          (singularChainPush 1 (deck hp k) (singularChainBoundary E 2 B)) := fun B hB k => by
    rw [← singularChainBoundary_singularChainPush 2,
      ← linearCombination_singularCoboundary_eq (R := ℚ), ← sub_eq_zero,
      ← linearCombination_sub_cochain, hζ, add_sub_cancel_right,
      ← Finsupp.bilinearCombination_apply (S := ℤ) ℤ, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ =>
      hθ.linearCombination_translateSum_deck_eq_zero hp hb₀ (hα i) (hB i) _ _
  let a : ℤ → Fin r → ℚ := fun k i =>
    Finsupp.linearCombination ℤ ζ (singularChainPush 1 (deck hp (-k)) (g i))
  have ha : ∀ k (u : Fin r → ℤ), ∑ i, (u i : ℚ) * a k i = a k ⬝ᵥ fun i => (u i : ℚ) :=
    fun k u => Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨fun k => dotProductEquiv ℚ (Fin r) (a k), fun x hx => ?_, fun x x' n C hC hαC k => ?_⟩
  · -- a multiple of the cycle bounds off the translates
    obtain ⟨N, u, -, hN, hu, -⟩ := exists_int_multiples x x
    obtain ⟨N', hN', A, hA, hαA⟩ := hθ.exists_filling hp hb₀ hα (x := ∑ i, u i • g i)
      fun ξ hξ => by
        have h1 : (fun i => (u i : ℚ)) ⬝ᵥ (fun i => Finsupp.linearCombination ℤ ξ (g i)) = 0 := by
          rw [hu, smul_dotProduct, hx ξ hξ, smul_zero]
        simp only [map_sum, map_zsmul, zsmul_eq_mul]
        exact h1
    obtain ⟨v, hv, -⟩ := hθ.exists_values hp hK hωK
    refine ((v A).support.finite_toSet.preimage neg_injective.injOn).subset fun k hk => ?_
    rw [mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff, hv, hωζ A hαA, hA]
    simp only [map_sum, map_zsmul, zsmul_eq_mul]
    rw [show ∑ i, (u i : ℚ) * _ = _ from ha k u, hu, dotProduct_smul]
    exact mul_ne_zero (Int.cast_ne_zero.2 hN') (mul_ne_zero (Int.cast_ne_zero.2 hN) hk)
  · have h3 : ∀ i, singularChainPush 1 (deck hp (-k)) (singularChainPush 1 (deck hp 1) (g i)) =
        singularChainPush 1 (deck hp (-(k - 1))) (g i) := fun i => by
      rw [← singularChainPush_comp]
      refine congrArg (singularChainPush 1 · (g i)) (ContinuousMap.ext fun v => ?_)
      show -k +ᵥ ((1 : ℤ) +ᵥ v) = -(k - 1) +ᵥ v
      rw [← add_vadd, neg_sub, neg_add_eq_sub]
    rw [hωζ C hαC, hC]
    simp only [map_sum, map_sub, map_zsmul, zsmul_eq_mul, h3]
    exact congrArg₂ (fun q q' => (n : ℚ) * (q - q')) (ha (k - 1) x') (ha k x)

end MixedLemmas.HalfSolvable
