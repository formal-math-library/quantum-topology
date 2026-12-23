/-
Positive solutions of the conjugate heat equation along a Ricci flow.
-/
import Canon.Lemmas.Parabolic.Manifold.Solution
import Canon.Lemmas.Riemannian.Global.ConjugateOperator

/-!
# The conjugate heat equation

* `Riemannian.Global.exists_conjugateHeat`: along a Ricci flow on a closed manifold there is, for
  every smooth positive datum at a time `t₀`, a smooth positive solution of `∂u/∂t = -Δu + R u` on
  `[0, t₀]`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {t₀ : ℝ}

/-- **Positive solutions of the conjugate heat equation.** -/
theorem exists_conjugateHeat {I : Set ℝ} (hG : IsRicciFlowOn G I) (hsub : Icc 0 t₀ ⊆ I)
    (h0 : 0 ≤ t₀) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ x, 0 < φ x) :
    ∃ u : ℝ → M → ℝ, u t₀ = φ ∧ (∀ t ∈ Icc 0 t₀, ∀ x, 0 < u t x) ∧
      (∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
        ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 (e.symm p.2))
          (Icc 0 t₀ ×ˢ e.target)) ∧
      ∀ t ∈ Icc 0 t₀, ∀ x, HasDerivWithinAt (fun s => u s x)
        (-lap (G t) (u t) x + scal (G t) x * u t x) (Icc 0 t₀) t := by
  rcases h0.eq_or_lt with h0 | h0
  · refine ⟨fun _ => φ, rfl, fun _ _ => hpos, fun e he => ?_, fun t ht x => ?_⟩
    · exact (contDiffOn_comp_symm he hφ).comp contDiffOn_snd fun _ hp => hp.2
    · subst h0
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rw [Icc_self]
      exact HasFDerivWithinAt.singleton
  · obtain ⟨v, hv, hv0, hvpos⟩ :=
      (isEllipticFamily_conjugateOp hG hsub).exists_positive_solution h0 hφ hpos
    refine ⟨fun t => v (t₀ - t), ?_, fun t ht => hvpos _ ⟨?_, ?_⟩,
      fun e he => contDiffOn_reversed hv he, fun t ht x => hasDerivWithinAt_reversed hv ht x⟩
    · simp [hv0]
    · linarith [ht.2]
    · linarith [ht.1]

end Riemannian.Global
