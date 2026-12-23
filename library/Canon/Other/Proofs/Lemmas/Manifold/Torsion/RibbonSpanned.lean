import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCollar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonGenerators

/-!
# Chains spanned by ribbons

Chains in space read in a triangulated three-manifold are spanned by the ribbons about a
subcomplex when they are combinations of surfaces in ribbons of all dual cycles, which generate
the cycles of the shells, and chains off the middle band, and no ribbon is used whose loops close
up in the collar of its core or whose dual cycle every additive weight on the middle faces sums to
zero.

## Main definitions

* `Canon.SmoothTriangulation.IsRibbonSpanned`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Nonempty M]

open Classical in
/-- The chains `Sp` in the part `Z` of space, read by `f`, are spanned by the ribbons about `C`:
off the band of middle weights they are combinations of surfaces in the ribbons of the dual cycles,
without those whose loops at small weight close up in one of the collars, and each used dual cycle
has a sum other than zero of some additive weight on the middle faces. -/
def IsRibbonSpanned (T T' : SmoothTriangulation 3 M)
    (F : Fin T'.numVertices → Finset (Fin T.numVertices)) (C : Finset (Fin T.numVertices))
    {m : ℕ} (S : Fin m → ShiftedTube M) (f : (EuclideanSpace ℝ (Fin 3)) → M)
        (Z : Set (EuclideanSpace ℝ (Fin 3))) {N : ℕ}
    (Sp : Fin N → singularChains (EuclideanSpace ℝ (Fin 3)) 2) : Prop :=
  let wt := T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
  let away : Set (EuclideanSpace ℝ (Fin 3)) := (Z ∩ f ⁻¹' (wt ⁻¹' Icc (1 / 4 : ℝ) (3 / 4)))ᶜ
  ∃ (κ : Type) (_ : Fintype κ) (R : κ → RibbonCycle F C (1 / 4 : ℝ)) (k : κ → ℕ)
    (τ : κ → ℕ → Finset (Fin T.numVertices)),
    (∀ l, IsDualCycle T.complex.faces C (k l) (τ l) ∧
      (R l).side = Finset.univ.filter fun v => F v ∈ dualCycleSide (k l) (τ l)) ∧
    (∀ k₀ τ₀, IsDualCycle T.complex.faces C k₀ τ₀ → ∃ l, k l = k₀ ∧ τ l = τ₀) ∧
    (∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ∀ lam (hlam : lam ∈ Icc (0 : ℝ) 1), lam ∈ Ioo a b →
      ∀ c ∈ chainsWithin (wt ⁻¹' Ioo a b) 1, singularBoundary M 0 c = 0 →
        ∃ n : κ → ℤ, ∃ d ∈ chainsWithin (wt ⁻¹' Ioo a b) 2,
          singularBoundary M 1 d = c - ∑ l, n l • (pathSimplex
            ⟨fun t => (R l).loop lam t,
              ((R l).continuous_loop hlam).comp continuous_subtype_val⟩).toChain) ∧
    ∃ (n : κ → Fin N → ℤ) (Rb : κ → singularChains (EuclideanSpace ℝ (Fin 3)) 2)
        (S₀ : Fin N → singularChains (EuclideanSpace ℝ (Fin 3)) 2),
      (∀ l, Rb l ∈ chainsWithin (Z ∩ f ⁻¹' image2 (R l).loop (Icc 0 1) (Icc 0 1)) 2) ∧
      (∀ l, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Rb l) ∈ chainsWithin away 1) ∧
      (∀ i, S₀ i ∈ chainsWithin away 2) ∧ (∀ i, Sp i = ∑ l, n l i • Rb l + S₀ i) ∧
      (∀ l, n l ≠ 0 → ¬∃ j, ∃ e₀ > (0 : ℝ),
        (∀ t, T'.extend ((R l).coreWeight t) ∈ (S j).core) ∧
        ∀ x ∈ Ioc 0 e₀, ∃ Γ : ℝ → ℝ × ℝ × ℝ, Continuous Γ ∧ Γ 1 = Γ 0 ∧
          ∀ t, Γ t ∈ ShiftedTube.logDomain ∧ (S j).logTube (Γ t) = (R l).loop x t) ∧
      ∀ l, n l ≠ 0 → ∃ w : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℤ,
        (∀ x y z, IsMiddleFace T.complex.faces C x → y ∈ T.complex.faces → z ∈ T.complex.faces →
          x ⊆ y → y ⊆ z → w x z = w x y + w y z) ∧
        ∑ j ∈ Finset.range (k l), (w (τ l j ∩ τ l (j + 1)) (τ l j) -
          w (τ l j ∩ τ l (j + 1)) (τ l (j + 1))) ≠ 0

end Canon.SmoothTriangulation

end
