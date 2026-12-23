/-
The degree part of a bounding pair.
-/
import Canon.Lemmas.CassonGordon.Twisted.BoundingPair
import Canon.Lemmas.CassonGordon.Twisted.CycleFinite
import Canon.Lemmas.TopologicalTheories.CG.WittCircle.Signature

/-!
# The degree part of a bounding pair

Forgetting the character of a bounding pair leaves a bounding pair for the trivial character, so
it has a twisted intersection matrix.  Signatures that agree at the roots of unity off the zeros
of nonzero polynomials combine to one such statement.

## Main results

* `FarTopology.CG.isCassonGordonBoundingPair_degreePart`.
* `FarTopology.CG.exists_signature_eq_of_steps`: the three comparisons combined.
-/

open CategoryTheory AlgebraicTopology Metric
open Knot.IsZeroSurgeryOfLift
open scoped Manifold ContDiff LaurentPolynomial
open Knot.CassonGordon (evalUnit)

noncomputable section

namespace FarTopology.CG

/-- A cochain with values in `ℤ/m × ℤ` with its first component replaced by zero. -/
def degreePart {W : Type} [TopologicalSpace W] {m : ℕ}
    (a : singularCochain W (ZMod m × ℤ) 1) : singularCochain W (ZMod m × ℤ) 1 :=
  fun e => (0, (a e).2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {m : ℕ}
  {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
  {a : singularCochain W (ZMod m × ℤ) 1}

/-- **Forgetting the character of a bounding pair.** -/
theorem isCassonGordonBoundingPair_degreePart
    (h : Knot.IsCassonGordonBoundingPair K o p χ oW r z a) :
    Knot.IsCassonGordonBoundingPair K o p (0 : _ →+ ZMod m) oW r z (degreePart a) := by
  obtain ⟨hm, hr, hT, hK, ha, N, tN, cN, mN, oN, f, μ, d, g, zN, b, hN, hd, hinj, hrange, hg,
    hz, hzN, hb, hzb, hres⟩ := h
  refine ⟨hm, hr, hT, hK, ?_, N, tN, cN, mN, oN, f, μ, d, g, zN, b, ?_⟩
  · exact Knot.CassonGordon.comp_mem_singularCocycles ha
      (AddMonoidHom.prod (0 : ZMod m × ℤ →+ ZMod m) (AddMonoidHom.snd (ZMod m) ℤ))
  refine ⟨hN, hd, hinj, hrange, hg, hz, hzN, hb, hzb, fun j c hc => ?_⟩
  have key : ∀ e : singularChain W 1, Finsupp.linearCombination ℤ (degreePart a) e =
      (0, (Finsupp.linearCombination ℤ a e).2) := fun e => by
    induction e using Finsupp.induction_linear with
    | zero => simp [map_zero]; rfl
    | add x y hx hy => simp [hx, hy]
    | single e n => simp [degreePart]
  rw [key, hres j c hc, AddMonoidHom.zero_apply]

/-- **The three comparisons combined.** -/
theorem exists_signature_eq_of_steps {σ σ₀ sG : Circle → ℤ} {sW s₁ : ℤ} {r : ℕ}
    {q₁ q₂ q₃ : ℂ[T;T⁻¹]} (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) (h₃ : q₃ ≠ 0)
    (hX : ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 → evalUnit (Circle.toUnits ζ) q₁ ≠ 0 →
      σ ζ = σ₀ ζ)
    (hcap : ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 → evalUnit (Circle.toUnits ζ) q₂ ≠ 0 →
      σ₀ ζ - r * sG ζ = sW - r * s₁)
    (hanchor : ∀ ζ : Circle, evalUnit (Circle.toUnits ζ) q₃ ≠ 0 → sG ζ = s₁) :
    ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      evalUnit (Circle.toUnits ζ) q ≠ 0 → σ ζ = sW := by
  refine ⟨q₁ * q₂ * q₃, mul_ne_zero (mul_ne_zero h₁ h₂) h₃, fun L ζ hL hζ hne => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hne
  have h := hcap L ζ hL hζ hne.1.2
  rw [hanchor ζ hne.2] at h
  rw [hX L ζ hL hζ hne.1.1]
  linarith

end FarTopology.CG
