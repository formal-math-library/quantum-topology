/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Manifold3.SeifertInvariants.Proofs.DirectionReversal
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.OfBase

/-!
# Signed bases from reflected strips

A base whose group less a point is free on loops along reflected strips, the circle round the
point being the product of their squares, has signed bases: the strips reverse the direction.

## Main results

* `NormalSurfaces.SeifertClass.HasCrosscapBasis`: such a basis.
* `NormalSurfaces.SeifertClass.hasSignedBases_of_hasCrosscapBasis`.
-/

open Set Topology Manifold3 FundamentalGroup
open Canon.AxisPunctures (base lasso)
open scoped Manifold ComplexConjugate

namespace NormalSurfaces.SeifertClass

/-- A basis of the surface less the centre of a chart on loops along reflected strips, the product
of whose squares is the circle of radius one in the chart. -/
def HasCrosscapBasis {B : Type*} [TopologicalSpace B] (x : B) (D : ℂ → B) (g : ℕ) : Prop :=
  ∃ (x₀ : ↥({x}ᶜ : Set B))
    (ψ : FundamentalGroup ↥({x}ᶜ : Set B) x₀ ≃* FreeGroup (Gen false g 0)),
    (∀ μ : C(Circle, ↥({x}ᶜ : Set B)), (∀ z, (μ z : B) = D z) →
      RepresentsLoop (ψ.symm (surfaceWord false g 0)) μ) ∧
    ∀ p : Fin g × cond false Bool Unit, ∃ (c : C(Circle, ↥({x}ᶜ : Set B)))
      (G : C(ℝ × ℝ, ↥({x}ᶜ : Set B))),
      RepresentsLoop (ψ.symm (FreeGroup.of (Sum.inr p))) c ∧ IsLocallyInjective G ∧
        (∀ t v, G (t + 1, v) = G (t, -v)) ∧
        ∀ t : ℝ, G (t, 0) = c (Circle.exp (2 * Real.pi * t))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {S : SeifertFibration M}

/-- **Bases on reflected strips are signed.** -/
theorem hasSignedBases_of_hasCrosscapBasis (o : Manifold.Orientation (𝓡 3) M) {g : ℕ}
    (hB : ∀ D : ℂ → Quotient S.fibres, IsOpenEmbedding D → HasCrosscapBasis (D 0) D g) :
    HasSignedBases S false g := by
  intro r J hJ hout
  have := S.t2Space
  have := S.t2Space_fibreSpace
  have h5 : (r : ℂ) + 5 ≠ 0 := by exact_mod_cast (show r + 5 ≠ 0 by omega)
  have hC := hB (fun z => J (((r : ℕ) + 5) * conj z))
    (hJ.comp ((Homeomorph.mulLeft₀ _ h5).isOpenEmbedding.comp
      Complex.conjLIE.toHomeomorph.isOpenEmbedding))
  simp only [map_zero, mul_zero] at hC
  obtain ⟨v, ψ₀, hμ, hstrip⟩ := hC
  obtain ⟨h, -, ψ, h₁, h₂, h₃⟩ := exists_basis_centresCompl hJ hout v ψ₀ hμ
  refine ⟨ψ, h₁, h₂, fun s T hs x₀ hx₀ p => iff_of_false ?_ (by simp [baseSign])⟩
  obtain ⟨c, G, hc, hG, hper, hcG⟩ := hstrip p
  let j : C(↥({J 0}ᶜ : Set (Quotient S.fibres)), ↥(centresCompl J r)) :=
    (ContinuousMap.inclusion outerPart_subset_centresCompl).comp
      (h : C(↥({J 0}ᶜ : Set (Quotient S.fibres)), ↥(outerPart J r)))
  have hj : Function.Injective j :=
    (inclusion_injective outerPart_subset_centresCompl).comp h.injective
  refine hs.not_keepsDirection_of_strip o (c := j.comp c) ((h₃ p c hc).map_of_eq _ hx₀)
    (j.comp G) (fun z => ?_) (fun t w => congrArg j (hper t w)) fun t => congrArg j (hcG t)
  obtain ⟨U, hU, hz, hi⟩ := hG z
  exact ⟨U, hU, hz, fun a ha b hb e => hi ha hb (hj e)⟩

end NormalSurfaces.SeifertClass
