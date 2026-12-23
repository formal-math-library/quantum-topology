/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.CrossingBall
import Canon.Lemmas.QuantumTrace.Unique.CrossingChart
import Canon.Lemmas.QuantumTrace.Unique.SmoothingDiagram
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Lemmas.Skein.TangleDisjointSum

/-!
# The skein relation at a crossing of a diagram

The tangle over a diagram of a triangulated surface with one face, with admissible heights, is
resolved at a crossing of the diagram: its class in the coarse stated skein module is the
combination, with the coefficients `A` and `A⁻¹`, of the classes of the tangles over two
diagrams with fewer crossings.

The proof takes a chart of the face at the crossing in which the two branches are the two axes
(`Skein.IsTangleDiagram.exists_isCrossingChart`), moves the heights of the two branches, by an
isotopy of the tangle, to the heights of the standard crossing
(`Skein.IsCrossingChart.exists_isHillAt`), and thickens the chart to an oriented ball
(`Skein.exists_isOrientedBall_of_chart`) in which the tangle is the standard crossing of two
ribbons (`Skein.IsCrossingChart.bandSystemSet_inter_image_standardBall`).  The two smoothings of
this crossing are tangles which form a skein triple with the given one
(`Skein.RibbonSurgery.exists_isSmoothingParam`, `Skein.RibbonSurgery.isSkeinTriple_ofParam`),
and each of them is the tangle over a diagram with fewer crossings
(`Skein.IsCrossingChart.exists_diagram_of_isSmoothingParam`).

## Main statement

* `Skein.exists_resolution`: the resolution of a crossing of a diagram.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v t

noncomputable section

namespace Skein

variable {R : Type*} [CommRing R]
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}

/-- **Resolution of a crossing.**  The class of the tangle over a diagram with a crossing is
the combination, with the coefficients `A` and `A⁻¹`, of the classes of the tangles over two
diagrams with fewer crossings: the two smoothings of the crossing. -/
theorem exists_resolution [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ) {g : Fin n → F}
    {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
    (hd : IsTangleDiagram lam g y f x) {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ} {r : ℝ}
    (hp : IsDiagramParam lam g y f x ηc ηa r) (σ : Fin m → Bool → ℤˣ)
    (hx : (diagramCrossings g y f x).Nonempty) :
    ∃ (n₁ m₁ : ℕ) (g₁ : Fin n₁ → F) (y₁ : Fin n₁ → ℝ → Fin 3 → ℝ) (f₁ : Fin m₁ → F)
      (x₁ : Fin m₁ → ℝ → Fin 3 → ℝ) (ηc₁ : Fin n₁ → ℝ → ℝ) (ηa₁ : Fin m₁ → ℝ → ℝ) (r₁ : ℝ)
      (_ : IsTangleDiagram lam g₁ y₁ f₁ x₁) (hp₁ : IsDiagramParam lam g₁ y₁ f₁ x₁ ηc₁ ηa₁ r₁)
      (σ₁ : Fin m₁ → Bool → ℤˣ)
      (n₂ m₂ : ℕ) (g₂ : Fin n₂ → F) (y₂ : Fin n₂ → ℝ → Fin 3 → ℝ) (f₂ : Fin m₂ → F)
      (x₂ : Fin m₂ → ℝ → Fin 3 → ℝ) (ηc₂ : Fin n₂ → ℝ → ℝ) (ηa₂ : Fin m₂ → ℝ → ℝ) (r₂ : ℝ)
      (_ : IsTangleDiagram lam g₂ y₂ f₂ x₂) (hp₂ : IsDiagramParam lam g₂ y₂ f₂ x₂ ηc₂ ηa₂ r₂)
      (σ₂ : Fin m₂ → Bool → ℤˣ),
      (diagramCrossings g₁ y₁ f₁ x₁).ncard < (diagramCrossings g y f x).ncard ∧
      (diagramCrossings g₂ y₂ f₂ x₂).ncard < (diagramCrossings g y f x).ncard ∧
      CoarseStatedSkein.mk o R A (faceDiagramTangle hp σ) =
        (A : R) • CoarseStatedSkein.mk o R A (faceDiagramTangle hp₁ σ₁) +
          ((A⁻¹ : Rˣ) : R) • CoarseStatedSkein.mk o R A (faceDiagramTangle hp₂ σ₂) := by
  have : T2Space S := lam.t2Space
  obtain ⟨P, k, k', τ, τ', hτ, hτ', hne, hP, hP'⟩ := hx
  have heq : diagramCurve y x k τ = diagramCurve y x k' τ' :=
    congrArg Prod.snd (hP.trans hP'.symm)
  have hgap := hp.two_mul_lt_abs_diagramHeight_sub hτ hτ' hne (Subsingleton.elim _ _) heq
  have hr : 0 < r := hp.2.2.2.1
  -- the upper branch first
  obtain ⟨k₁, k₂, τ₁, τ₂, h₁, h₂, hne', heq', hover⟩ : ∃ (k₁ k₂ : Fin n ⊕ Fin m) (τ₁ τ₂ : ℝ),
      τ₁ ∈ diagramDom n m k₁ ∧ τ₂ ∈ diagramDom n m k₂ ∧ (k₁, τ₁) ≠ (k₂, τ₂) ∧
      diagramCurve y x k₁ τ₁ = diagramCurve y x k₂ τ₂ ∧
      diagramHeight ηc ηa k₂ τ₂ < diagramHeight ηc ηa k₁ τ₁ := by
    rcases lt_or_ge (diagramHeight ηc ηa k' τ') (diagramHeight ηc ηa k τ) with hlt | hge
    · exact ⟨k, k', τ, τ', hτ, hτ', hne, heq, hlt⟩
    · refine ⟨k', k, τ', τ, hτ', hτ, hne.symm, heq.symm, lt_of_le_of_ne hge fun e => ?_⟩
      rw [e, sub_self, abs_zero] at hgap
      linarith
  -- a chart at the crossing, the heights of the standard crossing, and the ball of the chart
  obtain ⟨κ, c₁, c₂, -, hκ, hjac⟩ := hd.exists_isCrossingChart h₁ h₂ hne' heq'
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ / 4 ≤ r := ⟨4 * r, by positivity, by linarith⟩
  obtain ⟨ηc', ηa', hp', hiso, hhill, -⟩ := hκ.exists_isHillAt h hside hd hp hover 0
    (ρ := ρ) (r' := ρ / 4) (by positivity) hρr (by linarith)
  obtain ⟨φ, hφ, hφ'⟩ := exists_isOrientedBall_of_chart h hside (diagramFace g f k₁)
    hκ.contDiff hκ.injOn hκ.pos hκ.sum_eq hjac 0 hρ
  -- the tangle is the standard crossing of two ribbons in the ball
  have hf : ∀ k, diagramFace g f k = diagramFace g f k₁ := fun k => Subsingleton.elim _ _
  have ho := hκ.strip_over hφ' hf hhill
  have hu := hκ.strip_under hφ' hf hhill
  have hb := hκ.bandSystemSet_inter_image_standardBall hφ' hside hd hf hp'.2.2.2.2.1.1.2.1 hhill
  -- the two smoothings, and the skein triple
  obtain ⟨⟨nA, mA, cA, aA, σA, hA, hσA, hsA⟩, ⟨nB, mB, cB, aB, σB, hB, hσB, hsB⟩⟩ :=
    RibbonSurgery.exists_isSmoothingParam hp'.2.2.2.2 σ hφ hκ.speed_ne hκ.speed_ne₂ abs_one
      ho hu hb
  have ht : StatedTangle.IsSkeinTriple o (faceDiagramTangle hp' σ) (StatedTangle.ofParam hA σA)
      (StatedTangle.ofParam hB σB) :=
    RibbonSurgery.isSkeinTriple_ofParam hp'.2.2.2.2 σ hφ hκ.speed_ne hκ.speed_ne₂ abs_one
      abs_one ho hu hb hA hσA hsA hB hσB hsB
  -- the smoothings are tangles of diagrams with fewer crossings
  obtain ⟨g₁, y₁, f₁, x₁, ηc₁, ηa₁, hd₁, hp₁, hlt₁, hT₁⟩ :=
    hκ.exists_diagram_of_isSmoothingParam h hside hd hp' hhill hφ hφ' hA σA hsA
  obtain ⟨g₂, y₂, f₂, x₂, ηc₂, ηa₂, hd₂, hp₂, hlt₂, hT₂⟩ :=
    hκ.exists_diagram_of_isSmoothingParam h hside hd hp' hhill hφ hφ' hB σB hsB
  refine ⟨nA, mA, g₁, y₁, f₁, x₁, ηc₁, ηa₁, ρ / 4, hd₁, hp₁, σA, nB, mB, g₂, y₂, f₂, x₂, ηc₂,
    ηa₂, ρ / 4, hd₂, hp₂, σB, hlt₁, hlt₂, ?_⟩
  have hmk : CoarseStatedSkein.mk o R A (faceDiagramTangle hp σ) =
      CoarseStatedSkein.mk o R A (faceDiagramTangle hp' σ) :=
    TangleSkein.mk_eq_of_isotopicB o _ ℤˣ R A (hiso σ)
  rw [hmk, hT₁, hT₂]
  exact TangleSkein.mk_of_isSkeinTriple o _ ℤˣ R A ht

end Skein
