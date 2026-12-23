/-
The regularised rest at each width.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerRest

/-!
# The regularised rests

At each small width the regularised rest is a smooth form on all pairs whose differential is the
squashed one.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.regularisedAt`: the form at a width.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isSmoothForm_regularisedAt`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] [CompactSpace S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [T2Space M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ δ' ε : ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
  {Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- The regularised rest at the width `ε`. -/
def regularisedAt (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ)
    (R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (ε : ℝ) :
    (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  Manifold.pullback _ (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
    (fun y : M × M => (y, ε)) (regularisedRest V B p t R Ψ)

variable (h : IsSeamCollar (k := k) seam V B p t δ)

variable [IsManifold (𝓡∂ (k + 1)) ∞ M]

include h in
/-- **It is smooth, with differential the squashed one.** -/
theorem IsSeamCollar.isSmoothForm_regularisedAt (hR : IsSeamRegular seam t R R')
    (hδ' : δ' ∈ Ioc 0 δ) (hΨ : IsRestBase B δ' R R' Ψ) (hε : ε ∈ Ioo 0 (δ' / 32)) :
    IsSmoothForm ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (regularisedAt V B p t R Ψ ε) ∧
      Manifold.extDeriv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (regularisedAt V B p t R Ψ ε) =
        Manifold.pullback _ _ (squashPair V B p t ε) R' := by
  obtain ⟨hs, hd⟩ := h.regularisedRest_properties hR hδ' hΨ
  have hg : ∀ y ∈ (univ : Set (M × M)), ContMDiffAt ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
      (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) ∞ (fun y : M × M => (y, ε)) y := fun y _ =>
    contMDiffAt_id.prodMk contMDiffAt_const
  have hmaps : MapsTo (fun y : M × M => (y, ε)) univ
      {z : (M × M) × ℝ | z.2 ∈ Ioo 0 (δ' / 32)} := fun y _ => hε
  refine ⟨IsSmoothFormOn.isSmoothForm (hs.pullback isOpen_univ hg hmaps), funext fun y => ?_⟩
  rw [regularisedAt, hs.extDeriv_pullback isOpen_univ hg hmaps (mem_univ y)]
  refine (pullback_apply_congr (hd _ hε)).trans ?_
  exact pullback_pullback_at (g := fun y : M × M => (y, ε)) (h := squashWidth V B p t)
    ((h.contMDiffAt_squashWidth
      ⟨hε.1, by linarith [hε.1, hε.2, hδ'.2]⟩).mdifferentiableAt (by simp))
    ((hg y (mem_univ y)).mdifferentiableAt (by simp)) R'

end QuantisationTheory.BVBFV.SeamRegularisation
