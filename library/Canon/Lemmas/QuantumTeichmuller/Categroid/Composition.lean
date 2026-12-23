/-
Gluing triangulations is composing their partition functions.
-/
import Canon.Lemmas.Analysis.TemperateDistribution.CommonDensity
import Canon.Lemmas.QuantumTeichmuller.Categroid.Seams

/-!
# Gluing as composition in the categroid of temperate distributions

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing.IsSeamChart.isComposite`
-/

noncomputable section

open Complex Filter MeasureTheory OscillatoryIntegral TemperateDistribution
open scoped SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing

variable {X Y : OrderedTriangulation} {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}
  {h : α.IsGluing β e} {b : ℂ} {Q : ℝ} {d : ℕ} {ρ : Measure (Fin d → ℝ)} [ρ.IsAddHaarMeasure]
  {A : (Fin d → ℝ) →L[ℝ] Y.Face → ℝ} {S : (h.Seam → ℝ) →L[ℝ] X.Face → ℝ}
  {T : ((Y.Face → ℝ) → ℂ) →ₗ[ℂ] ℂ} {n m l : Type} [Fintype n] [Fintype m] [Fintype l]

omit [Fintype m] in
/-- The variables of what is glued, in terms of the differences of the values of the variables in
`m` and further coordinates. -/
def seamMap (A : (Fin d → ℝ) →L[ℝ] Y.Face → ℝ) (S : (h.Seam → ℝ) →L[ℝ] X.Face → ℝ)
    (M : (m → ℝ) →L[ℝ] h.Seam → ℝ) : (m → ℝ) × (Fin d → ℝ) →L[ℝ] X.Face → ℝ :=
  (h.diagonal.comp A).comp (ContinuousLinearMap.snd ℝ _ _) +
    (S.comp M).comp (ContinuousLinearMap.fst ℝ _ _)

/-- **A gluing is a composite** if the product of the two factors is the partition function of what
is glued, in terms of the differences of the values of the glued variables. -/
theorem IsSeamChart.isComposite (hc : h.IsSeamChart b ρ A S T) (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) {j : n ⊕ m ⊕ l → X.BoundaryFace} {E : n ⊕ l ≃ Y.BoundaryFace}
    (hE : ∀ i, j (Sum.map id Sum.inr i) = h.boundaryFace (E i))
    (hj : ∀ y, (∀ i, X.boundaryValues (h.diagonal y) (j i) = 0) →
      X.boundaryValues (h.diagonal y) = 0)
    (M : (m → ℝ) →L[ℝ] h.Seam → ℝ) {A' : 𝓢(n ⊕ m → ℝ, ℂ) →L[ℂ] ℂ}
    {B' : 𝓢(m ⊕ l → ℝ, ℂ) →L[ℂ] ℂ} {C' : 𝓢(n ⊕ l → ℝ, ℂ) →L[ℂ] ℂ} (c : ℂ)
    (hAB : ∀ φ ψ, A' φ * B' ψ = c * ∫ q, α.integrand b (seamMap A S M q) *
      (φ (fun i => X.boundaryValues (seamMap A S M q) (j (Sum.map id Sum.inl i))) *
        ψ (Sum.elim (fun i => X.boundaryValues (seamMap A S M q) (j (.inr (.inl i))) - q.1 i)
          fun k => X.boundaryValues (seamMap A S M q) (j (.inr (.inr k))))) ∂volume.prod ρ)
    (hC : ∀ (φ : 𝓢(n ⊕ l → ℝ, ℂ)) (χ : 𝓢(Y.BoundaryFace → ℝ, ℂ)), (∀ y, χ y = φ fun i => y (E i)) →
      C' φ = c * β.partitionFunction b χ) : IsComposite A' B' C' := by
  set D := seamMap A S M with hD
  have hD0 : ∀ r, D (0, r) = h.diagonal (A r) := fun r => by
    change h.diagonal (A r) + S (M 0) = _
    rw [map_zero, map_zero, add_zero]
  let B : (X.BoundaryFace → ℝ) →L[ℝ] n ⊕ m ⊕ l → ℝ :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (j i)
  let P : (Y.Face → ℝ) →L[ℝ] n ⊕ m ⊕ l → ℝ := B.comp (X.boundaryMap.comp h.diagonal)
  have hP : ∀ y, P y = 0 ↔ X.boundaryValues (h.diagonal y) = 0 := fun y =>
    ⟨fun hy => hj y fun i => congrFun hy i, fun hy => funext fun i => congrFun hy (j i)⟩
  have hPY : ∀ y i, P y (Sum.map id Sum.inr i) = Y.boundaryValues y (E i) := fun y i => by
    change X.boundaryValues (h.diagonal y) (j (Sum.map id Sum.inr i)) = _
    rw [hE, h.diagonal_apply, h.boundaryValues_unglue]
  have hPY' : ∀ y, ‖Y.boundaryValues y‖ ≤ ‖fun i => P y (Sum.map id Sum.inr i)‖ := fun y =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s => by
      have h1 := norm_le_pi_norm (fun i => P y (Sum.map id Sum.inr i)) (E.symm s)
      rwa [hPY, E.apply_symm_apply] at h1
  obtain ⟨g, hg⟩ := α.exists_hasUniformDecay_integrand hQ hb
  obtain ⟨g', hg'⟩ := exists_hasUniformDecay_one (ι := Unit)
    (h := fun _ : (m → ℝ) × (Fin d → ℝ) => c) (.const c)
  have hw : ∀ x : X.Face → ℝ, 0 ≤ ∏ t, (1 + ‖X.shearVar x t‖) := fun x =>
    Finset.prod_nonneg fun t _ => by positivity
  have hcd : HasCommonDensity A' B' (fun q => c * α.integrand b (D q))
      ((B.comp X.boundaryMap).comp D)
      (((ContinuousLinearMap.fst ℝ _ _).comp X.decayForm).comp D) ρ := by
    refine ⟨⟨⟨_, _, hg'.mul (hg.comp hw D) (fun _ => zero_le_one) fun q => hw _, fun q => ?_⟩,
      fun r h1 h2 => hc.eq_zero r ?_⟩, fun φ ψ => ?_⟩
    · rw [one_mul]
      exact one_add_norm_le_prod _
    · change (X.decayForm (D (0, r))).1 = 0 at h1
      change B (X.boundaryMap (D (0, r))) = 0 at h2
      rw [hD0] at h1 h2
      exact Prod.ext h1 (hj _ fun i => congrFun h2 i)
    · rw [hAB, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun q => (mul_assoc _ _ _).symm)
  refine hcd.isComposite (V := c • T ∘ₗ LinearMap.funLeft ℂ ℂ P) (fun ψ => ?_) ?_ fun φ => ?_
  · have h1 := hc.apply_eq P (fun y => (hPY' y).trans ?_) hP ψ
    · change c * T (fun y => ψ (P y)) = _
      rw [h1, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      change _ = c * α.integrand b (D (0, r)) * ψ (B (X.boundaryMap (D (0, r))))
      rw [hD0, h.diagonal_apply, h.integrand_unglue_zero, mul_assoc]
      rfl
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (P y) _
  · exact fun ψ ψ₀ hψ hb' hlim =>
      ((hc.isBoundedlyContinuous.comp P hPY') ψ ψ₀ hψ hb' hlim).const_mul c
  · obtain ⟨χ, hχ, -⟩ := reindex_apply E 0 φ
    rw [hC φ χ hχ, ← hc.apply_boundaryValues]
    refine congrArg (c * T ·) (funext fun y => ?_)
    rw [hχ]
    exact congrArg φ (funext fun i => (hPY y i).symm)

end QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing

end
