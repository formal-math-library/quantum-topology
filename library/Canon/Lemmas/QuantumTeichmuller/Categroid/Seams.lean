/-
Partition functions of a gluing and of what is glued, in common coordinates.
-/
import Canon.Lemmas.QuantumTeichmuller.Categroid.FrequencyChart
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Gluing

/-!
# Seam charts

The face variables of what is glued are those of the gluing and the differences of the two values at
every newly identified pair of faces.  In suitable coordinates both partition functions are
absolutely convergent integrals, that of the gluing over the variables at which the differences are
zero.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing.IsSeamChart`

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing.exists_isSeamChart`
-/

noncomputable section

open Complex Filter Finset MeasureTheory Module OscillatoryIntegral Topology
open scoped Real SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation

variable {X Y : OrderedTriangulation}

variable (X) in
/-- The values at the boundary faces, as a linear map. -/
def boundaryMap : (X.Face → ℝ) →L[ℝ] X.BoundaryFace → ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp X.decayForm

namespace Shape.IsGluing

variable {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e) {k : ℕ} {R : Type*}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] [MeasurableSpace R]
  [BorelSpace R] {ρ : Measure R} [ρ.IsAddHaarMeasure]
  {Θ : (Fin k → ℝ) × (Fin k → ℝ) × R →L[ℝ] Y.Face → ℝ}
include h

/-- The arguments of the dilogarithms on the diagonal. -/
theorem decayForm_diagonal_eq_zero_iff (y : Y.Face → ℝ) :
    (X.decayForm (h.diagonal y)).1 = 0 ↔ (Y.decayForm y).1 = 0 := by
  have h1 : ∀ t, (X.decayForm (h.diagonal y)).1 t = (Y.decayForm y).1 (e t) :=
    h.shearVar_unglue_zero y
  exact ⟨fun h2 => funext fun t => by rw [← e.apply_symm_apply t, ← h1, h2]; rfl,
    fun h2 => funext fun t => by rw [h1, h2]; rfl⟩

/-- **A frequency chart of what is glued.** -/
theorem exists_isFrequencyChart (hX : Function.Surjective X.faceForms)
    (hY : Function.Surjective Y.faceForms)
    (hΘ : IsFrequencyChart (X.boundaryMap.comp h.diagonal) ρ Θ) :
    ∃ (S : (h.Seam → ℝ) →L[ℝ] X.Face → ℝ)
      (Θ' : (Fin k → ℝ) × (Fin k → ℝ) × R × (h.Seam → ℝ) →L[ℝ] X.Face → ℝ),
      IsFrequencyChart X.boundaryMap (ρ.prod volume) Θ' ∧
      (∀ n ξ r w, Θ' (n, ξ, r, w) = h.diagonal (Θ (n, ξ, r)) + S w) ∧
      ∀ w s, X.boundaryValues (S w) (h.seamSource s) - X.boundaryValues (S w) (h.seamTarget s) =
        w s := by
  let s₀ : (h.Seam → ℝ) →ₗ[ℝ] X.Face → ℝ := h.seamChart ∘ₗ LinearMap.inr ℝ _ _
  let ξ₀ : (h.Seam → ℝ) →L[ℝ] Fin k → ℝ := LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
    X.phaseForm (h.diagonal (Θ (Pi.single i 1, 0))) ∘ₗ s₀)
  let S : (h.Seam → ℝ) →L[ℝ] X.Face → ℝ := LinearMap.toContinuousLinearMap s₀ -
    (h.diagonal.comp Θ).comp ((ContinuousLinearMap.inr ℝ _ _).comp
      ((ContinuousLinearMap.inl ℝ _ _).comp ξ₀))
  have hS : ∀ w, S w = h.seamChart (0, w) - h.diagonal (Θ (0, ξ₀ w, 0)) := fun w => rfl
  let Θ' : (Fin k → ℝ) × (Fin k → ℝ) × R × (h.Seam → ℝ) →L[ℝ] X.Face → ℝ :=
    (h.diagonal.comp Θ).comp ((ContinuousLinearMap.id ℝ _).prodMap
      ((ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.fst ℝ _ _))) +
    S.comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _)))
  have hΘ' : ∀ n ξ r w, Θ' (n, ξ, r, w) = h.diagonal (Θ (n, ξ, r)) + S w := fun n ξ r w => rfl
  have hd : ∀ (y : Y.Face → ℝ) s, X.boundaryValues (h.diagonal y) (h.seamSource s) -
      X.boundaryValues (h.diagonal y) (h.seamTarget s) = 0 := fun y s => by
    rw [h.diagonal_apply, h.boundaryValues_seamSource, h.boundaryValues_seamTarget]
    simp
  have hw : ∀ w s, X.boundaryValues (S w) (h.seamSource s) -
      X.boundaryValues (S w) (h.seamTarget s) = w s := fun w s => by
    have h1 := hd (Θ (0, ξ₀ w, 0)) s
    have h2 : X.boundaryValues (h.seamChart (0, w)) (h.seamSource s) -
        X.boundaryValues (h.seamChart (0, w)) (h.seamTarget s) = w s := by
      rw [h.seamChart_apply, h.boundaryValues_seamSource, h.boundaryValues_seamTarget,
        add_sub_cancel_left]
    rw [hS]
    simp only [boundaryValues, Pi.sub_apply] at h1 h2 ⊢
    linarith
  have hΘ0 : ∀ n, Θ' (n, 0) = h.diagonal (Θ (n, 0)) := fun n => by
    rw [← Prod.mk_zero_zero, ← Prod.mk_zero_zero, hΘ', map_zero, add_zero]
    rfl
  have hξ₀ : ∀ n w, X.phaseForm (h.diagonal (Θ (n, 0))) (s₀ w) = ∑ i, n i * ξ₀ w i := fun n w => by
    let f : (Fin k → ℝ) →ₗ[ℝ] ℝ := X.phaseForm.flip (s₀ w) ∘ₗ h.diagonal.toLinearMap ∘ₗ
      Θ.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
    have h1 : f n = ∑ i, n i * f (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' n, map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    exact h1
  have hS0 : ∀ n w, X.phaseForm (h.diagonal (Θ (n, 0))) (S w) = 0 := fun n w => by
    have h1 := hΘ.phaseForm_eq n (ξ₀ w, 0)
    rw [← h.phaseForm_unglue, ← h.diagonal_apply, ← h.diagonal_apply] at h1
    rw [hS, map_sub, h1, ← hξ₀]
    exact sub_self _
  refine ⟨S, Θ', ⟨?_, fun n => ?_, fun n => ?_, fun n q => ?_, fun q h1 h2 => ?_⟩, hΘ', hw⟩
  · have hμ := Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin k → ℝ))
      ((volume : Measure (Fin k → ℝ)).prod ρ)
    set μ := (volume : Measure (Fin k → ℝ)).prod ((volume : Measure (Fin k → ℝ)).prod ρ)
    -- the order of the factors
    have h1 : MeasurePreserving (fun p : (Fin k → ℝ) × (Fin k → ℝ) × R × (h.Seam → ℝ) =>
        ((p.1, p.2.1, p.2.2.1), p.2.2.2)) (volume.prod (volume.prod (ρ.prod volume)))
        (μ.prod volume) :=
      ((measurePreserving_prodAssoc (volume : Measure (Fin k → ℝ))
        ((volume : Measure (Fin k → ℝ)).prod ρ) (volume : Measure (h.Seam → ℝ))).symm
          MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id volume).prod
            ((measurePreserving_prodAssoc (volume : Measure (Fin k → ℝ)) ρ
              (volume : Measure (h.Seam → ℝ))).symm MeasurableEquiv.prodAssoc))
    -- the translation by the frequencies
    have h2 : MeasurePreserving (fun p : (h.Seam → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) × R =>
        (p.1, p.2 + (0, -ξ₀ p.1, 0))) (volume.prod μ) (volume.prod μ) :=
      (MeasurePreserving.id volume).skew_product
        (g := fun w p => p + (0, -ξ₀ w, 0))
        (by
          have := ξ₀.continuous.measurable
          fun_prop)
        (Eventually.of_forall fun w => (measurePreserving_add_right μ _).map_eq)
    have h3 := (Measure.measurePreserving_swap.comp h2).comp Measure.measurePreserving_swap
    have hΘm := Θ.continuous.measurable
    have h4 : MeasurePreserving (Prod.map Θ id) (μ.prod (volume : Measure (h.Seam → ℝ)))
        (Y.constraintMeasure.prod volume) := by
      refine ⟨hΘm.prodMap measurable_id, ?_⟩
      rw [← hΘ.map_eq, ← Measure.map_prod_map _ _ hΘm measurable_id, Measure.map_id]
    have hC : Measurable h.seamChart := h.seamChart.continuous_of_finiteDimensional.measurable
    rw [h.constraintMeasure_eq hX hY, ← ((h4.comp h3).comp h1).map_eq,
      Measure.map_map hC ((h4.comp h3).comp h1).measurable]
    congr 1
    funext p
    obtain ⟨n, ξ, r, w⟩ := p
    have h5 : ((0 : Fin k → ℝ), -ξ₀ w, (0 : R)) = -(0, ξ₀ w, 0) := by simp
    refine Eq.trans ?_ (h.seamChart_eq_add (Θ ((n, ξ, r) + (0, -ξ₀ w, 0))) w).symm
    rw [hΘ', hS, ← h.diagonal_apply, h5, map_add, map_neg, map_add, map_neg]
    abel
  · rw [hΘ0]
    exact (h.decayForm_diagonal_eq_zero_iff _).2 (hΘ.decayForm_eq n)
  · rw [hΘ0]
    exact hΘ.apply_eq n
  · have h1 := hΘ.phaseForm_eq n (q.1, q.2.1)
    rw [← h.phaseForm_unglue, ← h.diagonal_apply, ← h.diagonal_apply] at h1
    rw [hΘ0, show Θ' (0, q) = h.diagonal (Θ (0, q.1, q.2.1)) + S q.2.2 from rfl, map_add, hS0,
      add_zero, h1]
  · obtain ⟨ξ, r, w⟩ := q
    obtain rfl : w = 0 := funext fun s => by
      have h3 : ∀ s, X.boundaryValues (h.diagonal (Θ (0, ξ, r)) + S w) s = 0 := congrFun h2
      have h4 := h3 (h.seamSource s)
      have h5 := h3 (h.seamTarget s)
      have h6 := hw w s
      have h7 := hd (Θ (0, ξ, r)) s
      simp only [boundaryValues, Pi.add_apply, Pi.zero_apply] at h4 h5 h6 h7 ⊢
      linarith
    rw [hΘ', map_zero, add_zero] at h1 h2
    have h3 := hΘ.eq_zero (ξ, r) ((h.decayForm_diagonal_eq_zero_iff _).1 h1) h2
    rw [Prod.mk_eq_zero] at h3
    rw [h3.1, h3.2]
    rfl

/-- Coordinates of the variables of a gluing and of what is glued, in which their partition
functions are absolutely convergent integrals: `r` runs through variables `A r` of the gluing, and
`w` through the differences of the two values at the seams. -/
structure IsSeamChart (b : ℂ) {d : ℕ} (ρ : Measure (Fin d → ℝ)) (A : (Fin d → ℝ) →L[ℝ] Y.Face → ℝ)
    (S : (h.Seam → ℝ) →L[ℝ] X.Face → ℝ) (T : ((Y.Face → ℝ) → ℂ) →ₗ[ℂ] ℂ) : Prop where
  sub_eq (w : h.Seam → ℝ) (s : h.Seam) :
    X.boundaryValues (S w) (h.seamSource s) - X.boundaryValues (S w) (h.seamTarget s) = w s
  eq_zero (r : Fin d → ℝ) : X.decayForm (h.diagonal (A r)) = 0 → r = 0
  partitionFunction_eq (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) : α.partitionFunction b φ =
    ∫ q : (Fin d → ℝ) × (h.Seam → ℝ), α.integrand b (h.diagonal (A q.1) + S q.2) *
      φ (X.boundaryValues (h.diagonal (A q.1) + S q.2)) ∂ρ.prod volume
  isBoundedlyContinuous : IsBoundedlyContinuous Y.boundaryValues T
  apply_boundaryValues (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) :
    T (fun y => φ (Y.boundaryValues y)) = β.partitionFunction b φ
  apply_eq {κ : Type} [Fintype κ] (P : (Y.Face → ℝ) →L[ℝ] κ → ℝ)
    (hP : ∀ y, ‖Y.boundaryValues y‖ ≤ ‖P y‖)
    (hP' : ∀ y, P y = 0 ↔ X.boundaryValues (h.diagonal y) = 0) (ψ : 𝓢(κ → ℝ, ℂ)) :
    T (fun y => ψ (P y)) = ∫ r, β.integrand b (A r) * ψ (P (A r)) ∂ρ

/-- **Seam charts exist.** -/
theorem exists_isSeamChart {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : X.IsNondegenerate) (hY : Y.IsNondegenerate) :
    ∃ (d : ℕ) (ρ : Measure (Fin d → ℝ)) (A : (Fin d → ℝ) →L[ℝ] Y.Face → ℝ)
      (S : (h.Seam → ℝ) →L[ℝ] X.Face → ℝ) (T : ((Y.Face → ℝ) → ℂ) →ₗ[ℂ] ℂ),
      ρ.IsAddHaarMeasure ∧ h.IsSeamChart b ρ A S T := by
  obtain ⟨k, d, ρ, Θ, hρ, hΘ⟩ := hY.exists_isFrequencyChart (X.boundaryMap.comp h.diagonal)
    fun y hy => funext fun s => by
      rw [← h.boundaryValues_unglue y 0 s]
      exact congrFun hy _
  obtain ⟨S, Θ', hΘ', hS, hS'⟩ := h.exists_isFrequencyChart hX.1 hY.1 hΘ
  obtain ⟨T, hT, hT'⟩ := β.exists_extension hQ hb hY
  obtain ⟨T₁, hT₁, hT₁'⟩ := α.exists_extension hQ hb hX
  have hZ := fun φ => (β.eq_partitionFunction hQ hb hY (fun ψ =>
    hT ψ (β.integrable_integrand_mul hQ hb hY.1 ψ)) hT' φ)
  have hZ₁ := fun φ => (α.eq_partitionFunction hQ hb hX (fun ψ =>
    hT₁ ψ (α.integrable_integrand_mul hQ hb hX.1 ψ)) hT₁' φ)
  set c : NNReal := (2 * NNReal.pi) ^ k with hc
  have hc' : ((c : ℝ) : ℂ) = (2 * π : ℝ) ^ k := by rw [hc]; push_cast; rfl
  have hρ' : (ρ.prod (volume : Measure (h.Seam → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨d, c • ρ, Θ.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)),
    S, T, Measure.IsAddHaarMeasure.nnreal_smul ρ
      (pow_ne_zero _ (mul_ne_zero two_ne_zero NNReal.pi_ne_zero)), hS', fun r hr => ?_, fun φ => ?_,
    hT', hZ, fun P hP hP' ψ => ?_⟩
  · exact congrArg Prod.snd (hΘ.eq_zero (0, r) ((h.decayForm_diagonal_eq_zero_iff _).1
      (congrArg Prod.fst hr)) (congrArg Prod.snd hr))
  · rw [← hZ₁, Measure.prod_smul_left, integral_smul_nnreal_measure, NNReal.smul_def, real_smul,
      hc']
    have h1 : ∀ q : (Fin d → ℝ) × (h.Seam → ℝ), Θ' (0, 0, q) = h.diagonal (Θ (0, 0, q.1)) + S q.2 :=
      fun q => hS 0 0 q.1 q.2
    have h2 := hΘ'.eq_integral hQ hb α (fun _ => le_rfl) hT₁ hT₁' φ
    simp only [h1] at h2
    exact h2
  · rw [integral_smul_nnreal_measure, NNReal.smul_def, real_smul, hc']
    exact (hΘ.congr hP').eq_integral hQ hb β hP hT hT' ψ

end Shape.IsGluing

end QuantumTeichmuller.OrderedTriangulation
end
