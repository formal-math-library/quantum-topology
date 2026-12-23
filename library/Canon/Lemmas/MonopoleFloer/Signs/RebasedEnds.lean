/-
The official signs of ends for two zero terms.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.RebasedSums

/-!
# Official signs of ends for two zero terms

The linearised monopole equations over a cylinder are read over the inverse of the equations with
one constant zero term.  The official signs of ends do not depend on this term if the index is even.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isOtherGreen_green`: the Green operators of two terms.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine.areOtherSigns`: the signs on paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.areOtherSigns`: **the official signs of
  ends** for two zero terms.
-/

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory Topology UniformSpace
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction
open private carried_apply_mk from Canon.Lemmas.MonopoleFloer.Signs.OfficialSums

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {β β' : D.ZeroTerm} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {σ σ' : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs)))}

section Signs

variable (hβ : (D.line (.const ℝ β)).IsInvertible) (hβ' : (D.line (.const ℝ β')).IsInvertible)
include hβ hβ'

private theorem greenOperator_jetPaths (J : D.spinc.pairs.jets) :
    greenOperator (D.green β) (.const ℝ (β' - β)) (jetPaths hβ J) = jetPaths hβ' J := by
  rw [jetPaths_apply, jetPaths_apply]
  exact greenOperator_green hβ (.const ℝ β') J

/-- **The Green operators** of two zero terms. -/
theorem isOtherGreen_green : IsOtherGreen (β' - β) (D.green β) (D.green β') where
  isInvertible := ⟨(jetPaths hβ).symm.trans (jetPaths hβ'), ContinuousLinearMap.ext fun f => by
    have h1 := greenOperator_jetPaths hβ hβ' ((jetPaths hβ).symm f)
    rw [(jetPaths hβ).apply_symm_apply] at h1
    exact h1.symm⟩
  comp_eq := ContinuousLinearMap.ext fun f => by
    obtain ⟨J, rfl⟩ := (jetPaths hβ).surjective f
    rw [ContinuousLinearMap.comp_apply, greenOperator_jetPaths hβ hβ', jetPaths_apply,
      jetPaths_apply]
    exact (green_paths hβ' J).trans (green_paths hβ J).symm

/-- **The signs on paths** for two zero terms. -/
theorem IsPathLine.areOtherSigns (h : IsPathLine β ρ σ) (h' : IsPathLine β' ρ σ') (s t : D.Limit) :
    AreOtherSigns (β' - β) (D.green β) (greenHull (-1) (D.green β) (s.term - β) (t.term - β))
      (σ s t) (σ' s t) := by
  obtain ⟨p, q, S₀, hS₀, i₀⟩ := (isGlueing_limits (D := D) 0 s s t).second.exists_isInvertible
  have h1 {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible) (J : D.spinc.pairs.jets)
      (c : Fin p → ℝ) := carried_apply_mk (A := jetPaths hβ) (B := D.valuePaths) S₀ J c
  have h2 : carried (jetPaths hβ') D.valuePaths S₀ ∘L
      (greenOperator (D.green β) (.const ℝ (β' - β))).prodMap (.id ℝ (Fin p → ℝ)) =
        carried (jetPaths hβ) D.valuePaths S₀ := by
    refine ContinuousLinearMap.ext fun ⟨f, c⟩ => ?_
    obtain ⟨J, rfl⟩ := (jetPaths hβ).surjective f
    refine (congrArg (fun f => carried (jetPaths hβ') D.valuePaths S₀ (f, c))
      (greenOperator_jetPaths hβ hβ' J)).trans ?_
    exact (h1 hβ' J c).trans (h1 hβ J c).symm
  simp only [jetPaths_apply] at h1
  have h3 := h.apply_eq hS₀ i₀ (h1 hβ)
  have h4 := h'.apply_eq hS₀ i₀ (h1 hβ')
  have h5 := h'.isGreenLine
  have h6 : corner (carried (jetPaths hβ') D.valuePaths S₀) ∈
      greenHull (-1) (D.green β') (s.term - β') (t.term - β') := by
    refine subset_hull _ ?_
    rw [← carriedClass_lines hβ' (by norm_num), corner_carried]
    exact comp_comp_mem_carriedClass hS₀
  have h7 (s : D.Limit) : s.term - β' = s.term - β - (β' - β) :=
    (sub_sub_sub_cancel_right _ _ _).symm
  simp only [h7] at h5 h6
  intro m n S hS hSi
  refine (isOtherGreen_green hβ hβ').areOtherSigns h.isGreenLine h5 h6 h4.1 ?_ hS hSi
  rw [h2, h3.2, h4.2]

/-- **The opposite Green operators** of two zero terms. -/
theorem isOtherGreen_opposite_green : IsOtherGreen (β - β') (oppositeOperator (D.green β))
    (oppositeOperator (D.green β')) := by
  have h1 := (isOtherGreen_green hβ hβ').opposite
  rwa [neg_sub] at h1

/-- **Opposite signs** for two zero terms. -/
theorem IsPathLine.areOtherSigns_opposite (h : IsPathLine β ρ σ) (h' : IsPathLine β' ρ σ')
    (s t : D.Limit) : AreOtherSigns (β - β') (oppositeOperator (D.green β))
      (greenHull 1 (oppositeOperator (D.green β)) (β - s.term) (β - t.term)) (oppositeSigns σ s t)
        (oppositeSigns σ' s t) := by
  intro m n S hS hSi
  rw [← neg_sub β', ← neg_sub s.term, ← neg_sub t.term] at hS
  rw [← neg_sub β']
  exact AreOtherSigns.opposite (h.areOtherSigns hβ hβ' h' s t) (neg_neg 1).symm hS hSi

end Signs

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  {𝓛 : Type*} {R₁ : PathOperator H₁} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {τ₀ υ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit →
    BorderFunction (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))
      (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))}

/-- **The official signs of ends** for two zero terms agree if the index is even. -/
theorem AreEndSigns.areOtherSigns (h : D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀)
    (h' : D.AreEndSigns β' ρ R₁ β₁ σ₁ υ₀) {l m : 𝓛 × D.Limit}
    (he : HasParity (greenHull 1 (greenSum R₁ (adjoint (oppositeOperator (D.green β))))
      (termSum (β₁ l.1) (adjoint (β - l.2.term))) (termSum (β₁ m.1) (adjoint (β - m.2.term)))) 0) :
    AreOtherSigns (termSum 0 (adjoint (β - β')))
      (greenSum R₁ (adjoint (oppositeOperator (D.green β))))
      (greenHull 1 (greenSum R₁ (adjoint (oppositeOperator (D.green β))))
        (termSum (β₁ l.1) (adjoint (β - l.2.term))) (termSum (β₁ m.1) (adjoint (β - m.2.term))))
      (τ₀ l m) (υ₀ l m) := by
  obtain ⟨hβ, σ, hσ, hs⟩ := h
  obtain ⟨hβ', σ', hσ', hs'⟩ := h'
  have h1 (l : 𝓛 × D.Limit) : β' - l.2.term = β - l.2.term - (β - β') :=
    (sub_sub_sub_cancel_left _ _ _).symm
  simp only [h1] at hs'
  intro p q S hS hSi
  exact hs.areOtherSigns (β₂ := fun l : 𝓛 × D.Limit => β - l.2.term) hs'
    (isOtherGreen_opposite_green hβ hβ') (hσ.areOtherSigns_opposite hβ hβ' hσ' l.2 m.2) he hS hSi

end FurtherProofs.MonopoleKnot.SliceDatum
