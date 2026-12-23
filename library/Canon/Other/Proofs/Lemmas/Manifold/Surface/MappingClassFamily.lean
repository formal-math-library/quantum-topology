import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Mapping classes along smooth families of diffeomorphisms

A smooth family of marked diffeomorphisms over an interval has a constant mapping class, and a
diffeomorphism joined smoothly to the identity preserves every orientation.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (o : ManifoldOrientation I M)

/-- The end of a smooth family of diffeomorphisms that starts at the identity preserves
orientations. -/
theorem IsSmoothlyIsotopicToId.isOrientationPreserving {P : Set M} {f : M → M}
    (h : IsSmoothlyIsotopicToId I P f) : IsOrientationPreserving o o f := by
  obtain ⟨F, G, hF, hG, hGF, -, -, h0, h1⟩ := h
  intro x
  rw [show f = fun y => F (1, y) from funext fun y => (h1 y).symm]
  refine preservesOrientation_family (fun t => (hF.of_le (by simp)).contMDiffAt)
    (fun t => ?_) _ o ?_
  · exact bijective_differential_of_leftInverse
      ((hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      ((hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      (fun y => hGF t y)
  · rw [show (fun v => F (0, v)) = id from funext h0, h0]
    exact isOrientationPreserving_id o x

variable {o} {P : Set M}

/-- A smooth family of marked diffeomorphisms, with smooth inverses, over an interval has one
mapping class at its two ends, provided it moves no marked point. -/
theorem MappingClassGroup.mk_eq_mk_of_family (K : ℝ → markedDiffeomorphismGroup o P) {a b : ℝ}
    (hK : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (K p.1 : M ≃ₜ M) p.2)
      (uIcc a b ×ˢ univ))
    (hK' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (K p.1 : M ≃ₜ M).symm p.2)
      (uIcc a b ×ˢ univ))
    (hP : ∀ t ∈ uIcc a b, ∀ p ∈ P, (K t : M ≃ₜ M) p = (K a : M ≃ₜ M) p) :
    MappingClassGroup.mk o P (K a) = MappingClassGroup.mk o P (K b) := by
  let τ : ℝ → ℝ := fun s => a + Real.smoothTransition s * (b - a)
  have hτ : ∀ s, τ s ∈ uIcc a b := fun s => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨Real.smoothTransition s,
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩, rfl⟩
  have hτs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ :=
    (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)).contMDiff
  have hmaps : ∀ p : ℝ × M, (τ p.1, p.2) ∈ uIcc a b ×ˢ (univ : Set M) :=
    fun p => ⟨hτ p.1, mem_univ _⟩
  rw [mk_eq_mk_iff]
  refine ⟨fun p => (K a : M ≃ₜ M).symm ((K (τ p.1) : M ≃ₜ M) p.2),
    fun p => (K (τ p.1) : M ≃ₜ M).symm ((K a : M ≃ₜ M) p.2), ?_, ?_, fun t x => ?_, fun t x => ?_,
    fun t p hp => ?_, fun x => ?_, fun x => ?_⟩
  · exact (K a).2.1.2.comp
      (hK.comp_contMDiff ((hτs.comp contMDiff_fst).prodMk contMDiff_snd) hmaps)
  · exact hK'.comp_contMDiff
      ((hτs.comp contMDiff_fst).prodMk ((K a).2.1.1.comp contMDiff_snd))
      fun p => hmaps (p.1, (K a : M ≃ₜ M) p.2)
  · simp
  · simp
  · simp [hP _ (hτ t) p hp]
  · simp [τ, Real.smoothTransition.zero]
  · simp [τ, Real.smoothTransition.one]

end Canon

end
