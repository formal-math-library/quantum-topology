import Canon.Lemmas.ChordDiagram.FramedFunctional
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.Jacobi.ClosedDeframe
import Canon.Lemmas.Vassiliev.Fundamental.Assembly

/-!
# Symbols of Vassiliev invariants from functionals on closed Jacobi diagrams

A rational linear functional on the space of closed Jacobi diagrams, composed with the deframing
of closed diagrams and evaluated on the closed diagrams of the chord diagrams with `n` chords,
satisfies the four-term relations and vanishes on the diagrams with an isolated chord. By the
fundamental theorem of Vassiliev invariants it is therefore, with complex values, the symbol in
order `n` of a Vassiliev invariant of knots of order at most `n`
(`Vassiliev.exists_isSymbol_closedDeframe`).
-/

noncomputable section

open scoped Manifold

namespace Vassiliev

open Jacobi ChordDiagram Knot

/-- Every rational linear functional on closed diagrams, composed with the deframing, is the
symbol of a complex Vassiliev invariant of knots. -/
theorem exists_isSymbol_closedDeframe (ψ : ClosedSpace ℚ →ₗ[ℚ] ℚ) (n : ℕ) :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ,
      Link.IsVassilievOfOrderLE n v ∧ IsSymbol n v
        (fun D : {D : OnCircles 1 // D.order = n} =>
          ((ψ (closedDeframe ℚ (TangleSpace.of ℚ _ (ofChordDiagram D.1))) : ℚ) : ℂ)) := by
  classical
  set F : ChordDiagram.Space ℚ 1 →ₗ[ℚ] ℚ := ψ ∘ₗ closedDeframe ℚ ∘ₗ ofChordSpace ℚ with hF
  set g : OnCircles 1 → ℂ := fun D =>
    ((ψ (closedDeframe ℚ (TangleSpace.of ℚ _ (ofChordDiagram D))) : ℚ) : ℂ) with hg
  have hgF : ∀ D, g D = ((F (ChordDiagram.Space.of ℚ D) : ℚ) : ℂ) := fun D => by
    rw [hF, LinearMap.comp_apply, LinearMap.comp_apply, ofChordSpace_of]
  obtain ⟨ε, hε⟩ := ChordDiagram.Space.exists_linearMap_of_diagram ℂ (N := ℂ) g (by
    intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    have h := congrArg F
      (ChordDiagram.Space.of_sub_of_add_of_sub_of ℚ w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne)
    rw [map_sub, map_add, map_sub, map_zero] at h
    rw [hgF, hgF, hgF, hgF]
    exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) h)
  have hw : (fun D : {D : OnCircles 1 // D.order = n} => g D.1) ∈ unframedWeightSystem ℂ n := by
    refine ⟨?_, fun D hD => ?_⟩
    · have h := apply_class_mem_weightSystem (R := ℂ) (n := n)
        (ε ∘ₗ (ChordDiagram.Space.degree ℂ 1 n).subtype)
      have e : (fun D : {D : OnCircles 1 // D.order = n} => g D.1) =
          fun D : {D : OnCircles 1 // D.order = n} =>
            (ε ∘ₗ (ChordDiagram.Space.degree ℂ 1 n).subtype)
              ⟨Submodule.Quotient.mk (Finsupp.single D.1 1),
                Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩ :=
        funext fun D => (hε D.1).symm
      rw [e]
      exact h
    · change ((ψ (closedDeframe ℚ (TangleSpace.of ℚ _ (ofChordDiagram D.1))) : ℚ) : ℂ) = 0
      rw [closedDeframe_of_ofChordDiagram_eq_zero ℚ hD, map_zero, Rat.cast_zero]
  obtain ⟨v, hv⟩ := surjective_symbolMap (R := ℂ) n ⟨_, hw⟩
  refine ⟨v.1, v.2, ?_⟩
  have h := isSymbol_symbolMap v
  rw [hv] at h
  exact h

end Vassiliev

end
