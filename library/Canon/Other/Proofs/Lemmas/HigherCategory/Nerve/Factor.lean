import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred

/-!
# Contractible nerves through final functors

If the nerve of a functor into `E` is a weak equivalence, as for a final one, and is joined by
natural transformations to a functor through a category with contractible nerve, then the nerve of
`E` is contractible.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace Canon

variable {P E D : Type} [SmallCategory P] [SmallCategory E] [SmallCategory D]

/-- Functors joined by a natural transformation induce the same maps on the components of the
spaces of maps out of nerves. -/
theorem mapπ₀_pre_nerveMap_congr {F G : P ⥤ E} (η : F ⟶ G) (Z : SSet.{0}) :
    SSet.mapπ₀ ((MonoidalClosed.pre (nerveMap F)).app Z) =
      SSet.mapπ₀ ((MonoidalClosed.pre (nerveMap G)).app Z) := by
  funext x
  induction x using π₀_ihom_induction with
  | h u =>
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex]
    exact π₀_ihomVertex_nerveMap_eq (.rel _ _ ⟨η⟩) u

/-- If the nerve of `π` is a weak equivalence and natural transformations join `π` to a functor
factoring through a category with contractible nerve, the target of `π` has contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_factor (π G : P ⥤ E) (hπ : IsWeakEquivalence
      (nerveMap π)) (pr : P ⥤ D) (d : D ⥤ E)
    (hD : IsWeakEquivalence (terminal.from (nerve D))) (τ : G ⟶ π) (ρ : G ⟶ pr ⋙ d) :
    IsWeakEquivalence (terminal.from (nerve E)) := by
  have hd : IsWeakEquivalence (nerveMap d) := fun Z hZ ↦ by
    have h := hπ Z hZ
    rw [← mapπ₀_pre_nerveMap_congr τ, mapπ₀_pre_nerveMap_congr ρ,
      show SSet.mapπ₀ ((MonoidalClosed.pre (nerveMap (pr ⋙ d))).app Z) =
        SSet.mapπ₀ ((MonoidalClosed.pre (nerveMap pr)).app Z) ∘
          SSet.mapπ₀ ((MonoidalClosed.pre (nerveMap d)).app Z) from by
        funext x
        induction x using π₀_ihom_induction with
        | h u =>
          simp only [Function.comp_apply, mapπ₀_pre_ihomVertex]
          rfl] at h
    refine ⟨Function.Injective.of_comp h.1, ?_⟩
    have h' := hD Z hZ
    rw [show terminal.from (nerve D) = nerveMap d ≫ terminal.from (nerve E) from
      (terminal.comp_from _).symm] at h'
    intro y
    obtain ⟨x, rfl⟩ := h'.2 y
    exact ⟨SSet.mapπ₀ ((MonoidalClosed.pre (terminal.from (nerve E))).app Z) x, by
      induction x using π₀_ihom_induction with
      | h u => simp [mapπ₀_pre_ihomVertex, -SSet.mapπ₀_mk]⟩
  exact (IsWeakEquivalence.comp_iff_right hd).1 ((terminal.comp_from (nerveMap d)).symm ▸ hD)

end Canon
