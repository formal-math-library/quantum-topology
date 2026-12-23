import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Weak equivalences and Kan fibrations in a larger universe

## Main results

* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map`
* `SatakeTheory.AnimatedEquivalence.fibration_uliftFunctor_map`
-/

universe v u

open CategoryTheory Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace SatakeTheory.AnimatedEquivalence

/-- A weak equivalence lifts to a weak equivalence in a larger universe. -/
theorem isWeakEquivalence_uliftFunctor_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsWeakEquivalence f) : IsWeakEquivalence (SSet.uliftFunctor.{v, u}.map f) :=
  (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 ((SSet.Ulift.isWeakEquivalence_map_iff _).2
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hf))

/-- A Kan fibration lifts to a Kan fibration in a larger universe. -/
theorem fibration_uliftFunctor_map {X Y : SSet.{u}} (f : X ⟶ Y) [Fibration f] :
    Fibration (SSet.uliftFunctor.{v, u}.map f) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  suffices h : HasLiftingProperty (SSet.uliftFunctor.{v, u}.map Λ[n + 1, i].ι)
      (SSet.uliftFunctor.{v, u}.map f) from
    HasLiftingProperty.of_arrow_iso_left (SSet.Ulift.hornArrowIso.{v} i) _
  have : HasLiftingProperty Λ[n + 1, i].ι f :=
    SSet.anodyneExtensions.horn_ι i _ ((HomotopicalAlgebra.fibration_iff f).1 inferInstance)
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.Ulift.fullyFaithful.{v}.map_surjective a
  obtain ⟨b, rfl⟩ := SSet.Ulift.fullyFaithful.{v}.map_surjective b
  have sq' : CommSq a Λ[n + 1, i].ι f b := ⟨SSet.Ulift.fullyFaithful.{v}.map_injective (by
    simpa only [Functor.map_comp] using sq.w)⟩
  exact ⟨⟨⟨SSet.uliftFunctor.{v, u}.map sq'.lift, by rw [← Functor.map_comp, sq'.fac_left],
    by rw [← Functor.map_comp, sq'.fac_right]⟩⟩⟩

end SatakeTheory.AnimatedEquivalence
