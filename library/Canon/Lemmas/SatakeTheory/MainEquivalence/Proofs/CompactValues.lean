import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.InfinityCat.Stable.IdempotentComplete
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.ClosedActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartHomology
import Canon.Lemmas.SatakeTheory.MainEquivalence.VanishingTower

/-!
# Functors on compact objects from their kernels

Let a functor of cocomplete stable infinity-categories that preserves small colimits have a fully
faithful left adjoint on homotopy categories.  If the objects that it kills have no maps to compact
objects, it is fully faithful on compact objects.  Then its values at compact objects are closed
under retracts.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_of_eq_zero_of_isZero`
* `SatakeTheory.MainEquivalence.exists_isCardinalCompact_iso`
-/

universe v v' u u'

open CategoryTheory Limits Simplicial SSet InfinityCat
open scoped Cardinal

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A functor that is bijective on the endomorphisms of `K` reaches the retracts of its value at
`K`, if idempotents split. -/
theorem exists_retract_of_retract {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsIdempotentComplete C] (F : C ⥤ D) {K : C}
    (hK : Function.Bijective (F.map : (K ⟶ K) → _)) {M : D} (r : Retract M (F.obj K)) :
    ∃ x : C, Nonempty (Retract x K) ∧ Nonempty (F.obj x ≅ M) := by
  obtain ⟨p, hp⟩ := hK.2 (r.r ≫ r.i)
  obtain ⟨x, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split K p
    (hK.1 (by rw [F.map_comp, hp, Category.assoc, r.retract_assoc]))
  have h : F.map e ≫ F.map i = r.r ≫ r.i := by rw [← F.map_comp, h₂, hp]
  refine ⟨x, ⟨⟨i, e, h₁⟩⟩, ⟨⟨F.map i ≫ r.r, r.i ≫ F.map e, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← reassoc_of% h, ← F.map_comp, ← F.map_comp, ← F.map_comp, h₁,
      reassoc_of% h₁, F.map_id]
  · rw [Category.assoc, reassoc_of% h, r.retract_assoc, r.retract]

variable {C D : SSet.{u + 1}} {hC : IsStableCategory C} {hD : IsStableCategory D} {c : C ⟶ D}

/-- **Full faithfulness from the kernel**: a functor that preserves small colimits and has a fully
faithful left adjoint is bijective on the maps to an object if the objects that it kills have no
maps to this object. -/
theorem bijective_map_of_eq_zero_of_isZero (hc : SSet.PreservesSmallColimits.{u} c)
    {e : StableHomotopy hD ⥤ StableHomotopy hC} (adj : e ⊣ StableHomotopy.map hC hD c)
    [IsIso adj.unit] {F : StableHomotopy hC}
    (hF : ∀ T, IsZero ((StableHomotopy.map hC hD c).obj T) → ∀ f : T ⟶ F, f = 0)
    (G : StableHomotopy hC) :
    Function.Bijective ((StableHomotopy.map hC hD c).map : (G ⟶ F) → _) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hD) hc
  exact bijective_map_of_eq_zero adj hF G

/-- **Retracts of values at compact objects are values at compact objects** of a functor that is
fully faithful on compact objects. -/
theorem exists_isCardinalCompact_iso (hCc : SSet.IsCocomplete.{u} C) {K : C _⦋0⦌}
    (hK : SSet.IsCardinalCompact.{u} ℵ₀ K)
    (hff : Function.Bijective
      ((StableHomotopy.map hC hD c).map : ((hoObj K : StableHomotopy hC) ⟶ hoObj K) → _))
    {M : StableHomotopy hD} (r : Retract M ((StableHomotopy.map hC hD c).obj (hoObj K))) :
    ∃ x : C _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ∧
      Nonempty ((hoObj (c.app _ x) : StableHomotopy hD) ≅ M) := by
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hC) hCc
  have : HasCoproductsOfShape ℕ (StableHomotopy hC) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have : IsIdempotentComplete (StableHomotopy hC) :=
    Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
  obtain ⟨x, ⟨s⟩, ⟨i⟩⟩ := exists_retract_of_retract (StableHomotopy.map hC hD c) hff r
  exact ⟨x.as.as, (CoarseFunctor.Vanishing.factorsFiniteSums_iff_isCardinalCompact hCc x).1
    (ObjectProperty.prop_of_retract _ s
      ((CoarseFunctor.Vanishing.factorsFiniteSums_iff_isCardinalCompact hCc _).2 hK)), ⟨i⟩⟩

end SatakeTheory.MainEquivalence

end
