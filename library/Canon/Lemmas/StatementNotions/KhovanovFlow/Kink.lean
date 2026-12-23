/-
The Khovanov flow category of the unknot with one negative crossing.
-/
import Canon.Khovanov.LadybugLeft
import Canon.Lemmas.Burnside.RealizationOneSphere
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Khovanov.SpectrumExists
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Realization
import Canon.Lemmas.StatementNotions.KhovanovFlow.Values

/-!
# The Khovanov flow category of the unknot with one negative crossing

In the quantum grading `1` the diagram of the unknot with one negative crossing has one generator,
over the vertex `1` of the cube.  A realisation of its Khovanov flow category has therefore one cell
of dimension one, and the space that belongs to the unknot is its formal desuspension.
-/

namespace StatementNotions

open CategoryTheory KhovanovB LinkPoly.HomflyExample

/-- If a diagram on the cube of dimension one has one element, over the vertex `1`, then the reduced
cohomology of the realisations of its flow category is the integers in degree `1`. -/
theorem IsFlowRealization.nonempty_reducedCohomology_one
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1)) Burnside.FiniteSet.{0}}
    {X : Topology.FormalSuspension.{0}} (hX : IsFlowRealization F X)
    (h₀ : Nat.card (F.obj ⟨⟨fun _ => false⟩⟩).carrier = 0)
    (h₁ : Nat.card (F.obj ⟨⟨fun _ => true⟩⟩).carrier = 1) :
    Nonempty (X.reducedCohomology ℤ ℤ 1 ≃ₗ[ℤ] ℤ) := by
  have : IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier :=
    (Nat.card_eq_zero.1 h₀).resolve_right fun h => h.not_finite (F.obj ⟨⟨fun _ => false⟩⟩).finite
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h₁
  have : Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier := ⟨⟨x⟩, fun y => hs.elim y x⟩
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F _ le_rfl
  obtain ⟨e₁⟩ := hX.nonempty_reducedCohomology_linearEquiv R ℤ ℤ 1
  obtain ⟨e₂⟩ :=
    Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_suspension ℤ ℤ R
  exact ⟨e₁.trans e₂⟩

/-- A realisation of the Khovanov flow category of the unknot with one negative crossing in the
quantum grading `1`, before the desuspension, has the integers as reduced cohomology in degree `1`.
There are no ladybug configurations, so the functor is a Khovanov functor for both matchings. -/
theorem exists_isFlowRealization_kinkNeg :
    ∃ F X, IsBurnsideFunctor kinkNeg kinkNegO {1} F ∧ IsBurnsideFunctorLeft kinkNeg kinkNegO {1} F ∧
      IsFlowRealization F X ∧ Nonempty (X.reducedCohomology ℤ ℤ 1 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨F, hF⟩ := exists_isBurnsideFunctor kinkNeg kinkNegO {1}
  obtain ⟨e, he, -⟩ := id hF
  obtain ⟨X, hX⟩ := KhovanovFlow.exists_isFlowRealization F
  have hcard : ∀ s : kinkNeg.State, Nat.card (F.obj ⟨⟨s⟩⟩).carrier =
      (Finset.univ.filter fun l : kinkNeg.Circle s → Bool =>
        (EnhancedState.mk s l).qDegree +
          (Finset.univ.filter fun c => kinkNeg.sign kinkNegO c = 1).card -
            2 * (Finset.univ.filter fun c => kinkNeg.sign kinkNegO c = -1).card = 1).card :=
    fun s => by
      rw [Nat.card_congr (e s),
        Nat.card_congr (Equiv.subtypeEquivRight fun _ => Set.mem_singleton_iff),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact ⟨F, X, hF, ⟨e, he, fun s a b h => absurd (Subsingleton.elim (α := Fin 1) a b) h.1⟩, hX,
    hX.nonempty_reducedCohomology_one ((hcard fun _ => false).trans (by decide))
      ((hcard fun _ => true).trans (by decide))⟩

end StatementNotions
