import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ExhaustionBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.GroupCoproducts
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# The homology of a value as a functor to groups

The homology of the value of a sheaf at a dg point, in one degree, is a homological functor to
abelian groups that preserves countable coproducts.

* `SatakeTheory.CoarseFunctor.exists_valueHomology`: the statement.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory Triangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {T : Prestack k}

/-- The homology of the value at a dg point, in one degree. -/
theorem exists_valueHomology (p : (dgPoints T : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∃ h : StableHomotopy (isStableCategory_qcoh T) ⥤ AddCommGrpCat.{u + 1}, h.IsHomological ∧
      PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) h ∧
        ∀ N : (QCoh T : SSet.{u + 1}) _⦋0⦌, IsZero (h.obj (hoObj N)) ↔
          ∀ a, ((valueTuple T N p).obj a).toDGModule.HomologyVanishes n := by
  have hC := isStableCategory_qcoh T
  have := hC.quasicategory
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra T).app _ p = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hc : HasCoproducts.{u} (hoFunctor.obj (QCoh T : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh T)
  have : HasCoproducts.{u} (StableHomotopy hC) := hc
  obtain ⟨h, h₁, h₂, h₃⟩ : ∃ h : StableHomotopy hC ⥤ AddCommGrpCat.{u + 1}, h.IsHomological ∧
      (∀ M : StableHomotopy hC, IsZero (h.obj M) ↔
        (moduleOf R ((pointValue hR).app _ M.as.as)).toDGModule.HomologyVanishes n) ∧
      ∀ W, CompactLocalizing.HasFiniteSupports.{u} h W := by
    let _ := suspensionHasShift hC
    let _ := hoPreadditive hC
    have := hasZeroObject_hoFunctor hC.exists_zero
    have := fun n => additive_shiftFunctor_hoFunctor hC n
    let _ := cofiberPretriangulated hC (suspensionShiftIso hC)
    obtain ⟨h, h₁, h₂, -, h₃⟩ := exists_valueDegree (suspensionShiftIso hC) (fun _ => Iff.rfl) hR n
    exact ⟨h, h₁, h₂, fun W => h₃ (𝟭 _) W⟩
  refine ⟨h, h₁, preservesColimitsOfShape_of_exists_sum h fun Y x => ?_, fun N => (h₂ _).trans ?_⟩
  · obtain ⟨s, hs⟩ := h₃ (fun n => Y ⟨n⟩) x
    refine ⟨s, fun j => h.map (CompactLocalizing.proj Y j) x, Eq.trans ?_ hs.symm⟩
    exact Finset.sum_congr rfl fun j _ => by rw [h.map_comp, ConcreteCategory.comp_apply]
  · rw [valueTuple_eq_pointValue hR]
    exact ⟨fun h _ => h, fun h => h 0⟩

end SatakeTheory.CoarseFunctor

end
