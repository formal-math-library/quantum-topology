import Canon.Lemmas.Supergeometry.Line.CircleSpinors
import Canon.Lemmas.Supergeometry.Line.DualLines
import Canon.Lemmas.Supergeometry.Line.PartTheory
import Canon.Lemmas.Supergeometry.Line.PointRank

/-!
# Field theories that are no equivalences

The theory that evaluates functions on labellings does not determine them.  The theory that is zero
on nonempty objects and bordisms does not give all maps.

## Main results

* `Supermanifold.not_isEquivalence_labelTheory`, `Supermanifold.not_isEquivalence_partTheory`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

open ModuleSheaf LineBordism.Over LineFamily.GlobalCoords

/-- The theory that evaluates functions on labellings at one of several labels is no equivalence:
it does not determine the functions. -/
theorem not_isEquivalence_labelTheory {F : Type} [Finite F] [Nontrivial F] (i : F) :
    ¬ FermionicPowers.IsEquivalence (labelTheory i (.const PUnit.unit.{1})) := fun h => by
  obtain ⟨j, hij⟩ := exists_ne i
  let B := pointObject.refl
  have hB s : Nonempty (B.CoreAt s) := (connectedSpace_line 0 ⊤ s).toNonempty
  have h₁ := LineBordism.value_delta_constLabels (F := F) hB
  have h₀ : FiniteCovering.delta (B.constLabels j ⊤) = 0 :=
    (h (refl pointObject.overPoint) ⊤).1 ((LinearMap.ext fun y => ?_).trans (map_zero _).symm)
  · refine one_ne_zero_functions (S := superDomain 0 0 ⊤) ⟨0, trivial⟩ ?_
    refine (truthValue_of rfl).symm.trans ((h₁ j j).symm.trans ?_)
    rw [h₀]
    exact map_zero _
  · exact (congrArg (fun a => (mulBilinear _).app ⊤ a y)
      ((h₁ i j).trans (truthValue_of_not hij.symm))).trans
        (zero_mul (M₀ := (superDomain 0 0 ⊤).functions ⊤) y)

/-- The theory that is zero on nonempty objects and bordisms is no equivalence: it is zero on
circles, which does not give all functions. -/
theorem not_isEquivalence_partTheory :
    ¬ FermionicPowers.IsEquivalence (partTheory ⊥ (.const PUnit.unit.{1})) := fun h => by
  let c := LineFamily.productCoords (p := 0) 0 ⊤
  let B := (c.spinCircleBordism one_pos 1).overPoint
  have h₀ : IsEmpty (emptyObject (superDomain 0 0 ⊤)).overPoint.1.core.space :=
    inferInstanceAs (IsEmpty (emptyObject _).core.space)
  obtain ⟨v, hv, -⟩ := h.exists_isFreeOn B h₀ h₀
  have : Subsingleton (((partTwist 𝓘(ℝ, PUnit.{1}) ⊥).obj B).sections ⊤) :=
    subsingleton_cutFunctions (within_bot fun s =>
      ⟨⟨(s, 0), (core_closedBordism _ (c.isProperMap_spinCircle one_pos 1)).superset trivial⟩,
        c.proj_circle _ _⟩) ⊤
  exact one_ne_zero_functions (S := superDomain 0 0 ⊤) ⟨0, trivial⟩
    ((hv.bijective ⊤).1 (Subsingleton.elim _ _))

end Supermanifold

end
