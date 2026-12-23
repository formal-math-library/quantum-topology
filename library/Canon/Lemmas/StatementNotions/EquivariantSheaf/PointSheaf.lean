/-
Sheaves over a point with given dimensions.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Point

/-!
# Sheaves over a point with given dimensions

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.pointSheaf d`: the part of weight `j` has the dimension `d j`.
* `FurtherTheory.EquivariantSheaf.isCoherent_pointSheaf_iff`: it is coherent if and only if only
  finitely many of these dimensions differ from zero.
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- The sheaf over a point whose part of weight `j` has the dimension `d j`. -/
def pointSheaf (d : ℤ → ℕ) : point.Modules :=
  pointEquivalence.inverse.obj fun j => ModuleCat.of ℂ (Fin (d j) → ℂ)

theorem finrank_pointSheaf (d : ℤ → ℕ) (j : ℤ) :
    Module.finrank ℂ (pointEquivalence.functor.obj (pointSheaf d) j) = d j :=
  Module.finrank_fin_fun ℂ

/-- It is coherent if and only if its total dimension is finite. -/
theorem isCoherent_pointSheaf_iff {d : ℤ → ℕ} :
    IsCoherent (pointSheaf d) ↔ (Function.support d).Finite := by
  refine (isCoherent_point_iff _).trans ⟨fun ⟨_, t, ht⟩ => t.finite_toSet.subset fun j hj => ?_,
    fun h => ⟨fun j => inferInstanceAs (Module.Finite ℂ (Fin (d j) → ℂ)), h.toFinset,
      fun j hj => ?_⟩⟩
  · by_contra hj'
    exact hj ((finrank_pointSheaf d j).symm.trans (ht j hj'))
  · refine (finrank_pointSheaf d j).trans ?_
    simpa using hj

/-- It is not zero if one of the dimensions differs from zero. -/
theorem not_isZero_pointSheaf {d : ℤ → ℕ} {j : ℤ} (h : d j ≠ 0) : ¬IsZero (pointSheaf d) :=
  fun h' => h <| (finrank_pointSheaf d j).symm.trans <|
    @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ <| ModuleCat.subsingleton_of_isZero <|
      (IsZero.iff_id_eq_zero _).2 <| congrArg (fun φ => φ.hom.app (⟨PUnit.unit, j⟩ : point.Site))
        (h'.eq_of_src (𝟙 _) 0)

end FurtherTheory.EquivariantSheaf

end
