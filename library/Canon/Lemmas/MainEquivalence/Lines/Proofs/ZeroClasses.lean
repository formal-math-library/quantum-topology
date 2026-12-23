import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineOperatorLaws

/-!
# Lines with the class zero

The class of a line is zero if and only if it is so as a morphism from the unit.  Multiplication
with the class becomes zero along a map of prestacks if and only if multiplication with the class of
the inverse image is zero.

## Main results

* `LanglandsStatement.StackLine.lineArrow_eq_zero_iff`
* `LanglandsStatement.StackLine.map_lineOperator_eq_zero_iff`
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne ClassicalLanglands MonoidalCategory

noncomputable section

namespace LanglandsStatement.StackLine

attribute [local instance] quasicategory_dgAlgebra SatakeTheory.additiveColours

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L}
  {Y Z : ClassicalPrestack k}

/-- The class of a line is zero as a morphism from the unit if and only if it is zero. -/
theorem lineArrow_eq_zero_iff (M : StackLine Y) :
    letI := RK1.preadditive_hoSheaves Y.deRham
    M.lineArrow c = 0 ↔ M.lineClass c = 0 := by
  let := RK1.preadditive_hoSheaves Y.deRham
  have h₀ : colourClass (isCoCartesianFamily_moduleFamilyProj k)
      (0 : unitSheaf Y.deRham ⟶ (hoPullback (toPoint Y.deRham)).obj L) = 0 := by
    have h := colourClass_add_additiveColours
      (0 : unitSheaf Y.deRham ⟶ (hoPullback (toPoint Y.deRham)).obj L) 0
    rw [add_zero, left_eq_add] at h
    exact h
  exact ⟨fun h => (colourClass_bijective _).1 (h.trans h₀.symm), fun h => (congrArg _ h).trans h₀⟩

/-- **Multiplication with the class of a line** becomes zero along a map if and only if
multiplication with the class of the inverse image is zero. -/
theorem map_lineOperator_eq_zero_iff (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (M : StackLine Z)
    (A : sheafColours Z.deRham) :
    (colourPullback (ClassicalPrestack.deRhamMap F)).map ((M.lineOperator c).app A) = 0 ↔
      (colourPullback (ClassicalPrestack.deRhamMap F)).obj A ◁ (M.pullback F).lineArrow c = 0 := by
  rw [lineOperator_pullback]
  exact (Preadditive.IsIso.comp_right_eq_zero _ _).trans
    (Preadditive.IsIso.comp_left_eq_zero (ρ_ _).inv _)

end LanglandsStatement.StackLine

end
