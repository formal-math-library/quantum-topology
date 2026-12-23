import Canon.Lemmas.MainEquivalence.HighestParts.DegreeTransformations
import Canon.MainEquivalence.ParabolicLevel

/-!
# Representatives of representations of one degree

Graded representations of the degree `w` are representations in one degree, and so are the maps
between them.

## Main results

* `MainEquivalence.exists_ofBounded_iso`
* `MainEquivalence.exists_ofBounded_map`
-/

universe u

open CategoryTheory HopfAlgebra FDComod

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Graded representations of the degree `w`** are representations in one degree. -/
theorem exists_ofBounded_iso {w : ℕ} {V : (levelRepresentations ψ).FullSubcategory}
    (hV : HasWeight (degreeCocharacter k H) w V.obj) :
    ∃ (p : (boundedRepresentations ψ).FullSubcategory) (_ : (ofBounded ψ).obj p ≅ V),
      Nonempty (⟨w⟩ ⟶ (representationDegree ψ).obj p) := by
  obtain ⟨U, i, r, hir, hri⟩ := exists_ofDegree_retract V.obj w
  have h : r ≫ i = 𝟙 _ := hom_ext (hri.trans (LinearMap.ext fun x =>
    (act_weightFunctional_eq _ V.obj (hV x) w).trans (if_pos rfl)))
  have hU := levelRepresentations_of_injective i (Function.LeftInverse.injective fun x =>
    LinearMap.congr_fun (congrArg Hom.toLinearMap hir) x) V.property
  exact ⟨⟨(⟨w⟩, U), hU⟩, ObjectProperty.isoMk _ ⟨i, r, hir, h⟩, ⟨𝟙 _⟩⟩

/-- **Maps of representations of one degree** are maps of representations. -/
theorem exists_ofBounded_map {p q : (boundedRepresentations ψ).FullSubcategory}
    (f : (ofBounded ψ).obj p ⟶ (ofBounded ψ).obj q)
    (e : (representationDegree ψ).obj p ⟶ (representationDegree ψ).obj q) :
    ∃ g, (ofBounded ψ).map g = f := by
  obtain rfl | h := eq_zero_or_exists_ofBounded_map ψ f
  · exact ⟨ObjectProperty.homMk (e, 0), ObjectProperty.hom_ext _ (hom_ext rfl)⟩
  · exact h

end MainEquivalence

end
