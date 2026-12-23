import Canon.Lemmas.MainEquivalence.Irregular.KilledComplexes
import Canon.Lemmas.MainEquivalence.TStructure.Collapse

/-!
# Functors on complexes that see each homology object in one degree only

Let an exact functor between derived categories be bounded, and let its values on the homology
objects of a complex have homology in one degree `e` only. Then the homology of its value on the
complex is that of these values, in degrees moved by `e`.

## Main result

* `DerivedCategory.nonempty_homology_obj_iso_of_isZero`
-/

noncomputable section

open CategoryTheory Limits Triangulated

namespace DerivedCategory

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (T : DerivedCategory A ⥤ DerivedCategory B) [T.CommShift ℤ]

/-- The homology of values on translates. -/
theorem nonempty_homology_obj_shift_iso (X : DerivedCategory A) {s i j : ℤ} (h : s + i = j) :
    Nonempty ((homologyFunctor B i).obj (T.obj (X⟦s⟧)) ≅ (homologyFunctor B j).obj (T.obj X)) :=
  ⟨(homologyFunctor B i).mapIso ((T.commShiftIso s).app X) ≪≫
    ((homologyFunctor B 0).shiftIso s i j h).app _⟩

/-- **Functors that see each homology object in one degree only**: the homology of the value on a
complex is that of the values on its homology objects. -/
theorem nonempty_homology_obj_iso_of_isZero [T.IsTriangulated] {N : ℤ}
    (hle : ∀ X : DerivedCategory A, X.IsLE (-N) → IsZero ((homologyFunctor B 0).obj (T.obj X)))
    (hge : ∀ X : DerivedCategory A, X.IsGE N → IsZero ((homologyFunctor B 0).obj (T.obj X)))
    {X : DerivedCategory A} {e : ℤ} (h : ∀ j i : ℤ, i ≠ e → IsZero ((homologyFunctor B i).obj
      (T.obj ((singleFunctor A 0).obj ((homologyFunctor A j).obj X))))) {i j : ℤ}
    (hij : j + e = i) : Nonempty ((homologyFunctor B i).obj (T.obj X) ≅ (homologyFunctor B e).obj
      (T.obj ((singleFunctor A 0).obj ((homologyFunctor A j).obj X)))) := by
  have key (j i : ℤ) : Nonempty ((homologyFunctor B 0).obj
      (T.obj (((TStructure.t.truncGELE j j).obj X)⟦j + i⟧)) ≅ (homologyFunctor B i).obj
        (T.obj ((singleFunctor A 0).obj ((homologyFunctor A j).obj X)))) := by
    obtain ⟨a⟩ := nonempty_truncGELE_iso X j
    obtain ⟨b⟩ := nonempty_homology_obj_shift_iso T
      ((singleFunctor A 0).obj ((homologyFunctor A j).obj X)) (add_zero i)
    exact ⟨(homologyFunctor B 0).mapIso (T.mapIso ((shiftFunctorAdd' _ j i (j + i) rfl).app _ ≪≫
      (shiftFunctor _ i).mapIso ((shiftFunctor _ j).mapIso a ≪≫
        ((singleFunctors A).shiftIso j 0 j (add_zero j)).app _))) ≪≫ b⟩
  obtain ⟨a⟩ := SatakeTheory.MainEquivalence.nonempty_iso_obj_truncGELE TStructure.t
    (A := T ⋙ homologyFunctor B 0) hle hge (fun j i hi => (h j i hi).of_iso (key j i).some) j
  obtain ⟨b⟩ := nonempty_homology_obj_shift_iso T X ((add_zero (j + e)).trans hij)
  exact ⟨b.symm ≪≫ a ≪≫ (key j e).some⟩

end DerivedCategory

end
