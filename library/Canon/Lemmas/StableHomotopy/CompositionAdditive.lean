import Canon.AlgebraicTopology.StableHomotopy.Additive

/-!
# Composition determines the abelian groups of homotopy classes

* `SequentialSpectrum.eq_homotopyClassesAddCommGroup_iff`: the abelian groups of homotopy classes of
  maps of spectra are the only ones for which composition is additive in both variables.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- **The abelian groups of homotopy classes of maps of spectra**
(`SequentialSpectrum.homotopyClassesAddCommGroup`) are the only abelian groups on the sets of
morphisms of the homotopy category of spectra for which composition is additive in both
variables. -/
theorem eq_homotopyClassesAddCommGroup_iff
    (G : ∀ A B : HomotopyCategory.{u}, AddCommGroup (A ⟶ B)) :
    G = homotopyClassesAddCommGroup ↔
      (∀ {A B C : HomotopyCategory.{u}} (f f' : A ⟶ B) (g : B ⟶ C),
        (G A B).add f f' ≫ g = (G A C).add (f ≫ g) (f' ≫ g)) ∧
      ∀ {A B C : HomotopyCategory.{u}} (f : A ⟶ B) (g g' : B ⟶ C),
        f ≫ (G B C).add g g' = (G A C).add (f ≫ g) (f ≫ g') := by
  constructor
  · rintro rfl
    exact ⟨hoPreadditive.add_comp _ _ _, hoPreadditive.comp_add _ _ _⟩
  · rintro ⟨h, h'⟩
    let P : Preadditive HomotopyCategory.{u} :=
      { homGroup := G, add_comp := fun _ _ _ => h, comp_add := fun _ _ _ => h' }
    exact congrArg (fun Q : Preadditive HomotopyCategory.{u} => Q.homGroup)
      (preadditive_eq_hoPreadditive P)

end SequentialSpectrum
