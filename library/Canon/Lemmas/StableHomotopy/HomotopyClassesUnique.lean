/-
The groups of homotopy classes of maps of spectra are determined by composition.
-/
import Canon.AlgebraicTopology.StableHomotopy.Additive

/-!
# The groups of homotopy classes of maps of spectra

The sum of two homotopy classes of maps of spectra is defined by the concatenation of loops. It is
the only choice: composition in the homotopy category of spectra determines the groups `[X, Y]`.

* `SequentialSpectrum.comp_add_iff_eq_homotopyClassesAddCommGroup`
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- **Composition determines the groups `[X, Y]`.** Let `G` make every set `[X, Y]` of homotopy
classes of maps of spectra an abelian group. Composition is additive in both variables for `G` if
and only if the sum of `G` is the concatenation of loops. -/
theorem comp_add_iff_eq_homotopyClassesAddCommGroup
    [G : ∀ A B : HomotopyCategory.{u}, AddCommGroup (A ⟶ B)] :
    (∀ (A B C : HomotopyCategory.{u}) (f f' : A ⟶ B) (g g' : B ⟶ C),
      (f + f') ≫ g = f ≫ g + f' ≫ g ∧ f ≫ (g + g') = f ≫ g + f ≫ g') ↔
      ∀ A B, G A B = homotopyClassesAddCommGroup A B := by
  constructor
  · intro h A B
    have e := preadditive_eq_hoPreadditive
      ⟨G, fun A B C f f' g => (h A B C f f' g g).1, fun A B C f g g' => (h A B C f f g g').2⟩
    exact congrArg (fun P : Preadditive HomotopyCategory.{u} => P.homGroup A B) e
  · intro h A B C f f' g g'
    obtain rfl : G = homotopyClassesAddCommGroup := funext₂ h
    exact ⟨hoPreadditive.add_comp A B C f f' g, hoPreadditive.comp_add A B C f g g'⟩

end SequentialSpectrum
