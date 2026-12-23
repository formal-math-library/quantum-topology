/-
The choice of the label isomorphisms in Turaev's construction of a modular functor.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The isomorphisms of the labels in Turaev's construction

An isomorphism from a scalar-simple colour is fixed up to a non-zero scalar, so two families of
label isomorphisms differ by one scalar for each label.

## Main result

* `QuantisationTheory.SkeinFunctor.exists_smul_eq_of_isSimpleObject`: label isomorphisms.
-/

open CategoryTheory

universe u

namespace QuantisationTheory.SkeinFunctor

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C]

/-- **An isomorphism from a scalar-simple colour is unique up to a non-zero scalar.** -/
theorem exists_smul_eq_of_isSimpleObject {X Y : C} (hX : IsSimpleObject ℂ X) (f g : X ≅ Y) :
    ∃ a : ℂ, a ≠ 0 ∧ g.hom = a • f.hom := by
  obtain ⟨a, ha⟩ := hX.2 (g.hom ≫ f.inv)
  rw [Algebra.algebraMap_eq_smul_one, End.one_def] at ha
  have ha' : (a • 𝟙 X : X ⟶ X) = g.hom ≫ f.inv := ha
  have hg : g.hom = a • f.hom := by
    have h := congrArg (· ≫ f.hom) ha'
    simp only [Linear.smul_comp, Category.id_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] at h
    exact h.symm
  refine ⟨a, fun h0 => ?_, hg⟩
  have h1 : 𝟙 X = (0 : X ⟶ X) := by rw [← g.hom_inv_id, hg, h0, zero_smul, Limits.zero_comp]
  exact (zero_ne_one (α := ℂ)) (hX.1 (by
    rw [map_zero, map_one, End.one_def]
    exact h1.symm))

end QuantisationTheory.SkeinFunctor
