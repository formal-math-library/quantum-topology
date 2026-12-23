/-
The classifying space of the Picard 2-group of a braided fusion category.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.ClassesComparison
import Canon.Lemmas.TensorCat.Picard.Nerve.Homotopy
import Canon.Lemmas.TensorCat.Picard.Nerve.Kan
import Canon.Lemmas.TensorCat.Picard.UnitModuleAutomorphisms

/-!
# The homotopy type of the classifying space of the Picard 2-group

Let `C` be a braided fusion category, degenerate or not. Its Picard 2-group is presented by the
Picard categorical group, so its nerve is a connected Kan complex with the following homotopy
groups.

* `Published5.kanComplex_picardNerve`, `Published5.pathConnectedSpace_picardNerve`.
* `Published5.nonempty_pi_one_picardNerve_mulEquiv`: `π₁` is the Picard group.
* `Published5.nonempty_pi_two_picardNerve_mulEquiv`: `π₂` is the group of invertible objects of `C`.
* `Published5.nonempty_pi_three_picardNerve_mulEquiv`,
  `Published5.subsingleton_pi_picardNerve_of_four_le`: `π₃` is the group of units of the field and
  the higher groups vanish.
-/

noncomputable section

namespace Published5

open TensorCat CategoryTheory MonoidalCategory FurtherTheory

open scoped Topology

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] (C : FinTensorCat.{w, w, w + 1} k)
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- **The nerve of the Picard 2-group is a Kan complex.** -/
theorem kanComplex_picardNerve : SSet.KanComplex (picardNerve C) :=
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  BimodClass.kanComplex_sSet (picardGroupoidPresentation (C := C))

/-- **The classifying space of the Picard 2-group is path connected.** -/
theorem pathConnectedSpace_picardNerve : PathConnectedSpace (SSet.toTop.obj (picardNerve C)) := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  exact SSet.pathConnectedSpace_toTop (v := picardPoint C)
    (BimodClass.exists_δ_eq picardGroupoidPresentation (picardPoint C))

attribute [local instance] PicardClasses.group in
/-- **The fundamental group is the Picard group.** -/
theorem nonempty_pi_one_picardNerve_mulEquiv :
    Nonempty (π_ 1 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
      PicardClasses k C) := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  have : SSet.KanComplex (picardTwoGroup k C).sSet := kanComplex_picardNerve C
  obtain ⟨φ, hφ⟩ := BimodClass.exists_pi_one_equiv (picardPoint C) picardGroupoidPresentation
  obtain ⟨ψ, -⟩ := exists_mulEquiv_picardGroup (k := k) (C := C)
  exact ⟨(ψ.trans (MulEquiv.mk φ hφ)).symm⟩

/-- **The second homotopy group is the group of invertible objects of `C`.** -/
theorem nonempty_pi_two_picardNerve_mulEquiv :
    Nonempty (π_ 2 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
      InvertibleClasses C.carrier) := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  have : SSet.KanComplex (picardTwoGroup k C).sSet := kanComplex_picardNerve C
  obtain ⟨e⟩ := BimodClass.nonempty_pi_two_mulEquiv (picardPoint C) picardGroupoidPresentation
  obtain ⟨e'⟩ := UnitModule.nonempty_aut_unit_mulEquiv (k := k) (C := C)
  exact ⟨e.trans e'⟩

/-- **The third homotopy group is the group of units of the field.** -/
theorem nonempty_pi_three_picardNerve_mulEquiv :
    Nonempty (π_ 3 (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C)) ≃*
      kˣ) :=
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  have : SSet.KanComplex (picardTwoGroup k C).sSet := kanComplex_picardNerve C
  BimodClass.nonempty_pi_three_mulEquiv (picardPoint C)

/-- **The higher homotopy groups are trivial.** -/
theorem subsingleton_pi_picardNerve_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    Subsingleton
      (π_ n (SSet.toTop.obj (picardNerve C)) (SSet.realizationPoint (picardPoint C))) :=
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  have : SSet.KanComplex (picardTwoGroup k C).sSet := kanComplex_picardNerve C
  BimodClass.subsingleton_pi_of_four_le (picardPoint C) hn

end Published5

end
