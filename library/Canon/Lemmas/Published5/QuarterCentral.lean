/-
The vector spaces graded by `ℤ/4` as a central extension.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.QuarterTwist
import Canon.Lemmas.Published5.BraidedCentral
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided

/-!
# An extension with a central structure

The complex vector spaces graded by `ℤ/4` extend those graded by `ℤ/2`. With the braidings that
exchange the tensor factors the embedding is braided, so it has a central structure.

* `Published5.QuarterCentral.centralStructure`: this central structure.
-/

noncomputable section

namespace Published5.QuarterCentral

open CategoryTheory MonoidalCategory TensorCat groupCohomology FurtherTheory.QuarterTwist

open SignTwistExample (Z2)

/-- The braiding of the vector spaces graded by `ℤ/2` that exchanges the tensor factors. -/
@[instance_reducible]
def braidedBase : BraidedCategory base.carrier :=
  VecG.braidedOfScalars (ω := (1 : mulCocycles₃ Z2 ℂˣ)) 1 isAbelianMulCocycle₃_one

/-- The braiding of the vector spaces graded by `ℤ/4` that exchanges the tensor factors. -/
@[instance_reducible]
def braidedTotal : BraidedCategory extension.total.carrier :=
  VecG.braidedOfScalars (ω := (1 : mulCocycles₃ Z4 ℂˣ)) 1 isAbelianMulCocycle₃_one

attribute [local instance] braidedBase braidedTotal

/-- The even elements of `ℤ/4`, with the trivial cocycles. -/
def evenHom : VecG.AbelianCocycleHom (1 : mulAbelianCocycles₃ Z2 ℂˣ)
    (1 : mulAbelianCocycles₃ Z4 ℂˣ) :=
  { double with
    map_cocycle := fun _ _ _ => rfl
    map_braid := fun _ _ => rfl }

/-- The embedding is braided. -/
@[instance_reducible]
def braidedIncl : extension.incl.Braided where
  toMonoidal := inferInstance
  braided X Y := by
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans
      ((VecG.push_braided evenHom X Y).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))

/-- The central structure of the embedding. -/
def centralStructure : CentralStructure extension.incl :=
  letI := braidedIncl
  CentralStructure.ofBraided extension.incl

end Published5.QuarterCentral

end
