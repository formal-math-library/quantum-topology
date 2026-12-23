/-
The evaluation functor of Reshetikhin and Turaev on the centred objects of the category of
ribbon diagrams over the square is full (Cooke, Excision of skein categories and factorisation
homology, Proposition 1.8; Turaev, Theorem I.2.5).
-/
import Canon.Lemmas.RibbonGraph.Eval.Monoidal
import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.Lemmas.TensorCat.FullOfUnit
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# The evaluation functor is full

Every morphism of `V` from the unit object to the evaluation of a centred object is the value
of a diagram without points on the bottom face. The centred objects of the category of ribbon
diagrams over the square have duals, the objects with the opposite directions, and the
evaluation functor is monoidal. Hence the evaluation functor on the centred objects is full: a
morphism `f` between the evaluations of `A` and `B` is the value of a diagram for the morphism
from the unit object that corresponds to `f`, followed by the cup of `A`.

## Main results

* `RibbonGraphB.RibbonCat.centredDual`, `RibbonGraphB.RibbonCat.exists_exactPairing_centred`:
  the centred objects have duals.
* `RibbonGraphB.IsCentredEvaluation.functor_full`: the evaluation functor is full.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace RibbonGraphB

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory

section Dual

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The dual of a centred object of the category of ribbon diagrams over the square, as a
centred object: the object with the same points and the opposite directions. -/
def RibbonCat.centredDual (A : (RibbonCat.centred k C).FullSubcategory) :
    (RibbonCat.centred k C).FullSubcategory :=
  ⟨Boundary.dual A.obj, Boundary.IsCentred.dual A.property⟩

/-- The cap and the cup of a centred object pair it with its dual, in the category of ribbon
diagrams over the square. -/
@[instance_reducible]
noncomputable def RibbonCat.exactPairingCentredDual
    (A : (RibbonCat.centred k C).FullSubcategory) :
    ExactPairing ((RibbonCat.centred k C).ι.obj A)
      ((RibbonCat.centred k C).ι.obj (RibbonCat.centredDual k C A)) :=
  ((RibbonCat.rightRigidCategory k C).rightDual A.obj).exact

/-- **The centred objects have duals**: every object of the full subcategory of centred objects
of the category of ribbon diagrams over the square has a right dual there, the object with the
opposite directions. -/
theorem RibbonCat.exists_exactPairing_centred
    (A : (RibbonCat.centred k C).FullSubcategory) :
    ∃ A' : (RibbonCat.centred k C).FullSubcategory, Nonempty (ExactPairing A A') :=
  letI := RibbonCat.exactPairingCentredDual k C A
  ⟨RibbonCat.centredDual k C A,
    ⟨ExactPairing.ofFullyFaithful (RibbonCat.centred k C).ι A (RibbonCat.centredDual k C A)⟩⟩

end Dual

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [RightRigidCategory V]

open Boundary

namespace IsCentredEvaluation

variable {θ : 𝟭 V ≅ 𝟭 V}
  {ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B →
    (A.evalObj ⟶ B.evalObj)}
  (hev : IsCentredEvaluation θ ev) (k : Type w) [CommRing k] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]

include hev

attribute [local instance] functorMonoidal

/-- **The evaluation functor is full.** Every morphism of `V` from the unit object to the
evaluation of a centred object is the value of a diagram, the centred objects have duals, and
the evaluation functor is monoidal. -/
theorem functor_full : (hev.functor k).Full := by
  refine TensorCat.full_of_full_unit (hev.functor k)
    (RibbonCat.exists_exactPairing_centred k V) fun B g => ?_
  obtain ⟨D, hD⟩ := hev.coupon B.property g
  exact ⟨ObjectProperty.homMk (D.hom k), (hev.evalHom_toHom k _ _ D).trans hD⟩

end IsCentredEvaluation

end RibbonGraphB
