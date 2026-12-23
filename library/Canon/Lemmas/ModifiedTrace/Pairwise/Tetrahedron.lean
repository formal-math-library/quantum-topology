/-
The value of the tetrahedral composite at different edges.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentVertex
import Canon.Lemmas.TensorCat.Ambidexterity.TetrahedralComposite

/-!
# The tetrahedral composite cut at different edges

For a trivalent-ambidextrous pair `(A, d)` with the colours in `A` and any two-sided duals
compatible with the pivotal structure the composite `PivotalCategoryB.tetraComp f₁ f₂ f₃ f₄`,
weighted by `d`, is the same as the composite cut at the edge `l` (the move of order three) and as
the composite cut at the edge `j` (the move of order two).
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherTheory

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing

variable (h : IsTrivalentAmbidextrous k A d) {i j e l m n : C} (f₁ : m ⟶ e ⊗ l) (f₂ : e ⟶ i ⊗ j)
  (f₃ : j ⊗ l ⟶ n) (f₄ : i ⊗ n ⟶ m)

include h

/-- The move of order three: cutting at `l` instead of `m`. -/
theorem IsTrivalentAmbidextrous.tetraComp_rotate (e' j' : C) [ExactPairing e e']
    [ExactPairing e' e] [ExactPairing j' j] (he' : Pivotal.MatesAgree e e' e (eᘁ : C) (𝟙 e))
    (hm : A m) (he : A e) (hl : A l) :
    d m * endScalar k (tetraComp f₁ f₂ f₃ f₄) =
      d l * endScalar k (tetraComp (tensorLeftHomEquiv l j' j n f₃)
        (tensorLeftHomEquiv j' e' e i ((tensorRightHomEquiv e j' j i).symm f₂)) f₄
        ((tensorLeftHomEquiv m e e' l).symm f₁)) := by
  rw [tetraComp, ← Category.assoc (α_ i j l).hom, ← Category.assoc (f₂ ▷ l),
    h.mul_endScalar_bendLeft he hl hm _ f₁ e' he', tensorLeftHomEquiv_naturality,
    Pivotal.raiseLeft_zigzag e' j']
  simp [tetraComp]

/-- The move of order two: cutting at `j` instead of `m`. -/
theorem IsTrivalentAmbidextrous.tetraComp_flip (i' l' : C) [ExactPairing i i']
    [ExactPairing i' i] [ExactPairing l l'] [ExactPairing l' l]
    (hi' : Pivotal.MatesAgree i i' i (iᘁ : C) (𝟙 i))
    (hl' : Pivotal.MatesAgree l l' l (lᘁ : C) (𝟙 l))
    (hm : A m) (he : A e) (hl : A l) (hi : A i) (hj : A j) :
    d m * endScalar k (tetraComp f₁ f₂ f₃ f₄) =
      d j * endScalar k (tetraComp (tensorRightHomEquiv j l l' n f₃)
        (tensorLeftHomEquiv n i' i m f₄) ((tensorRightHomEquiv m l' l e).symm f₁)
        ((tensorLeftHomEquiv e i i' j).symm f₂)) := by
  rw [tetraComp, ← Category.assoc (α_ i j l).hom, ← Category.assoc (f₂ ▷ l),
    h.mul_endScalar_bendRight he hl hm _ f₁ l' hl', tensorRightHomEquiv_naturality,
    Pivotal.raiseRight_zigzag]
  simp only [Category.assoc]
  rw [h.mul_endScalar_bendLeft hi hj he _ f₂ i' hi', Pivotal.raiseLeft_slide i']
  simp [tetraComp]

end FurtherTheory
