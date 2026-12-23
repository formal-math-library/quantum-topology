/-
The pointed category: scalars of a change of orientation and first sides.
-/
import Canon.Lemmas.StringNet.PointedSkelTurn
import Canon.Lemmas.StringNet.SpaceIndependent

/-!
# Another orientation and other first sides in the pointed category of a group

When all pivotal isomorphisms of the pointed category have scalar `1`, writing a coloured graph
with another orientation of the edges and other first sides of the faces changes neither the
product of the scalars nor the label of the strand that leaves a face across a given dart.

## Main results

* `StringNet.pointedCoeff_reorientRebase_mk`: the coefficients of a graph written anew.
* `StringNet.leg_reverseColour_as`: the labels of its legs.
-/

universe w u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Change

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F : Type t} [Fintype D] [Fintype F] {M : CombinatorialMapB D V E F}
  {o o₁ : Orientation M} {base base₁ : F → D}

omit [Fintype F] [PivotalCategoryB (PointedSkel k A)] in
/-- The leg across a dart keeps its label for another orientation. -/
theorem leg_reverseColour_as (X : E → PointedSkel k A) (y : D) :
    (leg M o₁ (reverseColour M o o₁ X) y).as = (leg M o X y).as :=
  signed_cond_as _ _ _ (beq_eq_agree M o o₁ y) _

/-- The coefficients of a graph read with another orientation and other first sides: the same
product of scalars at the reversed labelling. -/
theorem pointedCoeff_reorientRebase_mk
    (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)
    (hF : ∀ f, M.face (base f) = M.face (base₁ f)) (hbase₁ : ∀ f, M.face (base₁ f) = f)
    (X : E → PointedSkel k A) (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedCoeff k M o₁ base₁ hbase₁ (reorientRebase k o o₁ hF (mk k M o base X ψ)) =
      Finsupp.single (fun e => (reverseColour M o o₁ X e).as) (∏ f, (ψ f).1) := by
  rw [reorientRebase, LinearEquiv.trans_apply, reorient_mk]
  refine (congrArg (pointedCoeff k M o₁ base₁ hbase₁) (rebaseHom_mk k o₁ hF _ _)).trans ?_
  rw [pointedCoeff_mk]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  refine (turnList_val hp _ _ _ _ _ _).trans ?_
  rw [PointedSkel.comp_val, listMap_val, List.prod_eq_one ?_, mul_one]
  intro a ha
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
  exact reverseLeg_hom_val hp _ _ _ _ _

end Change

end StringNet
