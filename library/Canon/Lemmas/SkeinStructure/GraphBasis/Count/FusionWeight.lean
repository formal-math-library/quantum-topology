/-
The invariant morphisms of multisets of members of a family as a weight that glues.
-/
import Canon.Lemmas.RibbonGraph.Eval.TensorList
import Canon.Lemmas.Semisimple.Fusion
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Data.Multiset.Basic

/-!
# The weight of a family of objects

In a braided linear monoidal category the dimension of the space of morphisms from the unit to the
product of a list of members of a family depends only on the multiset of the list.  When the
family satisfies the morphism formula and the duals of its members are members, this weight glues.

## Main definitions

* `SkeinStructure.GraphBasis.fusionWeight`: the weight.

## Main results

* `SkeinStructure.GraphBasis.fusionWeight_coe`: it is read on any list of the multiset.
* `SkeinStructure.GraphBasis.sum_fusionWeight_mul`: it glues.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Module

universe w v u

noncomputable section

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The products of two lists, as an object, is the product of their concatenation. -/
theorem nonempty_tensorList_append_iso : ∀ L L' : List C,
    Nonempty (tensorList (L ++ L') ≅ tensorList L ⊗ tensorList L') :=
  fun L L' => ⟨(RibbonGraphB.tensorListAppend L L').symm⟩

/-- In a braided category the products of permuted lists are isomorphic. -/
theorem nonempty_tensorList_iso_of_perm [BraidedCategory C] {L L' : List C} (h : L.Perm L') :
    Nonempty (tensorList L ≅ tensorList L') := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | cons x _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨tensorListCons x _ ≪≫ whiskerLeftIso x e ≪≫ (tensorListCons x _).symm⟩
  | swap x y L =>
    exact ⟨tensorListCons y _ ≪≫ whiskerLeftIso y (tensorListCons x L) ≪≫ (α_ y x _).symm ≪≫
      whiskerRightIso (β_ y x) _ ≪≫ α_ x y _ ≪≫ whiskerLeftIso x (tensorListCons y L).symm ≪≫
      (tensorListCons x _).symm⟩
  | trans _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] {ι : Type*} (V : ι → C)

/-- The dimension of the space of morphisms from the unit to a product of members of the family
with the given multiset of labels. -/
def fusionWeight (A : Multiset ι) : ℕ :=
  finrank k (𝟙_ C ⟶ tensorList (A.toList.map V))

variable {k V} [BraidedCategory C]

/-- The weight is read on any list with the multiset. -/
theorem fusionWeight_coe (l : List ι) :
    fusionWeight k V (l : Multiset ι) = finrank k (𝟙_ C ⟶ tensorList (l.map V)) := by
  obtain ⟨e⟩ := nonempty_tensorList_iso_of_perm
    ((Multiset.coe_eq_coe.1 (Multiset.coe_toList (l : Multiset ι))).map V)
  exact (Linear.homCongr k (Iso.refl _) e).finrank_eq

variable [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The weight glues.** -/
theorem sum_fusionWeight_mul [Fintype ι] {dual : ι → ι}
    (hH : ∀ A B : C, finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B))
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) (A B : Multiset ι) :
    ∑ j, fusionWeight k V (j ::ₘ A) * fusionWeight k V (dual j ::ₘ B) =
      fusionWeight k V (A + B) := by
  induction A using Quotient.inductionOn with | _ a
  induction B using Quotient.inductionOn with | _ b
  change ∑ j, fusionWeight k V (j ::ₘ (a : Multiset ι)) *
    fusionWeight k V (dual j ::ₘ (b : Multiset ι)) = fusionWeight k V ((a : Multiset ι) + b)
  rw [Multiset.coe_add, fusionWeight_coe, List.map_append]
  simp only [Multiset.cons_coe, fusionWeight_coe]
  let X := tensorList (a.map V)
  let Y := tensorList (b.map V)
  have h1 : ∀ Z : C, finrank k (Xᘁ ⊗ 𝟙_ C ⟶ Z) = finrank k (𝟙_ C ⟶ X ⊗ Z) := fun Z =>
    (Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) X Xᘁ Z).finrank_eq
  have h2 : ∀ j, finrank k (V j ⟶ Y) = finrank k (𝟙_ C ⟶ tensorList (V (dual j) :: b.map V)) :=
    fun j => by
    let _ := BraidedCategory.exactPairing_swap (V j) (V j)ᘁ
    obtain ⟨e⟩ := hdual j
    rw [(Linear.homCongr k (Iso.refl _) (tensorListCons (V (dual j)) _ ≪≫
      whiskerRightIso e.symm Y)).finrank_eq,
      ← (Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) (V j)ᘁ (V j) Y).finrank_eq,
      ← (Linear.homCongr k (ρ_ (V j)).symm (Iso.refl Y)).finrank_eq]
  rw [(Linear.homCongr k (Iso.refl _) (nonempty_tensorList_append_iso _ _).some).finrank_eq,
    ← h1 Y, hH]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1, h2, (Linear.homCongr k (Iso.refl _) (β_ X (V j) ≪≫
    (tensorListCons (V j) _).symm)).finrank_eq]
  rfl

end SkeinStructure.GraphBasis

end
