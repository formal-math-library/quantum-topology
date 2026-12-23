/-
Based data in the Picard 2-group and data constant at its base vertex.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.NerveData
import Canon.Published5.PicardTwoGroup
import Mathlib.CategoryTheory.Products.Basic

/-!
# Based data of the Picard 2-group

Data are constant when every module category is `C`, every product is `C ⊠_C C = C` and every
associativity isomorphism is the associator; based data are constant on the line over the base
object.

* `TensorCat.BimodClass.NerveData.IsTrivial`: constant data, with `IsTrivial.simplex_eq`.
* `TensorCat.BimodClass.NerveData.IsPicardBased`: based data, with `isPicardBased_of`.
-/

noncomputable section

namespace TensorCat.BimodClass.NerveData

open CategoryTheory Opposite Simplicial Published5

universe w v' u'

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- The data of the constant map at the base vertex, up to equality of each of its values. -/
structure IsTrivial {I : Type u'} [Category.{v'} I] (D : (picardTwoGroup k C).NerveData I) :
    Prop where
  /-- Every module category is `C`. -/
  obj_eq {a b : I} (f : a ⟶ b) : D.obj f = (picardTwoGroup k C).unit
  /-- Every product is the product of `C` with itself. -/
  comp_heq {a b c : I} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    HEq (D.comp p) (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C))
  /-- Every associativity isomorphism is the associator. -/
  assoc_heq {a b c d : I} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
    {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m) :
    HEq (D.assoc p q p' q') (SemisimpleModuleCat.selfAssocIso C)

/-- The simplices of constant data are degenerate at the base vertex. -/
theorem IsTrivial.simplex_eq {I : Type u'} [Category.{v'} I]
    {D : (picardTwoGroup k C).NerveData I} (h : D.IsTrivial) {n : ℕ} (σ : ComposableArrows I n)
    (u : Fin (n + 1) →o Fin 1) :
    D.simplex σ = (picardPoint C).pullback _ u :=
  Simplex.ext' (fun _ _ _ => h.obj_eq _) (fun _ _ => h.comp_heq _) fun _ _ _ => h.assoc_heq _ _ _ _

variable {J : Type u'} [Category.{v'} J]

/-- The simplex of the data on the object is the base vertex. -/
def IsPicardBased (D : (picardTwoGroup k C).NerveData J) (j : J) : Prop :=
  D.simplex (ComposableArrows.mk₀ j) = picardPoint C

variable {D : (picardTwoGroup k C).NerveData J} {j : J}

theorem IsPicardBased.obj_id (h : D.IsPicardBased j) :
    D.obj (𝟙 j) = (picardTwoGroup k C).unit :=
  congrArg (fun x => x.edge 0 0 le_rfl) h

theorem IsPicardBased.comp_id (h : D.IsPicardBased j) : HEq (D.comp (Category.id_comp (𝟙 j)))
    (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)) :=
  congr_arg_heq (fun x => x.triangle (i := 0) (j := 0) (l := 0) le_rfl le_rfl) h

theorem IsPicardBased.assoc_id (h : D.IsPicardBased j) :
    HEq (D.assoc (Category.id_comp (𝟙 j)) (Category.id_comp (𝟙 j)) (Category.id_comp (𝟙 j))
      (Category.id_comp (𝟙 j))) (SemisimpleModuleCat.selfAssocIso C) :=
  congr_arg_heq (fun x => x.tetrahedron (i := 0) (j := 0) (l := 0) (m := 0) le_rfl le_rfl le_rfl) h

theorem isPicardBased_of (h₁ : D.obj (𝟙 j) = (picardTwoGroup k C).unit)
    (h₂ : HEq (D.comp (Category.id_comp (𝟙 j)))
      (SemisimpleModuleCat.selfComposite (SemisimpleModuleCat.self C)))
    (h₃ : HEq (D.assoc (Category.id_comp (𝟙 j)) (Category.id_comp (𝟙 j)) (Category.id_comp (𝟙 j))
      (Category.id_comp (𝟙 j))) (SemisimpleModuleCat.selfAssocIso C)) :
    D.IsPicardBased j :=
  Simplex.ext' (fun _ _ _ => h₁) (fun _ _ => h₂) fun _ _ _ => h₃

end TensorCat.BimodClass.NerveData

end
