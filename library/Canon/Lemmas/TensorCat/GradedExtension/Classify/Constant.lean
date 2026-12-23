/-
Data constant at the base vertex, and the ends of data on a cylinder.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Based
import Mathlib.CategoryTheory.Products.Basic

/-!
# Constant data

Data are constant when every category is `C`, every composite the unit one and every
associativity isomorphism the associator of `C`: the data of the constant map at the base vertex.
A based homotopy of maps out of the nerve of `J` is data on `J × Fin 2` constant on the line over
the base object, and then its two ends are based.

* `TensorCat.BimodClass.NerveData.IsConstant`: constant data.
* `TensorCat.BimodClass.NerveData.isBasedAt_sectL`: the ends of a based cylinder are based.
-/

noncomputable section

namespace TensorCat

open CategoryTheory

universe w v' u'

namespace BimodClass.NerveData

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- The data of the constant map at the base vertex, up to equality of each of its values. -/
structure IsConstant {I : Type*} [Category I] (D : (brauerPicardClass k C).NerveData I) :
    Prop where
  /-- Every category is `C`. -/
  obj_eq {a b : I} (f : a ⟶ b) : D.obj f = (brauerPicardClass k C).unit
  /-- Every composite is the unit one. -/
  comp_heq {a b c : I} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    HEq (D.comp p) (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
  /-- Every associativity isomorphism is the associator of `C`. -/
  assoc_heq {a b c d : I} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
    {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m) :
    HEq (D.assoc p q p' q') (BimodClass.leftUnitAssocIso (FinBimodCat.regular C))

variable {J : Type u'} [Category.{v'} J] {D : (brauerPicardClass k C).NerveData (J × Fin 2)}
  {j : J}

/-- The ends of data constant on the line over `j` are based at `j`. -/
theorem isBasedAt_sectL (h : (D.comap (Prod.sectR j (Fin 2))).IsConstant) (i : Fin 2) :
    (D.comap (Prod.sectL J i)).IsBasedAt j :=
  isBasedAt_of (h.obj_eq (𝟙 i)) (h.comp_heq (Category.id_comp (𝟙 i)))
    (h.assoc_heq (Category.id_comp (𝟙 i)) (Category.id_comp (𝟙 i)) (Category.id_comp (𝟙 i))
      (Category.id_comp (𝟙 i)))

end BimodClass.NerveData

end TensorCat

end
