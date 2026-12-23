/-
Gluing data as data on the one-object groupoid with values in the Picard 2-group.
-/
import Canon.Lemmas.TensorCat.GCentre.Modular
import Canon.Lemmas.TensorCat.GradedExtension.Classify.NerveData
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.PicardClosed
import Canon.Lemmas.TensorCat.Picard.InvertibleModuleBimodule
import Canon.Published5.PicardTwoGroup
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.SwapAssociator
import Mathlib.CategoryTheory.SingleObj

/-!
# Gluing data and maps of classifying simplicial sets

The Picard 2-group multiplies module categories through the braiding and extensions through the
reversed braiding. Since this only exchanges the factors, gluing data indexed by `G` are the same
as nerve data of the Picard 2-group on the one-object groupoid of `G`, in which `f ≫ g = g * f`,
hence give and come from simplicial maps from its nerve to `Published5.picardNerve`.

* `TensorCat.SemisimpleModuleCat.IsInvertible.reverse`, `IsInvertible.of_reverse`: invertibility
  does not depend on the choice between the braiding and its reverse.
* `TensorCat.ModuleGluingData.toNerveData`, `ModuleGluingData.ofNerveData`: the correspondence.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory SemisimpleModuleCat Published5 FurtherTheory.PicardClosure

open scoped MonoidalLeftAction MonoidalRightAction

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

namespace SemisimpleModuleCat

variable {M : SemisimpleModuleCat k C}

/-- An invertible module category is invertible for the reversed braiding. -/
theorem IsInvertible.reverse (hC : HasTrivialMugerCenter C.carrier) (h : M.IsInvertible) :
    @IsInvertible k _ C (reverseBraiding C.carrier) _ M := by
  obtain ⟨N, -, ⟨c⟩⟩ := h.exists_inverse hC
  exact ⟨N, ⟨⟨swapComposite c.1, isModuleComposite_swapComposite c.2⟩⟩⟩

/-- A module category invertible for the reversed braiding is invertible. -/
theorem IsInvertible.of_reverse (hC : HasTrivialMugerCenter C.carrier)
    (h : @IsInvertible k _ C (reverseBraiding C.carrier) _ M) : M.IsInvertible :=
  @IsInvertible.reverse k _ _ _ C (reverseBraiding C.carrier) _ M
    (hasTrivialMugerCenter_reverseBraiding hC) h

end SemisimpleModuleCat

variable {G : Type t} [Group G]

namespace ModuleGluingData

/-- The gluing data of nerve data on the one-object groupoid: the factors are exchanged. -/
def ofNerveData (D : (picardTwoGroup k C).NerveData (SingleObj G)) : ModuleGluingData C G where
  module g := (D.obj (a := SingleObj.star G) (b := SingleObj.star G) g).1
  isInvertible g := isInvertible_reverse_iff_of_fusion.2
    (D.obj (a := SingleObj.star G) (b := SingleObj.star G) g).2
  product {g h f} e := swapComposite
    (D.comp (a := SingleObj.star G) (b := SingleObj.star G) (c := SingleObj.star G)
      (f := h) (g := g) (h := f) e)
  product_isModuleComposite _ := isModuleComposite_swapComposite (D.isComposite _)
  assoc {g h l gh hl m} p q p' q' := swapAssocIso
    (D.assoc (a := SingleObj.star G) (b := SingleObj.star G) (c := SingleObj.star G)
      (d := SingleObj.star G) (f := l) (g := h) (l := g) (fg := hl) (gl := gh) (m := m)
      q p q' p')
  pentagon _ _ _ _ _ _ _ _ _ _ a b c d :=
    swap_pentagon _ _ _ _ _ (D.pentagon _ _ _ _ _ _ _ _ _ _) a b c d

/-- The nerve data of gluing data: the factors are exchanged. -/
def toNerveData (D : ModuleGluingData C G) : (picardTwoGroup k C).NerveData (SingleObj G) where
  obj f := ⟨D.module f, isInvertible_reverse_iff_of_fusion.1 (D.isInvertible f)⟩
  comp p := @swapComposite k _ C (reverseBraiding C.carrier) _ _ _ (D.product p)
  isComposite p := @isModuleComposite_swapComposite k _ C (reverseBraiding C.carrier) _ _ _ _
    (D.product_isModuleComposite p)
  assoc p q p' q' := @swapAssocIso k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _
    (D.assoc q p q' p')
  pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₀ x y z u :=
    @swap_pentagon k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (D.pentagon p₃ p₂ p₁ p₇ p₆ p₅ p₄ p₀ p₉ p₈) x y z u

end ModuleGluingData

end TensorCat

end
