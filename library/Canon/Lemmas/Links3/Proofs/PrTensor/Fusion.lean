import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Subcategory
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.Fusion

/-!
# Multifusion categories and the cells of `BrFus`

The proofs on braided fusion categories say that a linear monoidal category is the ind-completion
of a multifusion category through its simple objects
(`BraidedDualizability.BrTensModel.Cut.IsMultifusion`), and keep the braided fusion categories,
multifusion algebras, finite semisimple bimodules and compact-preserving functors as the collection
`Canon.BraidedMoritaCells.braidedFusion` of cells. The official notions are
`PrTensor.IsPrMultifusion` and `PrTensor.SubBrTens.IsBrFus`.

## Main results

* `Published3.Links.PresentableFusion.isMultifusion_iff`: the two notions of a multifusion category
  agree for every linear monoidal category.
* `Published3.Links.PresentableFusion.isBrFus_iff`: over a field of characteristic zero a
  sub-4-category of `BrTens` is `BrFus` exactly when its cells are those of the collection.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability
open Canon.Bridge.PrTensorCells

universe u

namespace Published3.Links.PresentableFusion

variable {k : Type u} [Field k]

/-- **Multifusion categories.** A linear monoidal category is the ind-completion of a multifusion
category, in the sense of its simple objects, exactly when it is a multifusion category in the
presentable setting. -/
theorem isMultifusion_iff {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    BrTensModel.Cut.IsMultifusion k C ↔ IsPrMultifusion k C := by
  constructor
  · rintro ⟨hC, h⟩
    let _ := hC.abelian
    exact Closure.isPrMultifusion_of_isIndMultifusionCategory
      { locallyPresentable := ⟨_, Cardinal.fact_isRegular_aleph0,
          Canon.IsIndFiniteSemisimple.isLocallyFinitelyPresentable k⟩
        monoidalPreadditiveB := inferInstance
        monoidalLinear := inferInstance
        preservesColimits_tensorLeft := h.preservesColimits_tensorLeft
        preservesColimits_tensorRight := h.preservesColimits_tensorRight }
  · intro h
    exact Closure.exists_isIndMultifusionCategory ⟨C, h.1.toIsPrTensor⟩ h

variable {A B : BrTensCat k} {C D : CentralAlg A B}

/-- A centered bimodule category is a 2-morphism of `BrFus` exactly when it is finite semisimple in
the sense of the proofs. -/
theorem isTwo_iff (M : CenteredBimod C D) :
    SubBrTens.IsBrFus.IsTwo M ↔ (centered M).IsFiniteSemisimple :=
  ⟨Closure.exists_isIndFiniteSemisimple, Closure.isFiniteSemisimple_of_ind⟩

/-- **The cells of `BrFus`.** Over a field of characteristic zero a sub-4-category `S` of the Morita
4-category of braided tensor categories is `BrFus` exactly when its objects, its 1-morphisms, its
2-morphisms and its 3-morphisms are those of the collection `braidedFusion`. -/
theorem isBrFus_iff [CharZero k] (S : SubBrTens k) :
    S.IsBrFus ↔
      (∀ X : BrTensCat k, S.obj X ↔ (Canon.BraidedMoritaCells.braidedFusion k).object (br X)) ∧
      (∀ {X Y : S.Obj} (C : CentralAlg X.1 Y.1),
        S.one C ↔ (Canon.BraidedMoritaCells.braidedFusion k).algebra (alg C)) ∧
      (∀ {X Y : S.Obj} {C D : S.One X Y} (M : CenteredBimod C.1 D.1),
        S.two M ↔ (Canon.BraidedMoritaCells.braidedFusion k).bimodule (centered M)) ∧
      ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : M.1 ⟶ N.1),
        S.three f ↔ (Canon.BraidedMoritaCells.braidedFusion k).functor (centeredHom f) := by
  simp only [SubBrTens.IsBrFus, Closure.isObj_iff, Closure.isOne_iff, isTwo_iff]
  exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

end Published3.Links.PresentableFusion
