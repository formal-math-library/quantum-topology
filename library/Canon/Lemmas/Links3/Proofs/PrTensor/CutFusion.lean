import Canon.Lemmas.Links3.Proofs.PrTensor.IndFusion

/-!
# Fusion categories without a given abelian structure

The proofs on the model of `BrTens` say that a linear monoidal category is abelian and the
ind-completion of a fusion category, `BraidedDualizability.BrTensModel.Cut.IsFusion`.  These are the
official fusion categories `PrTensor.IsPrFusion` in which the unit object has only scalar
endomorphisms.

## Main results

* `Published3.Links.CutFusion.isFusion_iff`: the fusion categories agree once the endomorphisms of
  the unit object are scalars.
* `Published3.Links.CutFusion.isFusion_iff_of_isAlgClosed`: they agree over an algebraically closed
  field.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability

universe u

namespace Published3.Links.CutFusion

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Fusion categories.**  A linear monoidal category is abelian and the ind-completion of a fusion
category exactly when it is a fusion category in the presentable setting in which the scalars are
the endomorphisms of the unit object. -/
theorem isFusion_iff : BrTensModel.Cut.IsFusion k C ↔
    IsPrFusion k C ∧ Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  constructor
  · rintro ⟨hC, h⟩
    let _ := hC.abelian
    exact IndFusion.isIndFusionCategory_iff.1 h
  · intro h
    obtain ⟨hC, -⟩ := PresentableFusion.isMultifusion_iff.2 h.1.2.1
    let _ := hC.abelian
    exact ⟨hC, IndFusion.isIndFusionCategory_iff.2 h⟩

/-- **Fusion categories over an algebraically closed field.**  There no condition on the unit object
is missing. -/
theorem isFusion_iff_of_isAlgClosed [IsAlgClosed k] :
    BrTensModel.Cut.IsFusion k C ↔ IsPrFusion k C := by
  constructor
  · exact fun h => (isFusion_iff.1 h).1
  · intro h
    obtain ⟨hC, -⟩ := PresentableFusion.isMultifusion_iff.2 h.2.1
    let _ := hC.abelian
    exact ⟨hC, IndFusion.isIndFusionCategory_iff_of_isAlgClosed.2 h⟩

end Published3.Links.CutFusion
