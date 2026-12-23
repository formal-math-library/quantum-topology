import Canon.Lemmas.Links3.Proofs.PrTensor.Fusion

/-!
# Ind-completions of fusion categories

The classes `Canon.IsIndMultifusionCategory` and `Canon.IsIndFusionCategory` describe the
ind-completions of multifusion and fusion categories by their compact objects.  The official
notions are `PrTensor.IsPrMultifusion` and `PrTensor.IsPrFusion`.  The multifusion categories
agree.  The unit object of a `Canon.IsIndFusionCategory` has only scalar endomorphisms, which the
official fusion categories need not satisfy; over an algebraically closed field they do.

## Main results

* `Published3.Links.IndFusion.isIndMultifusionCategory_iff`: the multifusion categories agree.
* `Published3.Links.IndFusion.isIndFusionCategory_iff`: the fusion categories agree once the
  endomorphisms of the unit object are scalars.
* `Published3.Links.IndFusion.isIndFusionCategory_iff_of_isAlgClosed`: the fusion categories agree
  over an algebraically closed field.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability

universe u

namespace Published3.Links.IndFusion

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Multifusion categories.**  An abelian linear monoidal category is the ind-completion of a
multifusion category exactly when it is a multifusion category in the presentable setting. -/
theorem isIndMultifusionCategory_iff :
    Canon.IsIndMultifusionCategory k C ↔ IsPrMultifusion k C := by
  rw [← PresentableFusion.isMultifusion_iff]
  exact ⟨fun h => ⟨⟨inferInstance, inferInstance, inferInstance⟩, h⟩, fun ⟨_, h⟩ => h⟩

/-- **Fusion categories.**  An abelian linear monoidal category is the ind-completion of a fusion
category exactly when it is a fusion category in the presentable setting in which the scalars are
the endomorphisms of the unit object. -/
theorem isIndFusionCategory_iff :
    Canon.IsIndFusionCategory k C ↔
      IsPrFusion k C ∧ Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  refine ⟨fun h => ?_, fun ⟨h, hb⟩ => ?_⟩
  · have hM := isIndMultifusionCategory_iff.1 h.toIsIndMultifusionCategory
    exact ⟨⟨hM.1.toIsPrTensor, hM, h.simple_unit⟩,
      Closure.bijective_algebraMap_of_isIndFusionCategory⟩
  · refine { toIsIndMultifusionCategory := isIndMultifusionCategory_iff.2 h.2.1
             simple_unit := h.2.2
             end_unit := fun f => ?_ }
    obtain ⟨c, hc⟩ := hb.2 f
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm.trans hc⟩

/-- **Fusion categories over an algebraically closed field.**  There the ind-completions of fusion
categories are the fusion categories in the presentable setting. -/
theorem isIndFusionCategory_iff_of_isAlgClosed [IsAlgClosed k] :
    Canon.IsIndFusionCategory k C ↔ IsPrFusion k C := by
  refine isIndFusionCategory_iff.trans ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have := h.2.2
  have := h.2.1.2.2.2
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · simp only [Algebra.algebraMap_eq_smul_one] at hab
    exact smul_left_injective k (id_nonzero (𝟙_ C)) hab
  · have : FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C) := ‹Module.Finite k (End (𝟙_ C))›
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩

end Published3.Links.IndFusion
