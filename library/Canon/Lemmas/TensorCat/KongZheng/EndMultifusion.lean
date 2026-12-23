/-
The category of bimodule endofunctors is multifusion.
-/
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.KongZheng.DualMultifusion
import Canon.Lemmas.TensorCat.KongZheng.EndEquivalence
import Canon.Lemmas.TensorCat.KongZheng.ProductPresentation
import Canon.TensorCat.FinBimodEnd

/-!
# The category of bimodule endofunctors is multifusion

Let `C` and `D` be multifusion categories and `M` a semisimple finite bimodule category between
them. Then `Fun_{C|D}(M, M)` is the opposite of the dual category of `C ⊠ Dᵐᵒᵖ` on `M`.

* `TensorCat.FinBimodCat.exists_isTensorEquivalent_oppositeEndCat`
* `TensorCat.FinBimodCat.isMultifusion_oppositeEndCat_large`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

noncomputable section

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] [IsAlgClosed k] in
/-- A monoidal linear equivalence gives tensor equivalent categories. -/
theorem isTensorEquivalent_of_functor {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.IsEquivalence] :
    IsTensorEquivalent k C D :=
  ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩

namespace FinBimodCat

variable {C D : FinTensorCat.{w, v, v + 1} k} (M : FinBimodCat k C D) [IsSemisimple C.carrier]
  [IsSemisimple D.carrier] [IsSemisimple M.carrier]

omit [IsSemisimple M.carrier] [IsAlgClosed k] in
/-- The bimodule endofunctors of a semisimple bimodule category between multifusion categories
form a tensor category equivalent to the opposite of the dual category of `C ⊠ Dᵐᵒᵖ`. -/
theorem exists_isTensorEquivalent_oppositeEndCat :
    ∃ (A : FinTensorCat.{w, v, v + 1} k) (P : FinTensorCat.Product C D.mop A),
      IsSemisimple A.carrier ∧
        letI := P.envelopingModuleAction M
        haveI := P.actionLinear_envelopingAction M
        IsTensorEquivalent k (ModuleEnd k A.carrier M.carrier)ᴹᵒᵖ M.oppositeEndCat := by
  have := D.isSemisimple_mop
  obtain ⟨A, ⟨P⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C D.mop
  refine ⟨A, P, P.isSemisimple, ?_⟩
  let _ := P.envelopingModuleAction M
  have := P.actionLinear_envelopingAction M
  let G : (ModuleEnd k A.carrier M.carrier)ᴹᵒᵖ ⥤ M.oppositeEndCat := P.ofModuleEnd M
  let _ : G.Monoidal := P.ofModuleEndMonoidal M
  have : G.IsEquivalence := P.isEquivalence_ofModuleEnd M
  have : G.Additive := ⟨BimoduleFunctor.hom_ext (by ext m; rfl)⟩
  have : G.Linear k := ⟨fun _ _ => BimoduleFunctor.hom_ext (by ext m; rfl)⟩
  exact isTensorEquivalent_of_functor G

/-- The bimodule endofunctors form a multifusion category, in the universe of Deligne
products. -/
theorem isMultifusion_oppositeEndCat_large : IsMultifusion k M.oppositeEndCat := by
  obtain ⟨A, P, hA, h⟩ := M.exists_isTensorEquivalent_oppositeEndCat
  let _ := P.envelopingModuleAction M
  have := P.actionLinear_envelopingAction M
  have := A.isMultifusion_of_isSemisimple
  have := isMultifusion_moduleEnd k (C := A.carrier) (M := M.carrier)
  have : (unmopFunctor (ModuleEnd k A.carrier M.carrier)).Additive := ⟨rfl⟩
  have : (unmopFunctor (ModuleEnd k A.carrier M.carrier)).Linear k := ⟨fun _ _ => rfl⟩
  exact h.isMultifusion_iff.1 (IsMultifusion.mop k)

end FinBimodCat

end TensorCat

end
