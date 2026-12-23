/-
Module functors between module categories over a braided category, as linear functors.
-/
import Canon.Lemmas.TensorCat.LineatorExt
import Canon.TensorCat.Picard.ModuleCat

/-!
# Module functors are linear functors

A module category over a braided category is a bimodule category through the braiding.  The bimodule
functors between two of them that count as module functors are those which the right exact linear
functors with a left linear structure define.

## Main results

* `TensorCat.SemisimpleModuleCat.isModuleFunctor_iff_exists_leftLinear`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

namespace SemisimpleModuleCat

/-- **Module functors.**  The module functors between induced bimodule categories are those of the
right exact linear functors with a left linear structure. -/
theorem isModuleFunctor_iff_exists_leftLinear {M N : SemisimpleModuleCat k C}
    (F : M.toBimod ⟶ N.toBimod) : IsModuleFunctor F ↔
      ∃ (G : M.carrier ⥤ N.carrier) (_ : G.LeftLinear C.carrier) (hG : IsRightExactLinear k G),
        F = moduleFunctor G hG := by
  constructor
  · intro h
    have hr : F.rightLinear = (@moduleFunctor _ _ _ _ M N F.toFunctor F.leftLinear
        F.isRightExactLinear).rightLinear := rightLinear_ext _ _ h
    refine ⟨F.toFunctor, F.leftLinear, F.isRightExactLinear, ?_⟩
    obtain @⟨F, hl, _, he, hm⟩ := F
    unfold moduleFunctor
    congr 1
    exact proof_irrel_heq _ _
  · rintro ⟨G, hl, hG, rfl⟩
    exact isModuleFunctor_moduleFunctor G hG

end SemisimpleModuleCat

end TensorCat

end
