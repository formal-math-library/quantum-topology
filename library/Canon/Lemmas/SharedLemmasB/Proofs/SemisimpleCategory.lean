/-
Semisimple abelian categories in the library's two forms.
-/
import Canon.Bridge.Proofs.Export.Category.GrothendieckClass
import Canon.Lemmas.SharedLemmasB.Presemisimple

/-!
# Semisimple categories

`CategoryTheory.IsSemisimpleCategory` is defined for preadditive categories, with finite biproducts
and split idempotents; `Canon.IsSemisimpleCategory` asks for finite direct sums of simple objects
and Schur's lemma. For abelian categories the two notions agree.

## Main results

* `SharedLemmasB.isSemisimpleCategory_iff`: the two notions agree for abelian categories.
-/

universe v u

open CategoryTheory

namespace SharedLemmasB

/-- For abelian categories the two notions of a semisimple category agree. -/
theorem isSemisimpleCategory_iff {C : Type u} [Category.{v} C] [Abelian C] :
    IsSemisimpleCategory C ↔ Canon.IsSemisimpleCategory C := by
  constructor
  · intro h
    have : TensorCat.IsSemisimple C := ⟨fun X => by
      obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := h.isSemisimpleObject X
      exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩⟩
    exact Export.isSemisimpleCategory_of_isSemisimple
  · intro h
    refine isSemisimpleCategory_iff_isPresemisimple.2
      ⟨isPresemisimple_iff.2 ⟨fun X => ?_, h.isIso_of_ne_zero⟩, Abelian.hasFiniteBiproducts⟩
    obtain ⟨n, S, hS, b, hb, ⟨e⟩⟩ := h.isSemisimpleObject X
    exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩

end SharedLemmasB
