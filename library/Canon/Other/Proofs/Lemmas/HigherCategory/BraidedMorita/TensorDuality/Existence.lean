import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.Flip
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.OppositeZigzag

/-!
# Every tensor category has a dual

The opposite of a tensor category `C` is dual to it: the products exist, `C` with multiplication
on both sides moves along them to the evaluation and the coevaluation, and multiplication gives
the two zigzags.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

/-- Every tensor category over a field has a duality with its multiplication opposite as dual. -/
theorem TensorCat.exists_duality_mop {k : Type w} [Field k] (C : TensorCat.{w, w, w + 1} k) :
    ∃ X : TensorCatDuality C, X.dual = C.mop := by
  obtain ⟨P, ⟨π⟩⟩ := C.exists_product C.mop
  obtain ⟨Q, ⟨π'⟩⟩ := C.mop.exists_product C
  obtain ⟨ev, ⟨hev⟩⟩ := π.exists_leftFlip C.oppositeEv
  obtain ⟨coev, ⟨hcoev⟩⟩ := π'.exists_rightFlip C.oppositeCoev
  exact ⟨{
    dual := C.mop
    evSource := P
    evSourceProduct := π
    coevTarget := Q
    coevTargetProduct := π'
    ev := ev
    coev := coev
    evFactors := C.oppositeEv
    coevFactors := C.oppositeCoev
    evFlip := hev
    coevFlip := hcoev
    zigzag := C.isComposite_oppositeEv_oppositeCoev
    zigzagDual := C.isComposite_oppositeCoev_oppositeEv }, rfl⟩

/-- Every tensor category over a field has a dual. -/
theorem TensorCat.hasDual {k : Type w} [Field k] (C : TensorCat.{w, w, w + 1} k) : C.HasDual :=
  let ⟨X, _⟩ := C.exists_duality_mop
  ⟨X⟩

end Canon
