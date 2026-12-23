/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.IdempotentCompletion

/-!
# The braiding of the idempotent completion is unique

A braiding of a category with split idempotents is determined by its values at objects of which all
objects are retracts.

## Main results

* `TensorCat.idempotentCompletion.eq_braidedCategory`: the braiding of the idempotent completion is
  the only one that extends the braiding of the category.
-/

open CategoryTheory MonoidalCategory Idempotents

universe w v u

/-- Two braidings that agree at two objects agree at retracts of these objects. -/
theorem CategoryTheory.BraidedCategory.braiding_eq_of_retract {D : Type*} [Category* D]
    [MonoidalCategory D] (B B' : BraidedCategory D) {P Q X Y : D} (r : Retract P X)
    (s : Retract Q Y) (h : B.braiding X Y = B'.braiding X Y) :
    B.braiding P Q = B'.braiding P Q := by
  have key (B : BraidedCategory D) : (B.braiding P Q).hom =
      (r.i ⊗ₘ s.i) ≫ (B.braiding X Y).hom ≫ (s.r ⊗ₘ r.r) := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc,
      tensorHom_comp_tensorHom, r.retract, s.retract, id_tensorHom_id, Category.comp_id]
  exact Iso.ext ((key B).trans ((congrArg (fun f => _ ≫ Iso.hom f ≫ _) h).trans (key B').symm))

namespace TensorCat

variable {k : Type w} [Field k]

/-- **The braiding of the idempotent completion is unique.**  It is the only braiding of the pairs
`(X, p)` which is that of `C` at the pairs `(X, 𝟙)`. -/
theorem idempotentCompletion.eq_braidedCategory (C : LinearMonoidalCat.{w, v, u} k)
    [BraidedCategory C] (B : BraidedCategory (idempotentCompletion C))
    (h : ∀ X Y : C,
      (Karoubi.Hom.f (B.braiding (mk X (𝟙 X) (Category.id_comp _))
        (mk Y (𝟙 Y) (Category.id_comp _))).hom : X ⊗ Y ⟶ Y ⊗ X) = (β_ X Y).hom) :
    B = idempotentCompletion.braidedCategory C := by
  let r (P : idempotentCompletion C) :
      Retract P (mk (C := C) (Karoubi.X P) (𝟙 _) (Category.id_comp _)) :=
    ⟨Karoubi.decompId_i P, Karoubi.decompId_p P, (Karoubi.decompId P).symm⟩
  have e : B.braiding = (idempotentCompletion.braidedCategory C).braiding := funext₂ fun P Q => by
    refine BraidedCategory.braiding_eq_of_retract B _ (r P) (r Q)
      (Iso.ext (Karoubi.Hom.ext ((h _ _).trans ?_)))
    refine Eq.trans ?_ (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)
    exact (Category.id_comp _).symm
  cases B
  subst e
  rfl

end TensorCat
