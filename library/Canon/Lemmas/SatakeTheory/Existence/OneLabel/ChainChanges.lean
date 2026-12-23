import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopChain

/-!
# Morphisms between equal chains

Morphisms of chains of loops are determined by the changes of the coordinate and of the frame, also
when the loops of the chains are only known to be equal.

## Main results

* `SatakeTheory.OneLabel.LoopChain.hom_heq`, `SatakeTheory.OneLabel.LoopChain.change_eq`
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SatakeTheory.OneLabel.LoopChain

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {C : Type}
  {R S : CommAlgCat.{u} k} {a a' : C → LoopGroup k H R} {b b' : C → LoopGroup k H S}

/-- Morphisms between equal chains with the same changes are equal. -/
theorem hom_heq (ha : a = a') (hb : b = b') {f : Hom (⟨R, a⟩ : LoopChain k H C) ⟨S, b⟩}
    {f' : Hom (⟨R, a'⟩ : LoopChain k H C) ⟨S, b'⟩} (h : f.change = f'.change)
    (h' : f.shift = f'.shift) : HEq f f' := by
  subst ha hb
  exact heq_of_eq (Hom.ext h h')

/-- Morphisms that are equal up to equalities of chains over one algebra have the same changes. -/
theorem change_eq (ha : (⟨R, a⟩ : LoopChain k H C) = ⟨R, a'⟩)
    (hb : (⟨S, b'⟩ : LoopChain k H C) = ⟨S, b⟩) {f : (⟨R, a⟩ : LoopChain k H C) ⟶ ⟨S, b⟩}
    {f' : (⟨R, a'⟩ : LoopChain k H C) ⟶ ⟨S, b'⟩} (h : f = eqToHom ha ≫ f' ≫ eqToHom hb) :
    Hom.change f = Hom.change f' ∧ Hom.shift f = Hom.shift f' := by
  obtain rfl := eq_of_heq (LoopChain.mk.inj ha).2
  obtain rfl := eq_of_heq (LoopChain.mk.inj hb).2
  obtain rfl : f = f' := h.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨rfl, rfl⟩

end SatakeTheory.OneLabel.LoopChain
