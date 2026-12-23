import Canon.Lemmas.MainEquivalence.Push.PairMaps

/-!
# Base changes of pushes along a section of a line

Let `V₀` be the push of a bundle `V` along a section `s` of a line. Then it is also the push of each
base change of `V` along the inverse image of `s`.

## Main definitions

* `MainEquivalence.TypePush.baseChange`: the push of a base change.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X M : Over (Spec (CommRingCat.of k))} [GrpObj M]
  {c : Contraction M} {V V₀ V' : BunPoint X M}

/-- The push of a base change of a bundle along an inverse image of the section. -/
def TypePush.baseChange (t : TypePush c V V₀) (n : V ⟶ V')
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op V'.algebra))}
    (y : SchemeTorsor.MapOver (X ◁ (algSpec (.of k)).map n.map.op) L t.line) {s : SectionOfLine L}
    (hs : y.hom ≫ t.sec.toFun = s.toFun) : TypePush c V' V₀ where
  line := L
  sec := s
  base := t.base ≫ n.map
  map := pushBaseChange t.map n.torsor y hs (by
    rw [op_comp, Functor.map_comp, MonoidalCategory.whiskerLeft_comp])

end MainEquivalence

end
