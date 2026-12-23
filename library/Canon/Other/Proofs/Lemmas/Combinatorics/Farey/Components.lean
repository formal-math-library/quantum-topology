import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Cover

/-!
# Components of a gluing

Two faces lie in one component when development from one reaches the other. Each component gets
one base dart.

## Main definitions

* `Canon.TriangleGluing.Component`, `Canon.TriangleGluing.componentDart`
-/

noncomputable section

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- The faces reached from one another by development. -/
def componentSetoid : Setoid F where
  r f g := ∃ w, G.develop (f, 0) w = (g, 0)
  iseqv :=
    { refl := fun f => ⟨1, G.develop_one _⟩
      symm := fun {f g} ⟨w, hw⟩ => ⟨w⁻¹, G.develop_inv hw⟩
      trans := fun {f g h} ⟨w, hw⟩ ⟨v, hv⟩ => ⟨w * v, by rw [G.develop_mul, hw, hv]⟩ }

/-- The components of a gluing. -/
def Component : Type _ := Quotient G.componentSetoid

instance [Finite F] : Finite G.Component := inferInstanceAs (Finite (Quotient _))

/-- The base dart of a component. -/
def componentDart (i : G.Component) : F × Fin 3 := (Quotient.out i, 0)

/-- Every face is developed from the base dart of some component. -/
lemma exists_develop_componentDart (f : F) :
    ∃ i w, G.develop (G.componentDart i) w = (f, 0) :=
  ⟨Quotient.mk G.componentSetoid f,
    Quotient.exact (Quotient.out_eq (Quotient.mk G.componentSetoid f))⟩

/-- A face is developed from one base dart only. -/
lemma eq_of_develop_componentDart {i j : G.Component} {f : F} {w v : ModularWord}
    (h : G.develop (G.componentDart i) w = (f, 0))
    (h' : G.develop (G.componentDart j) v = (f, 0)) : i = j := by
  rw [← Quotient.out_eq i, ← Quotient.out_eq j]
  exact Quotient.sound (G.componentSetoid.trans (b := f) ⟨w, h⟩ (G.componentSetoid.symm ⟨v, h'⟩))

end Canon.TriangleGluing

end
