import Canon.TensorCat.Grothendieck

/-!
# The Haagerup fusion rules

A preadditive monoidal category has the Haagerup fusion rules when its simple classes are the
six elements `1, a, a², r, a r, a² r` of its Grothendieck ring, for the classes `a` and `r` of two
simple objects subject to

`a³ = 1`, `a ≠ 1`, `r a = a² r`, `r² = 1 + (1 + a + a²) r`, `a r ≠ r`.

These are the fusion rules of the even part of a Haagerup subfactor. They determine the
Frobenius–Perron dimension `6 + 9 (3 + √13) / 2`, and they exclude a categorical Morita
equivalence with a pointed or with a braided fusion category; those consequences are proved in
the files that import this one.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory GrothendieckRing

universe v u

/-- A preadditive monoidal category `C` has the **Haagerup fusion rules** when there are simple
objects `α` and `ρ` whose classes `a` and `r` in the Grothendieck ring satisfy `a³ = 1`, `a ≠ 1`,
`r a = a² r`, `r² = 1 + (1 + a + a²) r` and `a r ≠ r`, and the class of every simple object is one
of `1, a, a², r, a r, a² r`. -/
def HasHaagerupFusionRules (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] :
    Prop :=
  ∃ α ρ : C, Simple α ∧ Simple ρ ∧
    (mk α : GrothendieckRing C) ^ 3 = 1 ∧ (mk α : GrothendieckRing C) ≠ 1 ∧
    (mk ρ : GrothendieckRing C) * mk α = mk α ^ 2 * mk ρ ∧
    (mk ρ : GrothendieckRing C) ^ 2 = 1 + (1 + mk α + mk α ^ 2) * mk ρ ∧
    (mk α : GrothendieckRing C) * mk ρ ≠ mk ρ ∧
    ∀ X : C, Simple X → (mk X : GrothendieckRing C) ∈
      ({1, mk α, mk α ^ 2, mk ρ, mk α * mk ρ, mk α ^ 2 * mk ρ} : Set (GrothendieckRing C))

end TensorCat
