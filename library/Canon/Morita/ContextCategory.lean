/-
The category of Morita contexts between two algebras.
-/
import Canon.Morita.Context

/-!
# The category of Morita contexts

Let `k` be a commutative ring and `A`, `B` two `k`-algebras. The Morita contexts between `A` and
`B` and their morphisms form a category `Morita.Context.category`: the identity of
`(M, N, ε, η)` is the pair of identity maps, and morphisms are composed componentwise.
-/

universe u

open CategoryTheory Bicategory

namespace Morita

namespace Context

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The category of Morita contexts between `A` and `B`: the composite of `(f, g)` and
`(f', g')` is `(f' ∘ f, g' ∘ g)`. -/
instance category : Category (Context A B) where
  Hom := Hom
  id c :=
    { f := 𝟙 c.M
      g := 𝟙 c.N
      unit_comp := by simp
      comp_counit := by simp }
  comp {c c' c''} p q :=
    { f := p.f ≫ q.f
      g := p.g ≫ q.g
      unit_comp := by
        rw [← q.unit_comp, ← p.unit_comp]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        rw [← whisker_exchange_assoc]
      comp_counit := by
        rw [← p.comp_counit, ← q.comp_counit]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        rw [← whisker_exchange_assoc] }

@[simp]
theorem id_f (c : Context A B) : Hom.f (𝟙 c) = 𝟙 c.M :=
  rfl

@[simp]
theorem id_g (c : Context A B) : Hom.g (𝟙 c) = 𝟙 c.N :=
  rfl

@[simp]
theorem comp_f {c c' c'' : Context A B} (p : c ⟶ c') (q : c' ⟶ c'') :
    Hom.f (p ≫ q) = Hom.f p ≫ Hom.f q :=
  rfl

@[simp]
theorem comp_g {c c' c'' : Context A B} (p : c ⟶ c') (q : c' ⟶ c'') :
    Hom.g (p ≫ q) = Hom.g p ≫ Hom.g q :=
  rfl

end Context

end Morita
