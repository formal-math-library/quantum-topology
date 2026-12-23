import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Cospan

/-!
# Atlases of double cosets

An object of the groupoid of double cosets of a cospan `L → M ← R`, over an algebra `A₀`, is an
atlas if its pairs with every other object `g` form an affine space: the algebras with maps from
`A₀` and from the algebra of `g` and an arrow between the two objects have a universal one, and it
is free over the algebra of `g`.

## Main definitions

* `BunUnipotent.Cospan.IsAtlasObject`. The atlases of `BunUnipotent.Cospan.IsAtlas` are families of
  objects instead.
-/

universe u

open CategoryTheory

namespace BunUnipotent.Cospan

variable {k : Type u} [Field k] (d : Cospan k) {A₀ : CommAlgCat.{u} k}

/-- An object whose pairs with every object form an affine space of dimension `N`. -/
def IsAtlasObject (g₀ : d.M.obj A₀) (N : ℕ) : Prop :=
  ∀ (A : CommAlgCat.{u} k) (g : d.M.obj A), ∃ (B : CommAlgCat.{u} k) (j : A ⟶ B) (x : Fin N → B)
    (i : A₀ ⟶ B) (p : d.L.obj B × d.R.obj B),
    IsFreeExtension j x ∧ d.Carries (d.M.map i g₀) (d.M.map j g) p ∧
      ∀ (C : CommAlgCat.{u} k) (u : A ⟶ C) (v : A₀ ⟶ C) (q : d.L.obj C × d.R.obj C),
        d.Carries (d.M.map v g₀) (d.M.map u g) q →
          ∃! h : B ⟶ C, j ≫ h = u ∧ i ≫ h = v ∧ d.mapArrow h p = q

end BunUnipotent.Cospan
