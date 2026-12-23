import Canon.Lemmas.InfinityCat.Stable.CofibreMaps

/-!
# Functors exact on the sequences of cofibre diagrams

For a functor from the homotopy category to modules, exactness of the image of a pair of
composable morphisms depends only on their isomorphism class, so exactness on a null pushout
square is exactness on the sequence of corners of a cofibre diagram through it.
-/

universe w u v

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityFoundations
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.RankOne.InfinityCat

/-- An edge of a nerve is the morphism it is made of, up to equalities of its ends. -/
theorem exists_homEquiv_eq {D : Type*} [Category D] {x y : ComposableArrows D 0}
    (e : (nerve D).Edge x y) {A B : D} {f : A ⟶ B} (h : e.edge = ComposableArrows.mk₁ f) :
    ∃ (hx : nerveEquiv x = A) (hy : nerveEquiv y = B),
      nerve.homEquiv e ≫ eqToHom hy = eqToHom hx ≫ f := by
  obtain ⟨e, rfl, rfl⟩ := e
  subst h
  exact ⟨rfl, rfl, show (𝟙 A ≫ f ≫ 𝟙 B) ≫ 𝟙 B = 𝟙 A ≫ f by simp⟩

end SatakeTheory.RankOne.InfinityCat
