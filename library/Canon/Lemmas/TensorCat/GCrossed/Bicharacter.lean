/-
Bicharacters as braided G-crossed structures concentrated in degree one.
-/
import Canon.Lemmas.TensorCat.PointedSkelGCrossed

/-!
# Bicharacters as braided `G`-crossed structures

A bicharacter `c` of a commutative monoid `A` gives the pointed category of `A` a braided
`G`-crossed structure with everything in degree `1` and the trivial action.
-/

namespace TensorCat

namespace BraidedGCrossed

open CategoryTheory MonoidalCategory

universe w w' u

/-- A bicharacter of a commutative monoid, with the trivial grading and action. -/
def bicharCrossed (k : Type w) [Field k] (G : Type w') [Group G] {A : Type u} [CommMonoid A]
    (c : A → A → kˣ) (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b : A, c (a * a') b = c a b * c a' b) :
    BraidedGCrossed k G (PointedSkel k A) :=
  PointedSkel.crossed 1 1 c (fun g a => by simp) (fun a b => by simp [mul_comm a b]) hc₁
    (fun a a' b => by simpa using hc₂ a a' b) (fun _ _ _ => rfl)

end BraidedGCrossed

end TensorCat
