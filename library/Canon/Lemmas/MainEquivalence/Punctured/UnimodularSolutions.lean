import Mathlib.AlgebraicGeometry.Group.Affine
import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.MainEquivalence.Punctured.UnimodularCover

/-!
# Solutions of a linear equation on a prestack

For functions `a₁, …, aₙ` on a prestack in groupoids, the solutions of `∑ aᵢ zᵢ = 1` at its points
form a functor of sets.

## Main definitions

* `MainEquivalence.unimodularSolutions`: the solutions.
* `MainEquivalence.unimodularMap`: the spectrum of `UnimodularCover` over that of the ring.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry

noncomputable section

namespace MainEquivalence

/-- The solutions of a linear equation with sum one. -/
def unimodularSolutions {k : Type u} [CommRing k] {A : ClassicalPrestack k} {n : ℕ}
    (a : ∀ y : A.obj, Fin n → A.p.obj y)
    (ha : ∀ {y z : A.obj} (m : y ⟶ z) (i : Fin n), (A.p.map m).hom (a y i) = a z i) :
    A.obj ⥤ Type u where
  obj y := {z : Fin n → A.p.obj y // ∑ i, a y i * z i = 1}
  map m := ↾fun z => ⟨fun i => (A.p.map m).hom (z.1 i), by
    have := congrArg (A.p.map m).hom z.2
    simpa [ha] using this⟩
  map_id _ := by
    ext z
    simp
  map_comp _ _ := by
    ext z
    simp

/-- The chart where the coordinates have no common zero. -/
abbrev unimodularMap {k : Type u} [Field k] {A : CommAlgCat.{u} k} {n : ℕ} (x : Fin n → A) :
    (algSpec (.of k)).obj (op (.of k (UnimodularCover x))) ⟶ (algSpec (.of k)).obj (op A) :=
  (algSpec (.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _)).op

end MainEquivalence
