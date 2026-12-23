import Canon.Lemmas.SatakeTheory.Existence.SplitFibre

/-!
# Arrows to an object that is given by its parts

In a coCartesian fibration over the nerve of a category let functors associated to some morphisms
out of one object exhibit its fibre as the product of the fibres at their ends.  On homotopy
categories an object over it is then given by its parts, the ends of coCartesian arrows, and an
arrow to it is a family of arrows to its parts.

See more: Lurie, *Higher algebra*, Remark 2.1.2.18.

## Main results

* `SatakeTheory.existsUnique_homLift_of_splitsFibre`: arrows.
* `SatakeTheory.exists_parts_of_splitsFibre`: objects.
-/

universe w

open CategoryTheory SSet InfinityCat

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {A : SSet.{w}} {q : A ⟶ nerve O}
  (hq : IsCoCartesianFibration q) {I : Type} {x : O} {y : I → O} {p : ∀ i, x ⟶ y i}
  (h : SplitsFibre q p)

include hq h

/-- **Arrows to an object whose fibre is a product** are families of arrows to its parts. -/
theorem existsUnique_homLift_of_splitsFibre [Nonempty I] {w z : hoFunctor.obj A}
    {v : I → hoFunctor.obj A} {a : ∀ i, w ⟶ v i}
    (ha : ∀ i, (indexFunctor q).IsStronglyCocartesian (p i) (a i)) {o : O} (f : o ⟶ x)
    {b : ∀ i, z ⟶ v i} (hb : ∀ i, (indexFunctor q).IsHomLift (f ≫ p i) (b i)) :
    ∃! g : z ⟶ w, (indexFunctor q).IsHomLift f g ∧ ∀ i, g ≫ a i = b i := by
  have := hq.1
  have := quasicategory_of_innerFibration q
  obtain ⟨i⟩ := ‹Nonempty I›
  have := (ha i).toIsHomLift
  obtain rfl : (indexFunctor q).obj z = o :=
    IsHomLift.domain_eq (indexFunctor q) (f ≫ p i) (b i)
  obtain ⟨Z, c, hc⟩ := hq.exists_isStronglyCocartesian z f
  exact h.hasProductFibre.existsUnique hc (IsHomLift.domain_eq (indexFunctor q) (p i) (a i)) ha b hb

/-- **Objects with given parts** exist. -/
theorem exists_parts_of_splitsFibre {v : I → hoFunctor.obj A}
    (hv : ∀ i, (indexFunctor q).obj (v i) = y i) :
    ∃ (w : hoFunctor.obj A) (a : ∀ i, w ⟶ v i),
      ∀ i, (indexFunctor q).IsStronglyCocartesian (p i) (a i) := by
  have := hq.1
  obtain ⟨w, a, -, ha⟩ := h.hasProductFibre.exists_tuple v hv
  exact ⟨w, a, ha⟩

end SatakeTheory
