import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Initial objects of a quasicategory by mapping spaces and by extension

Two descriptions of an initial object `v` of a quasicategory agree: the mapping spaces out of `v`
are contractible, and every boundary of a simplex with first vertex `v` bounds a simplex (Joyal;
Lurie, *Higher topos theory*, Proposition 1.2.12.4 and Corollary 1.2.12.5).

## Main results

* `InfinityCat.isHomInitial_iff_isStronglyInitial`
-/

universe u

open SSet Simplicial

namespace InfinityCat

/-- In a quasicategory the mapping spaces out of a vertex `v` are contractible exactly when every
map `∂Δ[n] ⟶ Q` with first vertex `v` extends to `Δ[n]`. -/
theorem isHomInitial_iff_isStronglyInitial {Q : SSet.{u}} [Quasicategory Q] (v : Q _⦋0⦌) :
    IsHomInitial Q v ↔ IsStronglyInitial v :=
  ⟨isStronglyInitial_of_isHomInitial, IsStronglyInitial.isHomInitial⟩

end InfinityCat
