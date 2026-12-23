import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.PiZeroZero
import Canon.Lemmas.InfinityCat.DiscreteCoconeLifting
import Canon.Lemmas.InfinityCat.MonoLocal

/-!
# The open subscheme where an element of the ground ring is invertible

The animated algebras in whose components an element `c` of the ground ring is a unit span a
derived stack, the open affine `Spec k[1/c]` of `Spec k`.  An element is a unit in a finite
product once it is one in every factor, and units are reflected by faithfully flat maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

/-- An element is a unit as soon as its image under a faithfully flat map is one. -/
theorem isUnit_of_isUnit_map_of_faithfullyFlat {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.FaithfullyFlat) {r : R} (h : IsUnit (f r)) : IsUnit r := by
  algebraize [f]
  rw [← Ideal.span_singleton_eq_top, ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S)
    (Ideal.span {r}), Ideal.map_span, Set.image_singleton]
  rw [Ideal.span_singleton_eq_top.2 (show IsUnit (algebraMap R S r) from h), Ideal.comap_top]

end SatakeTheory.RankOne.DerivedGeometry

end
