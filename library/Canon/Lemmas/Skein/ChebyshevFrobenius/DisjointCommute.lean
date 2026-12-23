/-
A simple closed curve of a surface commutes with the framed links which lie over its complement.
-/
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.CurveLink

/-!
# The class of a curve commutes with the links over its complement

In the skein algebra of a surface `S`, the class of a subset `C` of the interior of `S` is the
class of a framed link of `S × ℝ` which lies over `C`.  It therefore commutes with the class of
every framed link whose projection to `S` misses `C`: the two links lie over disjoint parts of the
surface, and either may be slid past the other along the `ℝ` factor.

## Main results

* `Skein.KCF.commute_curveClass_mk_of_disjoint_fst`: the class of a subset of the interior of the
  surface commutes with the class of a framed link whose projection misses the subset.
* `Skein.KCF.commute_curveClass_mk_of_disjoint`: the same for an embedded circle.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S]

/-- In the skein algebra of a surface, the class of a subset `C` of the interior of the surface
commutes with the class of every framed link whose projection to the surface misses `C`. -/
theorem commute_curveClass_mk_of_disjoint_fst {R : Type*} [CommRing R]
    (o : Manifold.Orientation I S) (A : Rˣ) {C : Set S} (hC : ∀ x ∈ C, I.IsInteriorPoint x)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (hd : Disjoint C (Prod.fst '' (L : Set (S × ℝ)))) :
    Commute (curveClass o R A C) (SkeinModule.mk (thickenedOrientation o) R A L) := by
  rw [curveClass_of_forall_isInteriorPoint o R A hC]
  refine SkeinAlgebra.commute_mk_of_disjoint o R A (hd.mono_left ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact (FramedLink.coe_ofSet_subset _ hp).1

/-- **A curve off a link commutes with it.**  In the skein algebra of a surface, the class of a
simple closed curve in the interior of the surface commutes with the class of every framed link
whose projection to the surface misses the curve. -/
theorem commute_curveClass_mk_of_disjoint {R : Type*} [CommRing R]
    (o : Manifold.Orientation I S) (A : Rˣ) (γ : C(Circle, S))
    (hint : ∀ z, I.IsInteriorPoint (γ z)) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (hd : Disjoint (Set.range γ) (Prod.fst '' (L : Set (S × ℝ)))) :
    Commute (curveClass o R A (Set.range γ)) (SkeinModule.mk (thickenedOrientation o) R A L) :=
  commute_curveClass_mk_of_disjoint_fst o A (by rintro _ ⟨z, rfl⟩; exact hint z) L hd

end Skein.KCF
