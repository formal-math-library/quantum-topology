/-
Homotopic systems of curves of a surface without boundary and their classes in the skein algebra.
-/
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Skein.StripGraph.HomotopyInvariant

/-!
# Homotopic systems of curves have the same class

If a system of disjoint smooth simple closed curves of an oriented surface is deformed inside the
surface by a homotopy which ends with an injective map, the vertical bands over the two systems
have the same class in the skein algebra, for every ring and every parameter.

## Main results

* `Skein.homotopyInvariant`, `Skein.mk_eq_of_homotopy`: the class of the vertical band over a
  system of curves only depends on the homotopy class of the system.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- On an oriented surface homotopic systems of curves have the same class. -/
theorem homotopyInvariant (o : Manifold.Orientation (𝓡 2) F) (R : Type*) [CommRing R] (A : Rˣ) :
    HomotopyInvariant o R A :=
  homotopyInvariant_of_forall (fun _ _ _ _ _ o' => Surface.homotopyDeterminesCurves o') o R A

/-- **Homotopic systems of curves have the same class.**  If a homotopy inside the surface moves
`C` to `C'` and ends with an injective map, the vertical bands over `C` and over `C'` have the
same class in the skein algebra. -/
theorem mk_eq_of_homotopy (o : Manifold.Orientation (𝓡 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    {C C' : Set F} {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hL' : (L' : Set (F × ℝ)) = C' ×ˢ Icc (-1 : ℝ) 1) {φ : ℝ × F → F}
    (hφ : ContinuousOn φ (Icc 0 1 ×ˢ C)) (h0 : ∀ x ∈ C, φ (0, x) = x)
    (h1 : InjOn (fun x => φ (1, x)) C) (hC' : (fun x => φ (1, x)) '' C = C') :
    SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A L' :=
  homotopyInvariant o R A hL hL' hφ h0 h1 hC'

end Skein
