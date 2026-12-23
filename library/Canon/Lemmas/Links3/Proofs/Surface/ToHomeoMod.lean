import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Surface.ToHomeoMod

/-!
# Forgetting smoothness of mapping classes

The homomorphism from mapping classes of diffeomorphisms to mapping classes of homeomorphisms is
defined twice, once for surfaces without marked points and once for every oriented manifold with
marked points.  The first is the second for a surface and the empty set.
-/

open scoped Manifold ContDiff

namespace Published3.Links

/-- **The two homomorphisms that forget smoothness agree** on a surface without marked points. -/
theorem toHomeoMod_eq {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) :
    Surface.toHomeoMod o = Surface.Mod.toHomeoMod o (∅ : Set S) :=
  rfl

end Published3.Links
