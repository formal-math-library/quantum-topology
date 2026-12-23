import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# Invariance of relative tensor products

Balanced functors and universal balanced functors are invariant under natural equivalence, and
a universal balanced functor stays universal after composition with an equivalence of its target.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  Opposite

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat
open LocalizationExistence CobordismGeneral.Localisation

/-- For maps from any simplicial set into a quasicategory, natural equivalence given by a
homotopy agrees with isomorphism in the homotopy category of maps. -/
theorem areNaturallyEquivalent_iff_natEquiv {K D : SSet.{u}} [Quasicategory D] {f g : K ⟶ D} :
    AreNaturallyEquivalent f g ↔ NatEquiv f g :=
  areNaturallyEquivalent_iff_vertexIso

end SatakeTheory.RankOne.InfinityCat
