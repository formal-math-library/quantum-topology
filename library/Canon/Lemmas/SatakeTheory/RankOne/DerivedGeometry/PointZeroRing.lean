import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.EtaleLift.KoszulRegular
import Canon.Lemmas.DerivedGeometry.PiZeroZero
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.LinearComplex
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Acyclic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.NullHomotopy
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.MonoLocal
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# The point over the zero ring

The point is laft.  Over the zero ring all animated algebras are final, so all are initial, the
point is an Artin stack, and all semifree algebras are quasi-smooth.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- Restriction of families of points of the point is an equivalence. -/
theorem Prestack.isLocalAlong_pointObj {T T' : Over (animatedAlgebras k)} (g : T ⟶ T') :
    SSet.IsLocalAlong g (Prestack.point k).obj := by
  have : Mono (Prestack.point k).obj.hom := inferInstanceAs (Mono (𝟙 (animatedAlgebras k)))
  exact SSet.isLocalAlong_of_mono g (Prestack.point k).2 fun _ => ⟨Over.homMk T'.hom⟩

end SatakeTheory.RankOne.DerivedGeometry

end
