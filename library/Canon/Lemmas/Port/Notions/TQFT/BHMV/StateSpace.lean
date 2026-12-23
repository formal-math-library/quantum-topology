import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Notions.Skein.Interval
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Lemmas.Port.Notions.TQFT.BHMV.Handlebody
import Canon.Lemmas.Port.Notions.Skein.SkeinModule.Map

/-!
# The state spaces of the Kauffman bracket TQFT

For a closed surface that bounds standard handlebodies in space, the Blanchet–Habegger–Masbaum–Vogel
space is the skein module of the handlebodies modulo the skeins that pair to zero with every link
outside them. A skein of the thickened surface acts on it by being added near the boundary, seen
through a collar.

## Main definitions

* `Port.bhmvStateSpace R A genera`: the space of the surface bounding standard handlebodies of
  the listed genera;
* `Port.IsTQFTOperator c L T`: `T` is the operator of the framed link `L` of the thickened
  surface, seen through the collar `c`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Port

variable (R : Type*) [CommRing R] (A : Rˣ) (genera : List ℕ)

/-- The orientation of the standard handlebodies as open subsets of oriented space.

-/
def standardHandlebodyOrientation :
    ManifoldOrientation (𝓡 3) (standardHandlebodyUnion genera) :=
  (standardOrientation 3).restrict _

end Port
