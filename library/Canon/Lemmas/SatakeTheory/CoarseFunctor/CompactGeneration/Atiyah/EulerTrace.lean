/-
The trace of an automorphism of a torsor on the cohomology of an associated bundle.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.CechAction
import Mathlib.LinearAlgebra.Trace

/-!
# The Euler trace of a derivation of a family

A derivation of a family of torsors acts on the two cohomology groups of the twists of an associated
bundle.  For a torsor over the ground field the derivations are the infinitesimal automorphisms, and
the difference of the two traces is the weight of the determinant of cohomology.

* `SatakeTheory.CoarseFunctor.Atiyah.onSections`, `SatakeTheory.CoarseFunctor.Atiyah.onH1`: the actions.
* `SatakeTheory.CoarseFunctor.Atiyah.eulerTrace`: the difference of their traces.
-/

noncomputable section

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Atiyah

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {R : Type u}
  [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R} (x : Atiyah T) {n : ℕ}
  (c : Fin n → Fin n → H) (m : ℤ)

/-- The action on the global sections of a twist of an associated bundle. -/
def onSections : Module.End k (T.sections c m) :=
  x.mapPair.restrict fun _ ↦ x.mapPair_mem_sections

/-- The action on the first cohomology of a twist of an associated bundle. -/
def onH1 : Module.End k (T.P.rows c ⧸ LinearMap.range (T.cech c m)) :=
  Submodule.mapQ _ _ x.mapRows (by
    rintro _ ⟨v, rfl⟩
    exact ⟨x.mapPair v, x.cech_mapPair m v⟩)

/-- The difference of the traces on the two cohomology groups. -/
def eulerTrace : k :=
  LinearMap.trace k _ (x.onSections c m) - LinearMap.trace k _ (x.onH1 c m)

end SatakeTheory.CoarseFunctor.Atiyah
