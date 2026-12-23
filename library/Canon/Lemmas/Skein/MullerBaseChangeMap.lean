/-
Change of coefficients for the skein module of a marked surface, as a semilinear map.
-/
import Canon.Lemmas.Skein.MullerBaseChange

/-!
# The change of coefficients of the skein module of a marked surface

A homomorphism of commutative rings `f : R → R'` that sends the unit `q` to the unit `q'`,
applied to every coefficient, sends the relations of the skein module of a marked surface over
`R` at `q` to the relations over `R'` at `q'`, by
`Skein.MullerSkein.mullerSubmodule_le_comap_mapRange`.  It therefore induces an `f`-semilinear
map between the skein modules, which sends the class of a tangle to the class of the same
tangle.  A linear functional on the skein module over `R'` then gives a semilinear functional on
the skein module over `R`: in this way the classes of arcs between different marked points are
seen not to vanish over the Laurent polynomials.

## Main definitions and statements

* `Skein.MullerSkein.baseChange`: the semilinear map.
* `Skein.MullerSkein.baseChange_mk`: it sends the class of a tangle to the class of the tangle.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
  {q : Rˣ} {q' : R'ˣ}

/-- The change of coefficients of the skein module of a marked surface along a ring homomorphism
`f : R → R'` with `f q = q'`: the `f`-semilinear map from the skein module over `R` at `q` to
the skein module over `R'` at `q'` that applies `f` to every coefficient of a combination of
tangles and keeps the tangles. -/
def baseChange (f : R →+* R') (hq : f (q : R) = (q' : R')) :
    MullerSkein o P R q →ₛₗ[f] MullerSkein o P R' q' :=
  (mullerSubmodule o P R q).mapQ (mullerSubmodule o P R' q')
    (Finsupp.mapRange.linearMap f.toSemilinearMap) (mullerSubmodule_le_comap_mapRange o P f hq)

/-- The change of coefficients sends the class of a tangle to the class of the same tangle. -/
theorem baseChange_mk (f : R →+* R') (hq : f (q : R) = (q' : R')) (T : MarkedTangle I P) :
    baseChange o P f hq (mk o P R q T) = mk o P R' q' T := by
  refine (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk ?_)
  exact (Finsupp.mapRange_single (f := f) (hf := map_zero f)).trans
    (congrArg (Finsupp.single _) (map_one f))

end Skein.MullerSkein
