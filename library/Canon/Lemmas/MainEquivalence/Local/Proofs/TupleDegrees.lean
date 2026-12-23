import Canon.Lemmas.MainEquivalence.Local.TupleOpens
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.RootModules
import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.AffineDegrees
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds

/-!
# The degrees of crystals on tuples of points of a curve

A crystal on the tuples of points of a colour has a bound if its values at smooth charts of
dimension `d` vanish beyond a number minus `d`.  Then its modules at the tuples that are smooth over
the power of the curve are zero in low degrees: these tuples come, smooth locally, from affine opens
of the power, which have one coordinate for each label.

## Main results

* `SatakeTheory.MainEquivalence.isZero_chartModule_of_chartBounded`: bounds and modules at a chart.
* `SatakeTheory.MainEquivalence.isZero_chartModule_of_smoothTuple`: modules at smooth tuples.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open AlgebraicGeometry.BeilinsonDrinfeld (tuple)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {d : ℤ}

/-- **Bounds of a crystal** are lower bounds of its modules at a point with coordinates that has at
most one map to any other point. -/
theorem isZero_chartModule_of_chartBounded {P : ClassicalPrestack k} {w : P.obj}
    [Algebra.Smooth k (P.p.obj w)] (hw : ∀ v : P.obj, Subsingleton (w ⟶ v)) {n : ℕ}
    (c : CoordinateSystem k (P.p.obj w) (Fin n)) {s : ℤ}
    {F : StableHomotopy (isStableCategory_qcoh P.deRham)} (hF : chartBounded P s F)
    (hd : d < n - s) : IsZero ((chartModule w).obj (F⟦d⟧)) := by
  let e := 𝟙 (pointSpec w)
  have h := HasChartBound.pullback (pointFunctor P e) (fun b b' _ ⟨j⟩ => by
    have i : (sliceSection P e).obj b ≅ (sliceSection P e).obj b' :=
      CategoryOfElements.isoMk _ _ j (congrArg ULift.up ((hw _).elim _ _))
    exact ⟨eqToIso (Functor.congr_obj (sliceSection_comp P e) b).symm ≪≫
      (sliceToScheme P e).mapIso i ≪≫ eqToIso (Functor.congr_obj (sliceSection_comp P e) b')⟩) hF
  have := (isGE_iff_hasChartBound c ((chartRestriction w).obj F) (n - s)).2
    (by rw [sub_sub_cancel]; exact h)
  obtain ⟨i⟩ := nonempty_chartModule_shift_iso w F d
  exact ((DerivedCategory.isGE_iff _ _).1 this d hd).of_iso i

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {c : FactorisationColour.{u + 1}} {s : ℤ}
  {F : StableHomotopy (isStableCategory_qcoh (ofFunctor (colourTuples X c)).deRham)}

/-- **The modules of a crystal with a bound** at the tuples that are smooth over the power of the
curve are zero in low degrees. -/
theorem isZero_chartModule_of_smoothTuple (hF : chartBounded (ofFunctor (colourTuples X c)) s F)
    (y : (ofFunctor (colourTuples X c)).obj)
    [Algebra.Smooth k ((ofFunctor (colourTuples X c)).p.obj y)]
    (hy : Smooth (tuple fun i : ULift.{u} c.Label => y.2.1 i.down).left)
    (hd : d < c.size + 1 - s) : IsZero ((chartModule y).obj (F⟦d⟧)) := by
  refine isZero_chartModule_of_forall fun p => ?_
  obtain ⟨V, hV, hc, z, g, m, hs, ⟨t⟩, hg, hp, hm⟩ := exists_tupleOpen y hy p
  have : Algebra.Smooth k ((ofFunctor (colourTuples X c)).p.obj (tupleOpen hV hc)) := hs
  have := smooth_of_hom g hg
  exact ⟨z, this, g, hg, hp, isZero_chartModule_of_hom m hm (isZero_chartModule_of_chartBounded
    (subsingleton_tupleOpen_hom hV hc) t hF (by push_cast; exact hd))⟩

end SatakeTheory.MainEquivalence
