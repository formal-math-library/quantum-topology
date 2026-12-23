import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekAssembly
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Crystals on charts that vanish on a part of a prestack

Let `U` be a class of points of a prestack in groupoids. The crystals on the affine scheme of a
point whose restrictions to the points of `U` smooth over it are zero form a class, which inverse
image along smooth maps of points keeps.

## Main definitions

* `SatakeTheory.MainEquivalence.vanishingOn`: the class.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback
  preservesSmallColimits_underlyingPullback_field underlyingPullback_comp)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (U : ObjectProperty X.obj)

/-- Inverse image of crystals along a map of points. -/
abbrev pointPullback {b c : X.obj} (f : b ⟶ c) :
    StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b))) ⥤
      StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec c))) :=
  StableHomotopy.map _ _ (underlyingPullback (pointMap f))

/-- The crystals on the affine scheme of a point that are zero at the points of `U` smooth over
it. -/
def vanishingOn (b : X.obj) :
    ObjectProperty (StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b)))) :=
  fun M => ∀ (c : X.obj) (f : b ⟶ c), smoothPointMaps X f → U c → IsZero ((pointPullback f).obj M)

instance (b : X.obj) : (vanishingOn U b).IsClosedUnderIsomorphisms :=
  ⟨fun i h c f hf hc => (h c f hf hc).of_iso ((pointPullback f).mapIso i).symm⟩

instance (b : X.obj) : (vanishingOn U b).IsStableUnderShift ℤ := ⟨fun n => ⟨fun M h c f hf hc => by
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field (pointMap f))
  exact ((shiftFunctor _ n).map_isZero (h c f hf hc)).of_iso
    (((pointPullback f).commShiftIso n).app M)⟩⟩

variable {U}

/-- Inverse image along smooth maps keeps the crystals that vanish on a class of points. -/
theorem vanishingOn_pointPullback {b c : X.obj} {f : b ⟶ c} (hf : smoothPointMaps X f)
    {M : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b)))}
    (hM : vanishingOn U b M) : vanishingOn U c ((pointPullback f).obj M) := fun d g hg hd => by
  have h : pointPullback (f ≫ g) = pointPullback f ⋙ pointPullback g := by
    refine Eq.trans ?_ (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _)
    rw [← underlyingPullback_comp, ← pointMap_comp]
  have := (isMultiplicative_smoothPointMaps X).1
  exact Functor.congr_obj h M ▸ hM d (f ≫ g) ((smoothPointMaps X).comp_mem _ _ hf hg) hd

end SatakeTheory.MainEquivalence

end
