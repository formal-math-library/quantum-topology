import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CrystalDegrees
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ChartFiniteness

/-!
# Crystals bounded above

The crystals whose complexes at points with smooth algebras have a common upper bound form a thick
subcategory.

## Main definition and results

* `SatakeTheory.Transforms.Crystals.isLE_pointComplex_ofStable_iff`: bounds of cohomology modules.
* `SatakeTheory.Transforms.Crystals.boundedAbove`: the thick subcategory.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated ZeroObject DerivedGeometry
open SatakeTheory.CoarseFunctor.Joint (chartCohomology)

namespace SatakeTheory.Transforms.Crystals

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {M N : Crystals X} {n : ℤ}

/-- Bounds of a crystal at a point, in terms of its cohomology modules. -/
theorem isLE_pointComplex_ofStable_iff
    {F : StableHomotopy (Prestack.isStableCategory_qcoh X.deRham)} {w : X.obj}
    [Algebra.Smooth k (X.p.obj w)] : ((pointComplex w).obj ((ofStable X).obj F)).IsLE n ↔
      ∀ i > n, IsZero ((chartCohomology w i).obj F) :=
  (DerivedCategory.isLE_iff _ n).trans (forall₂_congr fun i _ =>
    ((chartCohomology w i).mapIso ((ofStable X).asEquivalence.unitIso.app F)).isZero_iff.symm)

/-- Bounds of translates. -/
theorem IsLE.shift (h : M.IsLE n) (a : ℤ) : (M⟦a⟧).IsLE (n - a) := fun w _ =>
  (DerivedCategory.isLE_iff _ _).2 fun i hi => by
    obtain ⟨e⟩ := MainEquivalence.nonempty_chartCohomology_shift_iso w ((toStable X).obj M) a i
    exact ((DerivedCategory.isLE_iff _ n).1 (h w) (a + i) (by lia)).of_iso
      ((chartCohomology w i).mapIso (((toStable X).commShiftIso a).app M) ≪≫ e)

/-- Bounds of extensions. -/
theorem IsLE.of_distinguished {T : Triangle (Crystals X)} (hT : T ∈ distTriang _)
    (h₁ : T.obj₁.IsLE n) (h₃ : T.obj₃.IsLE n) : T.obj₂.IsLE n := fun w _ =>
  (DerivedCategory.isLE_iff _ _).2 fun i hi => ((chartCohomology w i).map_distinguished_exact _
    ((toStable X).map_distinguished T hT)).isZero_of_both_zeros
      (((DerivedCategory.isLE_iff _ n).1 (h₁ w) i hi).eq_of_src _ _)
      (((DerivedCategory.isLE_iff _ n).1 (h₃ w) i hi).eq_of_tgt _ _)

/-- Bounds of retracts. -/
theorem IsLE.of_retract (r : Retract M N) (h : N.IsLE n) : M.IsLE n := fun w _ =>
  (DerivedCategory.isLE_iff _ _).2 fun i hi => .of_mono (r.map (toStable X ⋙ chartCohomology w i)).i
    ((DerivedCategory.isLE_iff _ n).1 (h w) i hi)

variable (X) in
/-- Crystals **bounded above**. -/
def boundedAbove : ObjectProperty (Crystals X) := fun M => ∃ n, M.IsLE n

instance : (boundedAbove X).IsStableUnderRetracts where
  of_retract r := fun ⟨n, h⟩ => ⟨n, h.of_retract r⟩

instance : (boundedAbove X).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, 0, .of_isZero (isZero_zero _) 0⟩
  isStableUnderShiftBy a := ⟨fun _ ⟨n, h⟩ => ⟨n - a, h.shift a⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun _ hT ⟨m, h₁⟩ ⟨n, h₃⟩ => ⟨max m n, .of_distinguished hT
    (h₁.of_le (le_max_left _ _)) (h₃.of_le (le_max_right _ _))⟩

end SatakeTheory.Transforms.Crystals

end
