import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackZero
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalkInduced
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DerivedFibrePoint

/-!
# Points detect holonomic complexes

Over an algebraically closed field a bounded complex with holonomic cohomology on a smooth variety
is zero when its extraordinary inverse images at the rational points are zero; with biduality,
also when its inverse images are.

## Main results

* `ClassicalLanglands.ProperComparison.isZero_of_shriekPullback_at_points`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.isZero_of_holStar_at_points`
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry Opposite

noncomputable section

namespace SatakePackage.ClassicalLanglands.ProperComparison

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {X : SmoothVariety k}

/-- **Points detect holonomic complexes by extraordinary inverse images.** -/
theorem isZero_of_shriekPullback_at_points
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    (hL : holonomicComplexes X.obj L)
    (h : ∀ x : point ⟶ X, IsZero ((shriekPullback x.hom).obj L)) : IsZero L :=
  isZero_of_derivedTensor_at_points (constantsHom X.obj) (fun p => transferBimodule p)
    (fun p z _ hV _ c hz => ⟨transferStalkGenerator p z, isInducedRight_transferStalk p hV c hz⟩)
    hL fun p =>
      (isZero_shriekPullback_iff (X := (point (k := k)).obj) p L).1 (h (ObjectProperty.homMk p))

namespace HolonomicPreservation

variable (P : HolonomicPreservation.{w} k)

/-- With biduality, points detect holonomic complexes by inverse images. -/
theorem isZero_of_holStar_at_points
    (biduality : ∀ X : SmoothVariety k, 𝟭 (Hol.{w} X) ≅ (P.holDual X).rightOp ⋙ P.holDual X)
    {M : Hol.{w} X} (h : ∀ x : point ⟶ X, IsZero ((P.holStar x).obj M)) : IsZero M := by
  have hdual : ∀ {Y : SmoothVariety k} {N : Hol.{w} Y},
      IsZero ((P.holDual Y).obj (op N)) → IsZero N := fun {Y N} hN =>
    IsZero.of_iso ((P.holDual Y).map_isZero hN.op) ((biduality Y).app N)
  refine hdual (N := M) (IsZero.of_full_of_faithful_of_isZero (holonomicComplexes X.obj).ι _
    (isZero_of_shriekPullback_at_points (P.dual X _ M.property) fun x => ?_))
  exact (holonomicComplexes (point (k := k)).obj).ι.map_isZero
    (hdual (N := (P.holPull x).obj ((P.holDual X).obj (op M))) (h x))

end HolonomicPreservation

end SatakePackage.ClassicalLanglands.ProperComparison
