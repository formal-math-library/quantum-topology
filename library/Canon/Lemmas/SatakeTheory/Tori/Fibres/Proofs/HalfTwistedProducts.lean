import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TwistedPullback
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ActingTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BundleObjects
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TwistedExterior
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleParts

/-!
# Exterior products of half-twisted crystals with crystals on tuples of points

A crystal on the tuples of points and a half-twisted crystal on the bundles have a half-twisted
exterior product on the bundles with a tuple of points.

## Main results

* `SatakeTheory.Tori.sheafClass_twistedPullback`: the classes of tensor products with a sheaf.
* `SatakeTheory.Tori.exists_exteriorProducts`: the exterior products.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

attribute [local instance low] CommRingCat.instCommRingObjForgetRingHomCarrier

namespace SatakeTheory.Tori

/-- The tuple of a rooted bundle with a tuple is that at which colours act. -/
theorem actingTuple_eq_tuplePart {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ) :
    actingTuple L id = tuplePart (X := X) (squareRootGerbe L) (Labels.{u} n) :=
  congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (tuplesDiagonal_id X)).trans (Category.comp_id _))

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- The class of the tensor product of a pullback with a sheaf. -/
theorem sheafClass_twistedPullback {Y D : Prestack k} (f : Y ⟶ D)
    {T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hT : (qcohMonoidal hq Y).IsTensorProduct T) (O : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (N : (QCoh D : SSet.{u + 1}) _⦋0⦌) : sheafClass ((twistedPullback hq f T O).hom.app _ N) =
      pullbackClass f (sheafClass N) * sheafClass O := by
  obtain ⟨i⟩ := Operators.nonempty_tensor_objColour_iso (C := qcohMonoidal hq Y) hT (fst _ _)
    (snd _ _) ((underlyingPullback f).app _ N, O)
  rw [pullbackClass_sheafClass]
  exact (congrArg (fun z => sheafClass (T.app _ ((underlyingPullback f).app _ N, z)))
    (const_app_zero O ((underlyingPullback f).app _ N))).trans
      ((CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.symm⟩).trans
        (Skeleton.toSkeleton_tensorObj _ _))

/-- **The exterior products of a half-twisted crystal on bundles** with crystals on tuples of points
are half-twisted. -/
theorem exists_exteriorProducts {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
    (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) (n : ℕ) {T}
    (hT : (qcohMonoidal hq (rootedTuples L (n + 1)).deRham).IsTensorProduct T) :
    ∃ κ : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶
        (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}),
      κ ≫ (halfTwistedProd L _).ι = (twistedPullback hq (actingTuple L id) T
        ((halfTwistedFst L (pointsStack X (Labels.{u} n))).app _ A).1).hom := by
  refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun V => (vertex_mem_fullSubcomplex_iff _).1
    (mem_halfTwistedProd_of_sheafClass L _ A.2 ((underlyingPullback (stackTuples X _ ≫
      tuplesDiagonal X (ULift.map id))).app _ V) ?_)), Subcomplex.lift_ι _ _⟩
  refine (sheafClass_twistedPullback _ hT _ _).trans ((mul_comm _ _).trans (congrArg₂ (· * ·)
    (pullbackClass_sheafClass _ _).symm ?_))
  rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass]
  rfl

end SatakeTheory.Tori

end
