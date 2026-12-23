import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeTwistRestricts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BundleObjects
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NegatedProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleParts

/-!
# Tensor products of half-twisted crystals with crystals on the tuples of points

On the product of a stack with the tuples of points the tensor products of half-twisted crystals
with crystals on the tuples are half-twisted.

## Main results

* `SatakeTheory.Tori.mem_halfTwistedProd_tuplePart`: tensor products.
* `SatakeTheory.Tori.sheafClass_lift_tensor`: classes of tensor products.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack LanglandsStatement
  InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory
  AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

/-- **The tensor product of a half-twisted crystal with a crystal on the second factor is
half-twisted.** -/
theorem mem_halfTwistedProd_mul {B : ClassicalPrestack k} (L : StackLine B)
    (T : ClassicalPrestack k) {N M : (QCoh ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : N ∈ (halfTwistedProd L T).obj (op ⦋0⦌)) (K : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌)
    (hM : sheafClass M = sheafClass N * pullbackClass (ClassicalPrestack.deRhamMap
      (X := (squareRootGerbe L).prod T) (fiberProductSnd _ _)) (sheafClass K)) :
    M ∈ (halfTwistedProd L T).obj (op ⦋0⦌) :=
  (vertex_mem_fullSubcomplex_iff M).2 (isNegatedBy_mul
    (LanglandsSpectral.prodNegCentre (k := .of k) L T)
    (LanglandsSpectral.prodNegCentre_mul_self (k := .of k) L T) (fiberProductSnd _ _)
    (fun _ => rfl) ((vertex_mem_fullSubcomplex_iff _).1 hN) K hM)

/-- Half-twisted crystals may be tensored with crystals at the tuple. -/
theorem mem_halfTwistedProd_tuplePart {X : Over (Spec (CommRingCat.of k))}
    {B : ClassicalPrestack k} {L : StackLine B} {ι : Type u} {N M}
    (hN : N ∈ (halfTwistedProd L (pointsStack X ι)).obj (op ⦋0⦌))
    (V : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌) (hM : sheafClass M =
      sheafClass N * pullbackClass (tuplePart (squareRootGerbe L) ι) (sheafClass V)) :
    M ∈ (halfTwistedProd L (pointsStack X ι)).obj (op ⦋0⦌) := by
  obtain ⟨V', hV⟩ := exists_sheafClass_eq (pullbackClass (stackTuples X ι) (sheafClass V))
  refine mem_halfTwistedProd_mul L _ hN V' (hM.trans ?_)
  rw [hV, pullbackClass_pullbackClass, tuplePart]

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- The class of a tensor product of families. -/
theorem sheafClass_lift_tensor {X : Prestack k} {K : SSet.{u + 1}}
    {T : (QCoh X : SSet.{u + 1}) ⊗ (QCoh X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
    (hT : (qcohMonoidal hq X).IsTensorProduct T) (P Q : K ⟶ (QCoh X : SSet.{u + 1}))
    (v : K _⦋0⦌) :
    sheafClass ((lift P Q ≫ T).app _ v) = sheafClass (P.app _ v) * sheafClass (Q.app _ v) := by
  obtain ⟨i⟩ := nonempty_tensor_objColour_iso hT P Q v
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.symm⟩).trans
    (Skeleton.toSkeleton_tensorObj _ _)

end SatakeTheory.Tori

end
