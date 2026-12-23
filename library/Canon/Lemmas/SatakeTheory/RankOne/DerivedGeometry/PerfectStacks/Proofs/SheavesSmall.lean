import Canon.Lemmas.DerivedGeometry.AffineMorphism.OpenIntersection
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.QCohSmall.Proofs.QCohSmall

/-!
# Quasi-coherent sheaves on a stack with affine diagonal have small mapping spaces

On a stack with affine diagonal and finitely many affine opens containing the points with values
in fields, the intersections of these opens are affine, so sheaves over each are modules over one
algebra.  Descent along the cover makes the mapping spaces of sheaves essentially small, without
finiteness conditions on the algebras.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.exists_small_homSpace_qcoh`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.MarkedPair
open InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- Sheaves on a stack with affine diagonal and a finite affine cover have essentially small
mapping spaces, when modules descend along basic covers. -/
theorem exists_small_homSpace_qcoh {Z : Prestack k}
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdesc : ∀ (s : (DGAlgebra k) _⦋0⦌) (n : ℕ)
        (f : Fin n → pointRing (piZeroDG k) (𝟙 (DGAlgebra k)) s),
      Ideal.span (Set.range f) = ⊤ → Descends (moduleFamilyProj k) (sliceEnd s ≫ atOne k)
        (InfinityCat.fullSubcomplex (LeftLocalization.slice s) (unitArrows (piZeroDG k) f)).ι)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj)
    (hdiag : HasAffineDiagonal Z.proj) (a b : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    ∃ (S : SSet.{u + 1}) (_ : ∀ n, Small.{u} (S.obj n))
      (f : S ⟶ SSet.homSpace (Prestack.QCoh Z : SSet.{u + 1}) a b), SSet.IsWeakEquivalence f := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := innerFibration_moduleFamilyProj k
  have : Quasicategory (Prestack.dgPoints Z : SSet.{u + 1}) :=
    have := (Prestack.leftFibrations_algebra Z).innerFibration
    quasicategory_of_innerFibration (Prestack.dgPoints.algebra Z)
  have := Prestack.quasicategory_qcoh Z
  refine HasSmallFillers.locallySmall ?_ a b
  refine Prestack.hasSmallFillers_qcoh_of_sectionsOver ?_
  obtain ⟨n, c, P, hP, hmem⟩ := Prestack.exists_dg_affine_cover hT hcov
  refine Prestack.hasSmallFillers_sectionsOver_dgPoints_of_class hT hdesc (fun i => (hP i).1) hmem
    {V | (∀ x y, SSet.Edge x y → x ∈ V → y ∈ V) ∧
      ∃ e : (InfinityCat.fullSubcomplex (Prestack.dgPoints Z : SSet.{u + 1}) V :
        SSet.{u + 1}) _⦋0⦌, IsStronglyInitial e}
    (fun V hV a b e ha => hV.1 a b e ha)
    (fun V ⟨hV, e, he⟩ V' ⟨hV', e', he'⟩ =>
      ⟨fun x y g h => ⟨hV x y g h.1, hV' x y g h.2⟩,
        exists_isStronglyInitial_inter (Prestack.isAffineMorphism_forget_dgPoints hT hdiag)
          hV he hV' he'⟩)
    (fun V ⟨_, e, he⟩ => ?_) (fun i => ?_)
  · refine hasSmallFillers_sectionsOver_of_isStronglyInitial
      (isCoCartesianFamily_moduleFamilyProj k).1 he ?_
    have h : ((InfinityCat.fullSubcomplex (Prestack.dgPoints Z : SSet.{u + 1}) V).ι ≫
        Prestack.dgPoints.algebra Z ≫ atOne k).app (op ⦋0⦌) e =
          ((Prestack.dgPoints.algebra Z).app _ e.1, NFin.pt.{u + 1} 1) :=
      Prod.ext rfl (const_app_zero (NFin.pt.{u + 1} 1) ((Prestack.dgPoints.algebra Z).app _ e.1))
    rw [h]
    exact hasSmallFillers_fibre_moduleFamilyProj _
  · obtain ⟨hy, hinit⟩ := (hP i).2
    obtain ⟨hyQ, hinitQ⟩ := Prestack.isStronglyInitial_dgPoints_of_open hT (hP i).1 hy hinit
    exact ⟨fun x y g h => (IsZariskiOpen.dgPoints (hP i).1).mem_of_edge g h, _, hinitQ⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
