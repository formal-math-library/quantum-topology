import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.QCohSmall.Proofs.QCohSmall
import Canon.Lemmas.SatakeTheory.RankOne.Proofs.ReducedPaths

/-!
# Presentable categories of D-modules on schemes

The points of a separated scheme locally of finite type over a field descend to subalgebras of
finite type, uniquely over reduced algebras.  So the sheaves on the de Rham prestack of the scheme
form a presentable infinity-category with small mapping spaces, as the right adjoints of pullback
along an atlas by the scheme ask.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `DerivedGeometry.ClassicalPrestack.hasSmallFillers_qcoh_deRham`
* `LanglandsStatement.RankOne.exists_isPresentable_qcoh_deRham_schemePrestack`
* `LanglandsStatement.RankOne.hasSmallFillers_qcoh_deRham_schemePrestack`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **Sheaves on a de Rham prestack have small mapping spaces.** -/
theorem hasSmallFillers_qcoh_deRham (N : ClassicalPrestack k)
    (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
    (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
      N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
        IsContractible (Eventual.conePoints N.pointsProjection
          (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y)) :
    HasSmallFillers.{u} (Prestack.QCoh N.deRham : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨C, _, hC, s, hs⟩ := N.exists_small_descends_deRham hN hpath
    (hM.1.of_isPullback isPullback_moduleOneProj)
  exact Prestack.hasSmallFillers_qcoh_of_descends hM.1
    (fun v => HasSmallFillers.of_iso (fibreIsoOfIsPullback isPullback_moduleOneProj v)
      (hasSmallFillers_fibre_moduleFamilyProj v)) N.deRham hC s hs

/-- **Sheaves on a de Rham prestack have small mapping spaces** if the paths of points over the
indices of reduced algebras are contractible. -/
theorem hasSmallFillers_qcoh_deRham_of_reduced (N : ClassicalPrestack k)
    (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
    (h : ∀ (A : CommAlgCat.{u} k) [_root_.IsReduced A] {y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌},
      N.pointsProjection.app _ y = nerveEquiv.symm A →
        IsContractible (Eventual.conePoints N.pointsProjection
          (nerveCocone (ReducedPoints.indexForgetCocone A)) y)) :
    HasSmallFillers.{u} (Prestack.QCoh N.deRham : SSet.{u + 1}) :=
  N.hasSmallFillers_qcoh_deRham hN fun S _ hy => h (ReducedPoints.sliceTarget S) hy

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne
open _root_.DerivedGeometry ClassicalLanglands

variable {k : Type u} [Field k] (W : Over (Spec (CommRingCat.of k)))

/-- The points of a scheme over an algebra form an essentially small groupoid. -/
theorem essentiallySmall_fiber_schemePrestack (R : CommAlgCat.{u} k) :
    EssentiallySmall.{u} ((schemePrestack W).p.Fiber R) := by
  have hl : LocallySmall.{u} ((schemePrestack W).p.Fiber R) := ⟨fun a b =>
    small_of_injective (β := a.1.1 ⟶ b.1.1) (f := fun f => f.1.val)
      fun f g h => Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _ h)⟩
  have hs : Small.{u} (Skeleton ((schemePrestack W).p.Fiber R)) :=
    small_of_surjective
      (f := fun x : ((Scheme.schemePoints (CommRingCat.of k)).obj W).obj R =>
        (toSkeleton (Functor.Fiber.mk (p := (schemePrestack W).p) (a := ⟨R, x⟩) (S := R) rfl) :
          Skeleton ((schemePrestack W).p.Fiber R))) fun z => by
      obtain ⟨⟨⟨A, x⟩, hA⟩, rfl⟩ := Quotient.mk_surjective z
      obtain rfl : A = R := hA
      exact ⟨x, rfl⟩
  exact (essentiallySmall_iff _).2 ⟨hs, hl⟩

variable [LocallyOfFiniteType W.hom] [IsSeparated W.hom]

/-- The paths of points of a scheme over the indices of a reduced algebra are contractible. -/
theorem isContractible_conePoints_schemePrestack (A : CommAlgCat.{u} k) [_root_.IsReduced A]
    {y : (schemePrestack W).points _⦋0⦌}
    (hy : (schemePrestack W).pointsProjection.app _ y = nerveEquiv.symm A) :
    IsContractible (Eventual.conePoints (schemePrestack W).pointsProjection
      (nerveCocone (ReducedPoints.indexForgetCocone A)) y) :=
  ReducedPoints.isContractible_conePoints_of_descends (Prestack.algebraPoints W) A
    (ReducedPoints.exists_algebraPoints_descends W A)
    (ReducedPoints.injective_algebraPoints_map W A) hy

variable [CharZero k]

/-- **D-modules on a separated scheme locally of finite type form a presentable
infinity-category.** -/
theorem exists_isPresentable_qcoh_deRham_schemePrestack :
    ∃ h : Quasicategory (Prestack.QCoh (schemePrestack W).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u}
        (Prestack.QCoh (schemePrestack W).deRham : SSet.{u + 1}) h :=
  SatakeTheory.RankOne.exists_isPresentable_qcoh_deRham_of_reduced (schemePrestack W)
    (essentiallySmall_fiber_schemePrestack W)
    fun A _ _ hy => isContractible_conePoints_schemePrestack W A hy

/-- **D-modules on a separated scheme locally of finite type have small mapping spaces.** -/
theorem hasSmallFillers_qcoh_deRham_schemePrestack :
    HasSmallFillers.{u} (Prestack.QCoh (schemePrestack W).deRham : SSet.{u + 1}) :=
  (schemePrestack W).hasSmallFillers_qcoh_deRham_of_reduced
    (essentiallySmall_fiber_schemePrestack W)
    fun A _ _ hy => isContractible_conePoints_schemePrestack W A hy

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
