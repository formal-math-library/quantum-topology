import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductClosedPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperBaseChange

/-!
# The point of a derived point

The slice under the point of a derived point `O` has the points of the base, by a trivial
fibration.  So it has a point over the ground field, and the closed point of `O × A` has the
sheaves of `A`.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.exists_point_base`
* `LanglandsSpectral.RankOne.DerivedPoint.isEquivalence_closedPoint_prodFst`
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)

/-- The slice under the point has a point, whose pullback is an equivalence. -/
theorem exists_point_base :
    ∃ s : Prestack.point k ⟶ D.base, InfinityCat.IsEquivalence (underlyingPullback s) := by
  have : Mono (initial.to (Prestack.point k).points) :=
    InitialMonoClass.isInitial_mono_from _ initialIsInitial
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono D.rlp_monomorphisms_base_proj
    (initial.to (Prestack.point k).points) (initial.to _) (Prestack.point k).proj
    (initialIsInitial.hom_ext _ _)
  let s : Prestack.point k ⟶ D.base := ObjectProperty.homMk (Over.homMk l hl)
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have : Quasicategory (QCoh (Prestack.point k) : SSet.{u + 1}) :=
    (isStableCategory_qcoh (Prestack.point k)).quasicategory
  exact ⟨s, isEquivalence_underlyingPullback_of_retraction (toPoint_ext (s ≫ toPoint D.base) (𝟙 _))
    (isEquivalence_underlyingPullback_of_rlp _ D.rlp_monomorphisms_base_proj)⟩

/-- The closed point of `O × A` has the sheaves of `A`. -/
theorem isEquivalence_closedPoint_prodFst (A : Prestack k) :
    InfinityCat.IsEquivalence
      (underlyingPullback (D.incl (Prestack.prod.fst O A) ≫ Prestack.prod.snd O A)) := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := hm.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have h₁ : IsPullback (Hom.points (Prestack.prod.fst O A)) (Hom.points (Prestack.prod.snd O A))
    O.proj A.proj :=
    IsPullback.of_hasPullback O.proj A.proj
  have h₂ : IsPullback (Hom.points (D.toBase (Prestack.prod.fst O A)))
      (Hom.points (D.incl (Prestack.prod.fst O A) ≫ Prestack.prod.snd O A)) D.base.proj A.proj := by
    convert (D.isPullback (Prestack.prod.fst O A)).paste_vert h₁ using 1
    · rfl
    · exact (Hom.points_proj D.baseIncl).symm
  exact isEquivalence_underlyingPullback_of_rlp _
    (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp) h₂
      D.rlp_monomorphisms_base_proj)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
