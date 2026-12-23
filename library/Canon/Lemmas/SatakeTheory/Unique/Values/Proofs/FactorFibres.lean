import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalRetracts
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.WeightsIn

/-!
# Factors without fibres

Two half-twisted sheaves over one step restrict, at a rational point of an open of the curve, to the
simple crystals of two different weights.  If the product of the second with a crystal on the open
is a retract of the first over the open, then the crystal has no fibre at the point.

## Main results

* `SatakeTheory.isZeroVertex_or_nonempty_iso_of_retract`: retracts of simple perverse crystals.
* `SatakeTheory.LocalHecke.isZero_pullback_of_retract`: factors without fibres.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

section Simple

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  {F G : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **A retract of a simple perverse crystal** is zero or isomorphic to it. -/
theorem isZeroVertex_or_nonempty_iso_of_retract [IsAlgClosed k] (h : IsSimplePerverse X G)
    (r : Retract (hoObj F) (hoObj G)) : IsZeroVertex _ F ∨ Nonempty (hoObj F ≅ hoObj G) := by
  refine or_iff_not_imp_left.2 fun hz => ?_
  have := (h.2 F (isPerverse_of_retract r h.1) r.i fun w _ g g' hg => ?_).2 hz
  · exact ⟨asIso r.i⟩
  · have hg : g ≫ r.i = g' ≫ r.i := hg
    simpa using congrArg (· ≫ r.r) hg

end Simple

namespace LocalHecke

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {x : testScheme (CommAlgCat.of k k) ⟶ X} {l m : Λ →+ ℤ}
  {M N : (localHeckeSheaves k H X) _⦋0⦌} {hM hN}
  (hl : IsSimpleOfWeightAt P M hM x l) (hm : IsSimpleOfWeightAt P N hN x m) (hlm : l ≠ m)

include hH hl hm hlm

/-- A complex of vector spaces is acyclic if its product with a simple crystal of one weight is a
retract of the simple crystal of another weight. -/
theorem isZero_of_retract {K : (QCoh (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌}
    {E : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} (hK : sheafClass K =
      pullbackClass (toPoint _) (sheafClass E) * sheafClass (fibreRestriction N hN x))
    (r : Retract (hoObj K) (hoObj (fibreRestriction M hM x))) : IsZero (hoObj E) := by
  by_contra hE
  have := quasicategory_qcoh (grassmannianGerbeAt (H := H) x).deRham
  obtain hz | ⟨⟨e⟩⟩ := isZeroVertex_or_nonempty_iso_of_retract hl.2.1 r
  · exact hm.2.2.2.1 fun d y hy _ n => valueVanishes_of_sheafClass_mul_eq hE hK (fun n =>
      chartBounded.of_isZero (s := n + d - 1) (isZero_hoObj hz) d y hy n (by lia)) n
  let _ := P.dominanceOrder hH
  refine hlm (le_antisymm ?_ ?_)
  · exact dominanceLE_of_valueVanishes hH hl hm fun d y _ hv n => valueVanishes_of_retract
      (Retract.ofIso e.symm) (valueVanishes_of_sheafClass_eq_mul hK hv n)
  · exact dominanceLE_of_valueVanishes hH hm hl fun d y _ hv n =>
      valueVanishes_of_sheafClass_mul_eq hE hK (fun n => valueVanishes_of_retract
        (Retract.ofIso e) (hv n)) n

end

section Open

attribute [local instance] RK1.preadditive_hoSheaves

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {U : X.left.Opens}

/-- A rational point of an open of the curve factors through the point, and so does the map from
the affine Grassmannian at this point to the open. -/
theorem exists_pointIn {Y : Over (Spec (CommRingCat.of k))} (y : Y ⟶ openOver U) [IsIso Y.hom] :
    ∃ (x : testScheme (CommAlgCat.of k k) ⟶ X) (hx : Set.range x.left ⊆ U)
      (m : Prestack.point k ⟶ (CrystalPoint.schemePrestack (openOver U)).deRham),
      ClassicalPrestack.deRhamMap (fibreChainsIn (H := H) hL hx) ≫ curveIn hL U =
        Prestack.toPoint _ ≫ m ∧ (Prestack.schemeDeRham k).map y = Prestack.toPoint _ ≫ m := by
  have hT : IsTerminal Y := Over.mkIdTerminal.ofIso (Over.isoMk (asIso Y.hom)).symm
  let x' : testScheme (CommAlgCat.of k k) ⟶ openOver U := hT.from _ ≫ y
  have hx : Set.range (x' ≫ openι U).left ⊆ U :=
    fun _ ⟨z, hz⟩ => hz ▸ U.range_ι.le ⟨x'.left z, rfl⟩
  obtain ⟨s⟩ := nonempty_pointToBase k
  refine ⟨x' ≫ openι U, hx, s ≫ ClassicalPrestack.deRhamMap (constantPoint x'),
    fibreChainsIn_comp_curveIn hL hx s rfl, ?_⟩
  have h : ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map y) =
      (CrystalPoint.schemePrestack Y).toFinal.comp (constantPoint x') := by
    refine ClassicalPrestack.ext_of_valueAt fun A => ?_
    have h₁ : A.2 = testHom (CommAlgCat.ofHom (Algebra.ofId k A.1)) ≫ hT.from _ := hT.hom_ext _ _
    let F := (Scheme.schemePoints (CommRingCat.of k)).obj (openOver U)
    let a : F.obj A.1 := A.2 ≫ y
    let b : F.obj A.1 := constantValue x' A.1
    have h₂ : a = b := (congrArg (· ≫ y) h₁).trans (Category.assoc _ _ _)
    exact (Functor.map_id_apply F A.1 a).trans (h₂.trans (Functor.map_id_apply F A.1 b).symm)
  exact (congrArg ClassicalPrestack.deRhamMap h).trans
    ((congrArg (· ≫ ClassicalPrestack.deRhamMap (constantPoint x'))
      (hom_deRham_base_ext (ClassicalPrestack.deRhamMap (CrystalPoint.schemePrestack Y).toFinal)
        (Prestack.toPoint _ ≫ s))).trans (Category.assoc _ _ _))

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l m : Λ →+ ℤ}
  {M N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌} {hM hN hM' hN'}

include hH in
/-- **Factors without fibres.**  If a product of the half-twisted sheaf of weight `m` with a crystal
on the open is a retract of the half-twisted sheaf of another weight, then the crystal has no fibres
at the rational points. -/
theorem isZero_pullback_of_retract (hlm : l ≠ m)
    (hl : ∀ x : testScheme (CommAlgCat.of k k) ⟶ X, IsSimpleOfWeightAt P M.1 hM x l)
    (hm : ∀ x : testScheme (CommAlgCat.of k k) ⟶ X, IsSimpleOfWeightAt P N.1 hN x m)
    {K : HoCrystals (chainsIn hL U)}
    {A : (QCoh (CrystalPoint.schemePrestack (openOver U)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K.as.as = pullbackClass (curveIn hL U) (sheafClass A) *
      sheafClass ((crystalsIn hL U).obj ⟨HomotopyCategory.mk N, hN'⟩).as.as)
    (r : Retract K ((crystalsIn hL U).obj ⟨HomotopyCategory.mk M, hM'⟩))
    {Y : Over (Spec (CommRingCat.of k))} (y : Y ⟶ openOver U) [IsIso Y.hom] :
    IsZero ((hoFunctor.map (underlyingPullback ((schemeDeRham k).map y))).toFunctor.obj
      (hoObj A)) := by
  obtain ⟨x, hx, p, h₁, h₂⟩ := exists_pointIn hL y
  let E : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌ := (underlyingPullback p).app _ A
  have hE : sheafClass E = pullbackClass p (sheafClass A) := (pullbackClass_sheafClass _ _).symm
  obtain ⟨e⟩ := sheafClass_eq_iff.1 (sheafClass_fibreRestriction hL hx M hM hM')
  have hz : IsZero (hoObj E) := by
    refine isZero_of_retract hH (hl x) (hm x) hlm
      (K := ((hoPullback (fibreChainsIn hL hx)).obj K).as.as) ?_
      ((r.map (hoPullback (fibreChainsIn hL hx))).trans (Retract.ofIso e.symm))
    have h := congrArg (pullbackClass (ClassicalPrestack.deRhamMap (fibreChainsIn hL hx))) hK
    rw [map_mul, pullbackClass_pullbackClass, h₁, ← pullbackClass_pullbackClass, ← hE] at h
    exact (pullbackClass_sheafClass _ _).symm.trans (h.trans (congrArg _
      ((pullbackClass_sheafClass _ _).trans (sheafClass_fibreRestriction hL hx N hN hN').symm)))
  have := RK1.additive_hoPullback (toPoint (CrystalPoint.schemePrestack Y).deRham)
  have h := (hoFunctor.map (underlyingPullback (toPoint
    (CrystalPoint.schemePrestack Y).deRham))).toFunctor.map_isZero hz
  rw [h₂]
  exact (congrArg (fun B => IsZero (hoObj B))
    (underlyingPullback_underlyingPullback (toPoint _) p A)).mp h

end Open

end LocalHecke

end SatakeTheory
