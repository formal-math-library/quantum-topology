import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.PointClasses

/-!
# Line bundles over the curve at a rational point

A crystal on the curve that is a line bundle is trivial at a rational point.  So half-twisted
sheaves over one label that differ by such a crystal have the same restriction to the affine
Grassmannian at the point.

## Main results

* `MainEquivalence.pullbackClass_point_eq_one_of_mul`: line bundles at points.
* `MainEquivalence.nonempty_fibreRestriction_iso_of_line`: the restrictions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory SatakeTheory SatakeTheory.LocalHecke
  SatakeTheory.Tori
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

/-- **Invertible connective classes with a connective inverse are trivial at points.** -/
theorem pullbackClass_point_eq_one_of_mul {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {l l' : SheafClasses Y} (h : l * l' = 1) (hl : l ∈ connectiveClasses Y)
    (hl' : l' ∈ connectiveClasses Y) (x : point k ⟶ Y) : pullbackClass x l = 1 := by
  obtain ⟨L, hL, rfl⟩ := hl
  obtain ⟨L', hL', rfl⟩ := hl'
  refine LanglandsSpectral.RK1.pullbackClass_point_eq_one ⟨hL, L', hL', ?_⟩ x
  obtain ⟨e, he, hce, h₀⟩ := isUnitVertex_structureSheaf Y
  refine ⟨(structureSheaf Y).1, (Operators.isTensorOf_pair_iff
    (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)).2 (sheafClass_eq_mul_iff.1
      ((sheafClass_structureSheaf Y).trans h.symm)), ?_⟩
  exact ⟨(QCohTensor Y : SSet.{u + 1}).δ 1 e, fun i => i.elim0, SSet.Edge.mk e rfl h₀, hce, he⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- The labelled point is constant on the affine Grassmannian at a rational point. -/
theorem exists_inclusion_comp_kindCurve : ∃ m : point k ⟶ LanglandsStatement.schemeDeRham X,
    ClassicalPrestack.deRhamMap (grassmannianGerbeAt.inclusion (H := H) x) ≫
      (ClassicalPrestack.deRhamMap (grassmannianChains hL 0) ≫ (chainsIso hL _).hom) ≫
        kindCurve hL true = toPoint _ ≫ m := by
  obtain ⟨s⟩ := nonempty_pointToBase k
  refine ⟨s ≫ ClassicalPrestack.deRhamMap (constantPoint x), ?_⟩
  have key {A B B' C : Prestack k} (e : B ≅ B') (f : A ⟶ B) (g : B ⟶ C) :
      (f ≫ e.hom) ≫ e.inv ≫ g = f ≫ g := by simp
  refine (congrArg (_ ≫ ·) (key (chainsIso hL _) _ _)).trans
    ((congrArg ClassicalPrestack.deRhamMap (inclusion_comp_curvePoint (H := H) hL x)).trans ?_)
  have h : ClassicalPrestack.deRhamMap (grassmannianGerbeAt (H := H) x).toFinal = toPoint _ ≫ s :=
    hom_deRham_base_ext _ _
  exact (congrArg (· ≫ ClassicalPrestack.deRhamMap (constantPoint x)) h).trans
    (Category.assoc _ _ _)

/-- **Sheaves that differ by a line bundle over the curve** have the same restriction to the affine
Grassmannian at a rational point. -/
theorem nonempty_fibreRestriction_iso_of_line [CharZero k]
    [InnerFibration (automorphicFamily.proj k H X)]
    {M M' : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌} {hM hM'}
    {hy : (twistedIndex k H X).obj (HomotopyCategory.mk M) =
      FactorisationOperad.single (heckeColour 0)}
    {hy' : (twistedIndex k H X).obj (HomotopyCategory.mk M') =
      FactorisationOperad.single (heckeColour 0)}
    {l : SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hl : ∀ m : point k ⟶ LanglandsStatement.schemeDeRham X, pullbackClass m l = 1)
    (h : crystalClass hL hy' (alone _) =
      pullbackClass (kindCurve hL true) l * crystalClass hL hy (alone _)) :
    Nonempty (hoObj (fibreRestriction M'.1 hM' x) ≅ hoObj (fibreRestriction M.1 hM x)) := by
  obtain ⟨m, hm⟩ := exists_inclusion_comp_kindCurve (H := H) hL x
  let f := ClassicalPrestack.deRhamMap (grassmannianGerbeAt.inclusion (H := H) x)
  let g := ClassicalPrestack.deRhamMap (grassmannianChains hL 0) ≫ (chainsIso hL _).hom
  have hc (M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌) (hM hy) :
      sheafClass (fibreRestriction M.1 hM x) =
        pullbackClass f (pullbackClass g (crystalClass hL hy (alone _))) :=
    (pullbackClass_sheafClass f _).symm.trans
      (congrArg _ (sheafClass_grassmannianRestriction hL M hM hy))
  have h₁ : pullbackClass f (pullbackClass g (pullbackClass (kindCurve hL true) l)) = 1 := by
    refine ((congrArg _ (pullbackClass_pullbackClass _ _ _)).trans
      (pullbackClass_pullbackClass _ _ _)).trans ?_
    refine (DFunLike.congr_fun (congrArg pullbackClass hm) l).trans ?_
    rw [← pullbackClass_pullbackClass, hl, map_one]
  refine sheafClass_eq_iff.1 ((hc M' hM' hy').trans (Eq.trans ?_ (hc M hM hy).symm))
  exact (congrArg (fun c => pullbackClass f (pullbackClass g c)) h).trans ((congrArg _
    (map_mul (pullbackClass g) _ _)).trans ((map_mul (pullbackClass f) _ _).trans
      ((congrArg (· * _) h₁).trans (one_mul _))))

end MainEquivalence

end
