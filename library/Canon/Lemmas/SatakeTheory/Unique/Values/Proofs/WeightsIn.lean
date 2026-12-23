import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FibreChains
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SupportWeights
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.VanishingProducts

/-!
# Weights of half-twisted sheaves over an open of the curve

Two half-twisted sheaves over one step restrict, at a rational point of an open of the curve, to
simple crystals of two weights.  If the crystal of the first over the open is a retract of a product
of that of the second with a class of the open, then its weight is the lower one; if it is such a
product, then the weight of the second lies below it as well.

## Main results

* `SatakeTheory.LocalHecke.dominanceLE_of_retract`
* `SatakeTheory.LocalHecke.dominanceLE_of_class`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {U : X.left.Opens}
  {x : testScheme (CommAlgCat.of k k) ⟶ X} (hx : Set.range x.left ⊆ U) {l m : Λ →+ ℤ}
  {M N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌} {hM hN}
  (hl : IsSimpleOfWeightAt P M.1 hM x l) (hm : IsSimpleOfWeightAt P N.1 hN x m) {hM' hN'}
  {c : SheafClasses (CrystalPoint.schemePrestack (openOver U)).deRham}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  [InnerFibration (automorphicFamily.proj k H X)] in
variable (c) in
/-- A product with a class of the open is, on the affine Grassmannian at a rational point of it, a
product with a complex of vector spaces. -/
theorem exists_fibreProduct :
    ∃ E : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌, ∀ A B : HoCrystals (chainsIn (H := H) hL U),
      sheafClass A.as.as = pullbackClass (curveIn hL U) c * sheafClass B.as.as →
        sheafClass ((hoPullback (fibreChainsIn hL hx)).obj A).as.as =
          pullbackClass (toPoint _) (sheafClass E) *
            sheafClass ((hoPullback (fibreChainsIn hL hx)).obj B).as.as := by
  obtain ⟨m, hm⟩ := exists_fibreChainsIn_comp_curveIn (H := H) hL hx
  obtain ⟨E, hE⟩ := exists_sheafClass_eq (pullbackClass m c)
  refine ⟨E, fun A B h => ?_⟩
  have h' := congrArg (pullbackClass (ClassicalPrestack.deRhamMap (fibreChainsIn hL hx))) h
  rw [map_mul, pullbackClass_pullbackClass, hm, ← pullbackClass_pullbackClass, ← hE] at h'
  exact (pullbackClass_sheafClass _ _).symm.trans (h'.trans
    (congrArg _ (pullbackClass_sheafClass _ _)))

include hH hx hl hm

/-- **Retracts of products have lower weights.** -/
theorem dominanceLE_of_retract {K : HoCrystals (chainsIn hL U)}
    (hK : sheafClass K.as.as = pullbackClass (curveIn hL U) c *
      sheafClass ((crystalsIn hL U).obj ⟨HomotopyCategory.mk N, hN'⟩).as.as)
    {i : (crystalsIn hL U).obj ⟨HomotopyCategory.mk M, hM'⟩ ⟶ K}
    {r : K ⟶ (crystalsIn hL U).obj ⟨HomotopyCategory.mk M, hM'⟩} (h : i ≫ r = 𝟙 _) :
    P.DominanceLE l m := by
  obtain ⟨E, hE⟩ := exists_fibreProduct hL hx c
  obtain ⟨e⟩ := sheafClass_eq_iff.1 (sheafClass_fibreRestriction hL hx M hM hM')
  obtain ⟨e'⟩ := sheafClass_eq_iff.1 (sheafClass_fibreRestriction hL hx N hN hN')
  exact dominanceLE_of_valueVanishes hH hl hm fun d y _ hv n => valueVanishes_of_retract
    ((Retract.ofIso e).trans (Retract.map ⟨i, r, h⟩ (hoPullback (fibreChainsIn hL hx))))
      (valueVanishes_of_sheafClass_eq_mul (hE K _ hK)
        (fun n => valueVanishes_of_retract (.ofIso e'.symm) (hv n)) n)

attribute [local instance] RK1.preadditive_hoSheaves

/-- **Products have higher weights.** -/
theorem dominanceLE_of_class
    (h : sheafClass ((crystalsIn hL U).obj ⟨HomotopyCategory.mk M, hM'⟩).as.as =
      pullbackClass (curveIn hL U) c *
        sheafClass ((crystalsIn hL U).obj ⟨HomotopyCategory.mk N, hN'⟩).as.as) :
    P.DominanceLE m l := by
  obtain ⟨E, hE⟩ := exists_fibreProduct hL hx c
  have h := (sheafClass_fibreRestriction hL hx M hM hM').trans ((hE _ _ h).trans
    (congrArg _ (sheafClass_fibreRestriction hL hx N hN hN').symm))
  refine dominanceLE_of_valueVanishes hH hm hl fun d y _ hv n =>
    valueVanishes_of_sheafClass_mul_eq (fun hz => hl.2.2.2.1 fun d y hy _ n => ?_) h hv n
  have := RK1.additive_hoPullback (toPoint (grassmannianGerbeAt (H := H) x).deRham)
  exact valueVanishes_of_sheafClass_eq_mul (h.trans ((mul_comm _ _).trans
    (congrArg _ (pullbackClass_sheafClass _ _)))) (fun n => chartBounded.of_isZero
      (s := n + d - 1) (A := hoObj _)
        ((hoFunctor.map (underlyingPullback _)).toFunctor.map_isZero hz) d y hy n (by lia)) n

end SatakeTheory.LocalHecke

end
