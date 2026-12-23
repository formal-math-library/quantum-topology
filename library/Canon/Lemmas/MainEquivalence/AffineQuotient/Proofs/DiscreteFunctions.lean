import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FibreValues
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.GluedShifts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PointParts

/-!
# The functions of a quotient stack are in degree zero

The functions of the quotient stack of `Spec R` by a group, pushed forward to the classifying stack
of the group, are a module at the trivial torsor: that of `R`.  They have no other homology there.

## Main results

* `MainEquivalence.IsAffineQuotient.homologyVanishes_functions`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.TrivialTorsors SatakeTheory SatakeTheory.DerivedFoundations SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra commShiftHoPull

variable {k H R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints BG : SSet.{u + 1})}

/-- The homology of a sheaf at a dg point, on the pair and on the tuple of its value. -/
theorem homologyVanishes_sheafPair_iff {Y : Prestack k} (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (q : ℤ) :
    (sheafPair F y).module.toDGModule.HomologyVanishes q ↔
      ∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes q := by
  rw [← tuple_sheafPair]
  exact ⟨fun h _ => h, fun h => h 0⟩

/-- The homology of shifts of a sheaf at a dg point. -/
theorem homologyVanishes_sheafPair_shift_iff {Y : Prestack k}
    (M : StableHomotopy (isStableCategory_qcoh Y)) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (q : ℤ) :
    (sheafPair (M⟦-q⟧).as.as y).module.toDGModule.HomologyVanishes 0 ↔
      (sheafPair M.as.as y).module.toDGModule.HomologyVanishes q := by
  let := suspensionHasShift (isStableCategory_qcoh Y)
  have h := LanglandsSpectral.homologyVanishes_valueTuple_shift_iff
    (suspensionShiftIso (isStableCategory_qcoh Y)) M y (-q) 0
  rw [zero_sub, neg_neg] at h
  exact (homologyVanishes_sheafPair_iff _ y 0).trans
    (h.trans (homologyVanishes_sheafPair_iff _ y q).symm)

/-- The functions of the quotient stack, pushed forward, have homology in degree zero alone at the
trivial torsor. -/
theorem IsAffineQuotient.homologyVanishes_functions (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s)
    {N : StableHomotopy (isStableCategory_qcoh BG)} {θ : (hoPull f).obj N ⟶ unitObject Z}
    (hθ : ∀ M, Function.Bijective fun φ : M ⟶ N => (hoPull f).map φ ≫ θ) {q : ℤ} (hq : q ≠ 0) :
    (sheafPair N.as.as (s.app (op ⦋0⦌)
      (nerveEquiv.symm (origin k H)))).module.toDGModule.HomologyVanishes q := by
  obtain ⟨σ, hσ, hσ', hv⟩ := h.exists_bijective_valueAlong hη hs
  have ha : (dgPoints.algebra Z).app (op ⦋0⦌) (σ.app (op ⦋0⦌) (nerveEquiv.symm
      ((affineAction c).atlasFunctor.obj (tautologicalPoint c)))) =
        algebraVertex (resolvedObj k (.of k R)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hσ'.1 (op ⦋0⦌)) _).trans
      (algebraVertex_algebraOf ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm (.of k R)))).symm
  have hb := hv _ (Tori.bijective_shift_of_couniversal (hoPull f) hθ (-q))
  refine (homologyVanishes_sheafPair_shift_iff N _ q).1
    ((DGModule.homologyVanishes_iff_subsingleton 0).2 (@Function.Injective.subsingleton _ _ _ hb.1
      ((DGModule.homologyVanishes_iff_subsingleton 0).1
        ((homologyVanishes_sheafPair_shift_iff (unitObject Z) _ q).2
          ((homologyVanishes_sheafPair_iff (structureSheaf Z) _ q).2 fun a => ?_)))))
  rcases hq.lt_or_gt with hq | hq
  · exact homologyVanishes_structureSheaf_of_neg Z _ hq a
  · exact Tori.homologyVanishes_structureSheaf ha a hq

end MainEquivalence

end
