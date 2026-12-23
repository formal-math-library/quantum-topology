import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.AffinePushforwardHomology
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.DerivedGeometry.DGModule.LaurentModel
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothWeakPushout
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.DetectChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.AffineBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorRetract

/-!
# Pushforward from a torsor keeps bounds

The fibres of a torsor of a smooth affine group over field points are Noetherian and have no higher
homology.  So the pushforward of a sheaf with a bound at field points has the same bound.

## Main results

* `SatakeTheory.CoarseFunctor.fieldBound_of_couniversal_smooth`: smooth affine left fibrations.
* `SatakeTheory.CoarseFunctor.fieldBound_of_couniversal_torsor`: torsors.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- Smooth algebras over a field in degree zero are Noetherian and have no higher homology. -/
theorem noetherian_discrete_of_isSmooth {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : IsFieldAlgebra R) {e : Edge (algebraVertex R) (algebraVertex S)}
    (he : animatedAlgebras.IsSmooth ((toAnimated k).app _ e.edge)) :
    IsNoetherianRing S.1.zeroHomology ∧ ∀ q : ℤ, q ≠ 0 → Subsingleton (S.1.homologyModule q) := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq e
  rw [← hφ] at he
  obtain ⟨hf, hs⟩ := (isSmooth_toAnimated_morphismEdge_iff (X := R) (Y := S) φ).1 he
  refine ⟨?_, fun q hq => ?_⟩
  · let _ := hR.1.toField
    let _ := (mapZeroHomology φ).toRingHom.toAlgebra
    have : Algebra.Smooth R.1.zeroHomology S.1.zeroHomology := hs
    exact Algebra.FiniteType.isNoetherianRing R.1.zeroHomology _
  · have := hR.2 q hq
    exact subsingleton_homologyModule_of_isFlatMap hf

/-- **Pushforward along a smooth affine left fibration keeps bounds** at field points. -/
theorem fieldBound_of_couniversal_smooth {j : Y ⟶ Z} (hj : leftFibrations (dgPointsMap j))
    (hS : IsAffineMorphismWith (dgPoints.algebra Z)
      {e | animatedAlgebras.IsSmooth ((toAnimated k).app _ e)} (dgPointsMap j))
    {E : qcohHo.obj (op Z)} {M : qcohHo.obj (op Y)} {a : (sheafPullback j).obj E ⟶ M}
    (ha : ∀ N, Function.Bijective fun f : N ⟶ E => (sheafPullback j).map f ≫ a) {m : ℤ}
    (hM : fieldBound Y m M) : fieldBound Z m E := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Z
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  obtain ⟨G, adj, -, -, -, hval⟩ := exists_affinePushforward j hj
    (fun y => (hS.exists_initial y).imp fun _ h => h.1) (isStableCategory_qcoh Z).quasicategory
    (isStableCategory_qcoh Y).quasicategory
  let A := adj.homotopyCategoryAdjunction
  have e : ((sheafPullback j).op ⋙ yoneda.obj M).RepresentableBy E :=
    { homEquiv := Equiv.ofBijective _ (ha _)
      homEquiv_comp f g := by simp }
  suffices key : fieldBound Z m (hoObj (G.hom.app _ M.as.as)) from
    (fieldBound Z m).prop_of_iso ((A.representableBy M).uniqueUpToIso e) key
  refine (fieldBound_hoObj_iff _).2 fun R y hy hR n hn => ?_
  obtain ⟨c, hc, hcS⟩ := hS.exists_initial y
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ (dgPoints Z : SSet.{u + 1}))
  let i := (isPullback_fibreProduct (dgPointsMap j) τ).isoPullback
  have hi : (pullback.fst (dgPointsMap j) τ).app _ (i.hom.app _ c) = c.1.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (isPullback_fibreProduct (dgPointsMap j) τ).isoPullback_hom_fst (op ⦋0⦌)) c
  refine (forall_homologyVanishes_affinePushforward_iff hq (hval hq y (i.hom.app _ c)
    ((isStronglyInitial_app_iff_of_isIso i.hom c).2 hc)) M.as.as n).2 ((congrArg (fun z =>
      ∀ a, ((valueTuple Y M.as.as z).obj a).toDGModule.HomologyVanishes n) hi).mpr ?_)
  obtain ⟨S, hS'⟩ : ∃ S, (dgPoints.algebra Y).app _ c.1.1 = algebraVertex S :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let ε := ((slicePointEdge c.1.2).map (dgPoints.algebra Z)).ofEq hy
    ((congrArg ((dgPoints.algebra Z).app _) c.2.symm).trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (dgPointsMap_algebra j) (op ⦋0⦌)) c.1.1).trans hS'))
  have hε : ε.edge = (dgPoints.algebra Z).app _ (pointFibreProduct.edge c) := rfl
  obtain ⟨_, h⟩ := noetherian_discrete_of_isSmooth hR (e := ε)
    ((congrArg (fun z => animatedAlgebras.IsSmooth ((toAnimated k).app _ z)) hε).mpr hcS)
  exact forall_homologyVanishes_of_fieldBound hM h hS' hn

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj}

/-- **Pushforward from a torsor keeps bounds** at field points. -/
theorem fieldBound_of_couniversal_torsor (hη : IsClassifyingStack k H η) (v : Y ⟶ B)
    {E : qcohHo.obj (op Y)} {M : qcohHo.obj (op (torsor η v))}
    {a : (sheafPullback (torsor.proj η v)).obj E ⟶ M}
    (ha : ∀ Z, Function.Bijective fun φ : Z ⟶ E => (sheafPullback (torsor.proj η v)).map φ ≫ a)
    {m : ℤ} (hM : fieldBound _ m M) : fieldBound Y m E :=
  have hp := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  fieldBound_of_couniversal_smooth (strictPullback.leftFibrations_dgPointsMap_fst v _ hp)
    (isAffineMorphismWith_dgPointsMap (isEquivalence_toAnimated k) hp
      (isSmoothPoint_trivialTorsor hη) (strictPullback.isPullback_points v _ hp).flip) ha hM

end SatakeTheory.CoarseFunctor

end
