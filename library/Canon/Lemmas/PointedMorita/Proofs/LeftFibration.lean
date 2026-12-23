import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerEvaluation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.CompositePowers
import Canon.Lemmas.InfinityCat.KanExtension.RightFibration
import Canon.Lemmas.PointedMorita.Proofs.CompositeExtension

/-!
# Composite algebras along left fibrations

A left fibration between infinity-categories with compatible tensor products, such as the one that
forgets the points of pointed objects, keeps and reflects composite algebras: the colimits that
define them are indexed by categories with an initial object.

## Main results

* `InfinityCat.DeltaAlg.isComposite_comp_iff_of_leftFibrations`
* `InfinityCat.DeltaAlg.isComposite_comp_deltaPowerPush_iff`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat.DeltaAlg

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- **A left fibration keeps and reflects composite algebras.** -/
theorem isComposite_comp_iff_of_leftFibrations {C C' : SSet.{u}} {U : C' ⟶ C}
    {p : C ⟶ NDelta.{u} n} (hU : leftFibrations U)
    (hc : ∀ e, IsCoCartesianEdge (U ≫ p) e ↔ IsCoCartesianEdge p (U.app _ e))
    (hp : IsDeltaMonoidal n p)
    (hg : ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hp' : IsDeltaMonoidal n (U ≫ p))
    (hg' : ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (U ≫ p) k r → HasGoodRelativeTensorProducts r)
    {M : NDelta.over.{u} I ⟶ C'} : IsComposite (U ≫ p) I M ↔ IsComposite p I (M ≫ U) := by
  rw [isComposite_iff_isColimitOver hp' hg', isComposite_iff_isColimitOver hp hg]
  refine and_congr (and_congr (by rw [Category.assoc]) (forall₃_congr fun e _ _ => hc _))
    (forall_congr' fun b => ?_)
  exact (NerveCone.isColimitOver_comp_iff_of_leftFibrations (KanExtension.isInitialBelow
    (P := DeltaN.cellular I) Over.mkIdTerminal (fun _ _ => Nat.le_refl _) b) hU p _).trans
      (iff_of_eq (congrArg (NerveCone.IsColimitOver p) (Category.assoc _ _ _)))

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {r : W ⟶ NFin.{u}} {F : V ⟶ W}
  (hF : F ≫ r = q) (hl : leftFibrations F)
  (hc : ∀ e, IsCoCartesianEdge q e ↔ IsCoCartesianEdge r (F.app _ e))
  (hq : InfinityCat.IsSymmetricMonoidal q) (hr : InfinityCat.IsSymmetricMonoidal r)
  (hgq : ∀ (D : SSet.{u}) (s : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q s → HasGoodRelativeTensorProducts s)
  (hgr : ∀ (D : SSet.{u}) (s : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric r s → HasGoodRelativeTensorProducts s)

include hl hq hr hgq hgr

/-- A symmetric monoidal left fibration keeps and reflects composite algebras in the first power. -/
theorem isComposite_comp_deltaPowerPush_one_iff
    {M : NDelta.over.{u} I ⟶ (deltaPower q n (1 : ℕ) : SSet.{u})} :
    IsComposite (deltaPower.proj r n (1 : ℕ)) I
        (M ≫ deltaPowerPush hF (fun e => (hc e).1) n (1 : ℕ)) ↔
      IsComposite (deltaPower.proj q n (1 : ℕ)) I M := by
  obtain ⟨C', t', p', sq⟩ : ∃ (C' : SSet.{u}) (t' : C' ⟶ V) (p' : C' ⟶ NDelta.{u} n),
    IsPullback t' p' q (NDelta.cut.{u} n) := ⟨_, _, _, .of_hasPullback _ _⟩
  obtain ⟨C, t, p, sr⟩ : ∃ (C : SSet.{u}) (t : C ⟶ W) (p : C ⟶ NDelta.{u} n),
    IsPullback t p r (NDelta.cut.{u} n) := ⟨_, _, _, .of_hasPullback _ _⟩
  obtain ⟨a, ha, hat, hal⟩ := ComparisonTheorems.TCPresentation.exists_evaluation_deltaPower_one
    hq.isCoCartesianFibration sq
  obtain ⟨b, hb, hbt, hbl⟩ := ComparisonTheorems.TCPresentation.exists_evaluation_deltaPower_one
    hr.isCoCartesianFibration sr
  subst hF
  obtain ⟨G, hGt, hGp⟩ : ∃ G : C' ⟶ C, G ≫ t = t' ≫ F ∧ G ≫ p = p' :=
    ⟨sr.lift (t' ≫ F) p' ((Category.assoc _ _ _).trans sq.w), sr.lift_fst _ _ _,
      sr.lift_snd _ _ _⟩
  subst hGp
  have key : deltaPowerPush rfl (fun e => (hc e).1) n (1 : ℕ) ≫ b = a ≫ G := by
    refine sr.hom_ext ?_ ?_
    · rw [Category.assoc, hbt, Category.assoc, hGt, ← Category.assoc a, hat]
      refine comp_lift_const_uncurry _ _ _ _ F ?_
      rw [deltaPowerPush_ι_assoc, whiskerRight_fst, Category.assoc]
    · rw [Category.assoc, hb, Category.assoc, ha, deltaPowerPush_proj]
  have hcG : ∀ e, IsCoCartesianEdge (G ≫ p) e ↔ IsCoCartesianEdge p (G.app _ e) := fun e => by
    have h := hc (t'.app _ e)
    rw [show F.app _ (t'.app _ e) = t.app _ (G.app _ e) from
      (ConcreteCategory.congr_hom (NatTrans.congr_app hGt _) e).symm] at h
    exact ⟨fun h' => .of_isPullback sr (h.1 (h'.app_of_isPullback sq hq.isCoCartesianFibration)),
      fun h' => .of_isPullback sq (h.2 (h'.app_of_isPullback sr hr.isCoCartesianFibration))⟩
  have : SSet.InnerFibration p :=
    ⟨MorphismProperty.of_isPullback sr hr.isCoCartesianFibration.1.mem⟩
  have : SSet.InnerFibration (G ≫ p) :=
    ⟨MorphismProperty.of_isPullback sq hq.isCoCartesianFibration.1.mem⟩
  rw [← ha, isComposite_comp_iff_of_rlp hal (G ≫ p) I, ← hb, isComposite_comp_iff_of_rlp hbl p I,
    Category.assoc, key, ← Category.assoc]
  exact (isComposite_comp_iff_of_leftFibrations (MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_bot sq hGt.symm sr) hl) hcG
    (isDeltaMonoidal_of_isPullback_cut sr hr)
    (fun i D s hs => hgr D s (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨_, sr⟩ hs))
    (isDeltaMonoidal_of_isPullback_cut sq hq)
    (fun i D s hs => hgq D s (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨_, sq⟩ hs))).symm

/-- **A symmetric monoidal left fibration keeps and reflects composite algebras in the powers.** -/
theorem isComposite_comp_deltaPowerPush_iff (hn : 1 ≤ n) {k : SegalGamma}
    {M : NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})} :
    IsComposite (deltaPower.proj r n k) I (M ≫ deltaPowerPush hF (fun e => (hc e).1) n k) ↔
      IsComposite (deltaPower.proj q n k) I M := by
  have hβ : ∀ β, (M ≫ deltaPowerPush hF (fun e => (hc e).1) n k) ≫
      deltaPowerMap r n (SegalGamma.segalMorphism k β) =
        (M ≫ deltaPowerMap q n (SegalGamma.segalMorphism k β)) ≫
          deltaPowerPush hF (fun e => (hc e).1) n (1 : ℕ) := fun β => by
    rw [Category.assoc, ← deltaPowerMap_comp_deltaPowerPush, Category.assoc]
  refine ⟨fun hM => ?_, fun hM => ?_⟩
  · refine ComparisonTheorems.TCPresentation.isComposite_deltaPower_of_components (m := k) hq hgq hn
      ?_ fun β => ?_
    · rw [← deltaPowerPush_proj hF (fun e => (hc e).1) n k, ← Category.assoc]
      exact hM.2.2.1.1
    · rw [← isComposite_comp_deltaPowerPush_one_iff hF hl hc hq hr hgq hgr, ← hβ]
      exact (Bridge.exists_predStable_deltaPower hr hn hgr).2 _ I _ hM.2.2.1.1 hM
  · refine ComparisonTheorems.TCPresentation.isComposite_deltaPower_of_components (m := k) hr hgr hn
      ?_ fun β => ?_
    · rw [Category.assoc, deltaPowerPush_proj]
      exact hM.2.2.1.1
    · rw [hβ, isComposite_comp_deltaPowerPush_one_iff hF hl hc hq hr hgq hgr]
      exact (Bridge.exists_predStable_deltaPower hq hn hgq).2 _ I _ hM.2.2.1.1 hM

end InfinityCat.DeltaAlg

end
