import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerEvaluation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.CompositePowers
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows
import Canon.Lemmas.HigherCat.DeltaPowerPush
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.RefinedNotions.StrongArrows.Composite

/-!
# Composite algebras in the powers from their values

Let a family of symmetric monoidal functors detect coCartesian edges and colimits.  An algebra in a
power of their source is composite if and only if all its images are.  The first power is equivalent
to a base change of the source; the other powers are products of it.

## Main results

* `RefinedNotions.isComposite_deltaPower_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat Limits HigherCat
open HigherCat.Bridge ComparisonTheorems.TCPresentation
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open Straightening (isCoCartesianEdge_app_iff_of_isPullback)

namespace RefinedNotions

section

variable {ι : Type*} {X Y X' Y' S S' L : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {p' : X' ⟶ S'}
  {q' : Y' ⟶ S'} {g : S' ⟶ S} {a : X' ⟶ X} {b : Y' ⟶ Y} {E : ι → (X ⟶ Y)} {E' : ι → (X' ⟶ Y')}

/-- Base change keeps the detection of colimits in the fibres. -/
theorem DetectsColimits.of_isPullback (sq : IsPullback a p' p g) (sq' : IsPullback b q' q g)
    (hE : ∀ v, E v ≫ q = p) (hE' : ∀ v, E' v ≫ q' = p') (hab : ∀ v, E' v ≫ b = a ≫ E v)
    {s : S' _⦋0⦌} (h : DetectsColimits L fun v => InfinityCat.fibreMap (E v) (hE v) (g.app _ s)) :
    DetectsColimits L fun v => InfinityCat.fibreMap (E' v) (hE' v) s := by
  intro c x hx
  let e := fibreIsoOfIsPullback sq s
  let e' := fibreIsoOfIsPullback sq' s
  have he (v : ι) : InfinityCat.fibreMap (E' v) (hE' v) s ≫ e'.hom =
      e.hom ≫ InfinityCat.fibreMap (E v) (hE v) (g.app _ s) := by
    have h₁ : InfinityCat.fibreMap (E v) (hE v) (g.app _ s) ≫ (fibre q _).ι = (fibre p _).ι ≫ E v :=
      Subcomplex.lift_ι _ _
    have h₂ : InfinityCat.fibreMap (E' v) (hE' v) s ≫ (fibre q' s).ι = (fibre p' s).ι ≫ E' v :=
      Subcomplex.lift_ι _ _
    rw [← cancel_mono (fibre q (g.app _ s)).ι, Category.assoc, Category.assoc,
      fibreIsoOfIsPullback_hom_ι, h₁, ← Category.assoc, h₂, Category.assoc, hab, ← Category.assoc,
      ← Category.assoc, fibreIsoOfIsPullback_hom_ι]
  rw [← isColimitCocone_comp_iso_iff e.hom, h _ _ (ι₁_comp_comp_eq_const _ hx)]
  refine forall_congr' fun v => ?_
  rw [← isColimitCocone_comp_iso_iff e'.hom, Category.assoc, Category.assoc, he]
  exact iff_of_eq (congrArg (IsColimitCocone _) (congrArg (fun φ => φ.app _ x) (he v)).symm)

end

variable {ι : Type*} [Nonempty ι] {X Y : SSet.{u}} {p : X ⟶ NFin.{u}} {q : Y ⟶ NFin.{u}}
  (hp : InfinityCat.IsSymmetricMonoidal p) (hq : InfinityCat.IsSymmetricMonoidal q)
  {E : ι → (X ⟶ Y)} (hE : ∀ v, E v ≫ q = p)
  (hEc : ∀ v (e : X _⦋1⦌), IsCoCartesianEdge p e → IsCoCartesianEdge q ((E v).app _ e))
  (hEd : ∀ e : X _⦋1⦌, (∀ v, IsCoCartesianEdge q ((E v).app _ e)) → IsCoCartesianEdge p e)
  (hgp : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1), IsDeltaOfSymmetric p r →
    HasGoodRelativeTensorProducts r)
  (hgq : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1), IsDeltaOfSymmetric q r →
    HasGoodRelativeTensorProducts r)
  {n : ℕ} {I : Fin n → SimplexCategory}
  (hcol : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, DetectsColimits (nerve (DeltaN.ActCell ξ)ᵒᵖ)
    fun v => InfinityCat.fibreMap (E v) (hE v) (NFin.pt 1))

include hp hq hEd hgp hgq hcol

/-- An algebra in the first power is composite if and only if all its images are. -/
theorem isComposite_deltaPower_one_iff
    (M : NDelta.over.{u} I ⟶ (deltaPower p n (1 : ℕ) : SSet.{u})) :
    DeltaAlg.IsComposite (deltaPower.proj p n (1 : ℕ)) I M ↔ ∀ v, DeltaAlg.IsComposite
      (deltaPower.proj q n (1 : ℕ)) I (M ≫ deltaPowerPush (hE v) (hEc v) n (1 : ℕ)) := by
  let sq := IsPullback.of_hasPullback p (NDelta.cut.{u} n)
  let sq' := IsPullback.of_hasPullback q (NDelta.cut.{u} n)
  have hpc := hp.isCoCartesianFibration
  have hqc := hq.isCoCartesianFibration
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hpc sq
  obtain ⟨e', he', het', hr'⟩ := exists_evaluation_deltaPower_one hqc sq'
  let G (v : ι) : pullback p (NDelta.cut.{u} n) ⟶ pullback q (NDelta.cut.{u} n) :=
    pullback.lift (pullback.fst _ _ ≫ E v) (pullback.snd _ _)
      (by rw [Category.assoc, hE, pullback.condition])
  have hGs (v : ι) : G v ≫ pullback.snd q (NDelta.cut.{u} n) = pullback.snd p (NDelta.cut.{u} n) :=
    pullback.lift_snd _ _ _
  have hGf (v : ι) : G v ≫ pullback.fst q (NDelta.cut.{u} n) = pullback.fst p _ ≫ E v :=
    pullback.lift_fst _ _ _
  have hG (v : ι) : e ≫ G v = deltaPowerPush (hE v) (hEc v) n (1 : ℕ) ≫ e' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hGf, het', ← Category.assoc, het,
        ← StrongArrows.comp_evalVertex, ← StrongArrows.comp_evalVertex, Category.assoc,
        ← map_evalVertex, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      rw [deltaPowerPush_ι_assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
    · rw [Category.assoc, Category.assoc, hGs, he, he', deltaPowerPush_proj]
  have hedge (v : ι) (x : (pullback p (NDelta.cut.{u} n)) _⦋1⦌) :
      (pullback.fst q _).app _ ((G v).app _ x) = (E v).app _ ((pullback.fst p _).app _ x) :=
    congrArg (fun φ => φ.app _ x) (hGf v)
  rw [← he, DeltaAlg.isComposite_comp_iff_of_rlp hr, isComposite_iff_forall hGs
    (fun v x hx => (isCoCartesianEdge_app_iff_of_isPullback hqc sq' _).1 (hedge v x ▸
      hEc v _ ((isCoCartesianEdge_app_iff_of_isPullback hpc sq _).2 hx)))
    (isDeltaMonoidal_of_isPullback_cut sq hp) (isDeltaMonoidal_of_isPullback_cut sq' hq)
    (fun k D r h => hgp D r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨_, sq⟩ h))
    (fun k D r h => hgq D r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨_, sq'⟩ h))
    (fun x hx => (isCoCartesianEdge_app_iff_of_isPullback hpc sq _).1 (hEd _ fun v =>
      hedge v x ▸ (isCoCartesianEdge_app_iff_of_isPullback hqc sq' _).2 (hx v)))
    (fun ξ => .of_isPullback sq sq' hE hGs hGf (by
      rw [NDelta.cut_corolla]
      exact hcol ξ))]
  refine forall_congr' fun v => ?_
  rw [← he', DeltaAlg.isComposite_comp_iff_of_rlp hr', Category.assoc, Category.assoc, hG]

/-- **Composite algebras from their values.**  Let a family of symmetric monoidal functors detect
coCartesian edges and colimits.  An algebra in a power is composite if and only if all its images
are. -/
theorem isComposite_deltaPower_iff (hn : 1 ≤ n) (k : SegalGamma)
    (M : NDelta.over.{u} I ⟶ (deltaPower p n k : SSet.{u})) :
    DeltaAlg.IsComposite (deltaPower.proj p n k) I M ↔ ∀ v, DeltaAlg.IsComposite
      (deltaPower.proj q n k) I (M ≫ deltaPowerPush (hE v) (hEc v) n k) := by
  have hone := isComposite_deltaPower_one_iff hp hq hE hEc hEd hgp hgq hcol
  obtain ⟨-, hpm⟩ := exists_predStable_deltaPower hp hn hgp
  obtain ⟨-, hqm⟩ := exists_predStable_deltaPower hq hn hgq
  have hnat (v : ι) (β : Fin k) : (M ≫ deltaPowerMap p n (SegalGamma.segalMorphism k β)) ≫
      deltaPowerPush (hE v) (hEc v) n (1 : ℕ) = (M ≫ deltaPowerPush (hE v) (hEc v) n k) ≫
        deltaPowerMap q n (SegalGamma.segalMorphism k β) := by
    rw [Category.assoc, Category.assoc, deltaPowerMap_comp_deltaPowerPush]
  have hproj (v : ι) : (M ≫ deltaPowerPush (hE v) (hEc v) n k) ≫ deltaPower.proj q n k =
      M ≫ deltaPower.proj p n k := by
    rw [Category.assoc, deltaPowerPush_proj]
  refine ⟨fun hM v => ?_, fun hM => ?_⟩
  · refine isComposite_deltaPower_of_components hq hgq hn ((hproj v).trans hM.2.2.1.1) fun β => ?_
    rw [← hnat]
    exact (hone _).1 (hpm _ I M hM.2.2.1.1 hM) v
  · obtain ⟨v⟩ := ‹Nonempty ι›
    refine isComposite_deltaPower_of_components hp hgp hn
      ((hproj v).symm.trans (hM v).2.2.1.1) fun β => (hone _).2 fun v => ?_
    rw [hnat]
    exact hqm _ I _ (hM v).2.2.1.1 (hM v)

end RefinedNotions
