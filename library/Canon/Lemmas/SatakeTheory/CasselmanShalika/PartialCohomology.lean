import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Cohomology
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.ClosedProduct

/-!
# Twisted cohomology in one factor

Let `x : U ⟶ Y` be a map of smooth varieties and `F` a function on `U`.  A complex on `X × Y` has a
twisted cohomology along `x`, a complex on `X`.  Its cohomology is the twisted cohomology along `x`
of the direct image to `Y`, and it may be restricted to varieties over `X`.

## Main definitions

* `SatakeTheory.partialCohomology`: the complex on `X`.

## Main results

* `SatakeTheory.nonempty_partialCohomology_push_iso`: its cohomology.
* `SatakeTheory.nonempty_partialCohomology_pull_iso`: its inverse images.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsSatake

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q) (X : SmoothVariety k)
  {Y U : SmoothVariety k} (x : U ⟶ Y) (F : Γ(U.obj.left, ⊤))

/-- The twisted cohomology along `x` in the second factor. -/
def partialCohomology : Hol.{w} (prodVariety X Y) ⥤ Hol.{w} X :=
  Q.holPull (secondFactorMap X x) ⋙ E.twist _ (pullFunction (prodVarietySnd X U) F) ⋙
    Q.holPush (prodVarietyFst X U)

variable [IsAlgClosed k] (I : HolonomicInputs Q)

include I in
/-- **The cohomology** is the twisted cohomology of the direct image to the second factor. -/
theorem nonempty_partialCohomology_push_iso (M : Hol.{w} (prodVariety X Y)) :
    Nonempty ((Q.holPush (toPoint X)).obj ((partialCohomology E X x F).obj M) ≅
      (Q.holPush (toPoint U)).obj ((E.twist U F).obj ((Q.holPull x).obj
        ((Q.holPush (prodVarietySnd X Y)).obj M)))) := by
  obtain ⟨a⟩ := I.nonempty_pushComp (prodVarietyFst X U) (toPoint X)
  obtain ⟨b⟩ := I.nonempty_pushComp (prodVarietySnd X U) (toPoint U)
  rw [hom_ext_point (prodVarietyFst X U ≫ toPoint X) (prodVarietySnd X U ≫ toPoint U)] at a
  obtain ⟨c⟩ := E.push (prodVarietySnd X U) F
  obtain ⟨d⟩ := I.operations.baseChange (secondFactorMap X x) (prodVarietySnd X U)
    (prodVarietySnd X Y) x
    ((isPullback_prod_map_id X.obj x.hom).map (Over.forget (Spec (CommRingCat.of k))))
  exact ⟨a.app _ ≪≫ (b.app _).symm ≪≫ (Q.holPush (toPoint U)).mapIso (c.app _ ≪≫
    (E.twist U F).mapIso (d.app M).symm)⟩

include I in
/-- **Inverse images** of the twisted cohomology in the second factor. -/
theorem nonempty_partialCohomology_pull_iso {Z T : SmoothVariety k} (l : Z ⟶ X) (p : T ⟶ Z)
    (q : T ⟶ U) (h : IsPullback (toSchemeHom p) (toSchemeHom q) (toSchemeHom (toPoint Z))
      (toSchemeHom (toPoint U))) (z : T ⟶ prodVariety X Y) (hz₁ : z ≫ prodVarietyFst X Y = p ≫ l)
    (hz₂ : z ≫ prodVarietySnd X Y = q ≫ x) (M : Hol.{w} (prodVariety X Y)) :
    Nonempty ((Q.holPull l).obj ((partialCohomology E X x F).obj M) ≅
      (Q.holPush p).obj ((E.twist T (pullFunction q F)).obj ((Q.holPull z).obj M))) := by
  let t : T ⟶ prodVariety X U := ObjectProperty.homMk (prod.lift (p ≫ l).hom q.hom)
  have ht₁ : t ≫ prodVarietyFst X U = p ≫ l := ObjectProperty.hom_ext _ (prod.lift_fst _ _)
  have ht₂ : t ≫ prodVarietySnd X U = q := ObjectProperty.hom_ext _ (prod.lift_snd _ _)
  have htz : t ≫ secondFactorMap X x = z := by
    refine ObjectProperty.hom_ext _ (Limits.prod.hom_ext ?_ ?_)
    · refine ((Category.assoc _ _ _).trans (congrArg (t.hom ≫ ·) ((prod.map_fst _ _).trans
        (Category.comp_id _)))).trans ?_
      exact (congrArg (·.hom) (ht₁.trans hz₁.symm))
    · refine ((Category.assoc _ _ _).trans (congrArg (t.hom ≫ ·) (prod.map_snd _ _))).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (fun f => f.hom ≫ x.hom) ht₂).trans (congrArg (·.hom) hz₂.symm)
  have hsq : IsPullback (toSchemeHom t) (toSchemeHom p) (toSchemeHom (prodVarietyFst X U))
      (toSchemeHom l) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom ht₁) (isPullback_prodVariety X U).flip
    have h' := h.flip
    rw [← ht₂, hom_ext_point (toPoint Z) (l ≫ toPoint X)] at h'
    exact h'
  obtain ⟨a⟩ := I.operations.baseChange t p (prodVarietyFst X U) l hsq
  obtain ⟨b⟩ := E.pull t (pullFunction (prodVarietySnd X U) F)
  have hF : pullFunction t (pullFunction (prodVarietySnd X U) F) = pullFunction q F := by
    rw [← ht₂]
    exact (congrArg (fun g => g.hom F) (Scheme.Hom.comp_appTop (toSchemeHom t)
      (toSchemeHom (prodVarietySnd X U)))).symm
  rw [hF] at b
  obtain ⟨c⟩ := Q.nonempty_holPullComp t (secondFactorMap X x)
  rw [htz] at c
  exact ⟨a.app _ ≪≫ (Q.holPush p).mapIso (b.app _ ≪≫ (E.twist T _).mapIso (c.app M))⟩

end SatakeTheory

end
