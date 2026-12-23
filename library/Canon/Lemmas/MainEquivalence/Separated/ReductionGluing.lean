/-
Reductions of families on two charts glue to reductions of bundles.
-/
import Canon.Lemmas.LanglandsSpectral.ICN.RestrictionModel
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AlongRestriction
import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary

/-!
# Reductions of bundles from two charts

A reduction of a bundle on a curve to another group is glued from reductions on two charts that
agree on the overlap.

## Main results

* `MainEquivalence.exists_torsorMapAlong_of_isOpenPair`: maps along a map of groups on two charts.
* `MainEquivalence.exists_torsorMapAlong_of_familyAlong`: reductions of families glue.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry WithConv
  ClassicalLanglands.BunG LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open BeilinsonDrinfeldGrassmannian (IsOpenPair)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Krichever (restriction₀ restriction₁)

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'}

section Charts

variable {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y} {w : Q.tot ⟶ P.tot}
  {S : Type u} [CommRing S] [Algebra k S] {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}
  {r : AffineRestriction P j} {r' : AffineRestriction Q j}
  (φ : HomAlong π (AlgHom.id k S) r.torsor r'.torsor)
  (hw : algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ w)

include hw

/-- A map that is given on a chart by a map along a map of groups lies over the base there. -/
theorem point_comp_proj : r'.point ≫ w ≫ P.proj = r'.point ≫ Q.proj := by
  rw [← Category.assoc, ← hw, Category.assoc, r.point_proj, r'.point_proj,
    ← algHomEquivSpec_comp_assoc]
  exact congrArg (algHomEquivSpec · ≫ j) (AlgHom.ext φ.map_algebraMap)

/-- A map that is given on a chart by a map along a map of groups is equivariant there. -/
theorem point_comp_act :
    lift (fst _ _ ≫ r'.point) (snd _ ((Spec (.of H')).asOver (Spec (.of k)))) ≫ Q.act ≫ w =
      lift (fst _ _ ≫ r'.point) (snd _ ((Spec (.of H')).asOver (Spec (.of k)))) ≫
        lift (fst _ _ ≫ w) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act := by
  refine hom_ext_affinePoints fun T _ _ x => ?_
  obtain ⟨χ, hχ⟩ := algHomEquivSpec.surjective (x ≫ fst _ _)
  obtain ⟨γ, hγ⟩ := algHomEquivSpec.surjective (x ≫ snd _ _)
  have e := exists_act_point_along φ χ (toConv γ)
  rw [hw, ← Category.assoc, spec_act_point] at e
  simpa only [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc, hχ, hγ,
    ofConv_toConv] using e

omit hw in
/-- **A map that is given on two charts by maps along a map of groups** is one. -/
theorem exists_torsorMapAlong_of_isOpenPair [Algebra.FinitePresentation k H'] {S₀ S₁ : Type u}
    [CommRing S₀] [Algebra k S₀] [CommRing S₁] [Algebra k S₁]
    {j₀ : (Spec (.of S₀)).asOver (Spec (.of k)) ⟶ Y}
    {j₁ : (Spec (.of S₁)).asOver (Spec (.of k)) ⟶ Y} (hj : IsOpenPair j₀ j₁)
    {r₀ : AffineRestriction P j₀} {r₁ : AffineRestriction P j₁} {r₀' : AffineRestriction Q j₀}
    {r₁' : AffineRestriction Q j₁} {φ₀ : HomAlong π (AlgHom.id k S₀) r₀.torsor r₀'.torsor}
    {φ₁ : HomAlong π (AlgHom.id k S₁) r₁.torsor r₁'.torsor}
    (h₀ : algHomEquivSpec φ₀.toAlgHom ≫ r₀.point = r₀'.point ≫ w)
    (h₁ : algHomEquivSpec φ₁.toAlgHom ≫ r₁.point = r₁'.point ≫ w) :
    ∃ v : TorsorMapAlong π Q P, v.hom = w := by
  have hp := (isBaseChange_point r₀').isOpenPair (isBaseChange_point r₁') hj
  exact ⟨⟨w, hp.hom_ext (point_comp_proj φ₀ h₀) (point_comp_proj φ₁ h₁),
    (hp.of_isPullback (isPullback_map_fst _ _) (isPullback_map_fst _ _)).hom_ext
      (point_comp_act φ₀ h₀) (point_comp_act φ₁ h₁)⟩, rfl⟩

end Charts

/-- **Reductions of families glue** to reductions of the bundles. -/
theorem exists_torsorMapAlong_of_familyAlong [IsAlgClosed k] [Algebra.FinitePresentation k H]
    [Algebra.FinitePresentation k H'] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R]
    [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R}
    {U : TwoChartTorsor H' C.toTwoChartCurve R} (r : FamilyAlong π T U) (M : Model T)
    (N : Model U) :
    ∃ w : TorsorMapAlong π N.E M.E, algHomEquivSpec r.hom₀.toAlgHom ≫ M.q₀ = N.q₀ ≫ w.hom ∧
      algHomEquivSpec r.hom₁.toAlgHom ≫ M.q₁ = N.q₁ ≫ w.hom := by
  have h := N.isRealisation
  have e₀ := congrArg algHomEquivSpec r.comm₀
  have e₁ := congrArg algHomEquivSpec r.comm₁
  rw [algHomEquivSpec_comp, algHomEquivSpec_comp] at e₀ e₁
  obtain ⟨w, h₀, h₁⟩ := (h.isBaseChange₀.isOpenPair h.isBaseChange₁
    (C.isOpenPair_chart R)).exists_desc (h.isBaseChange₀.isPullback_inter h.isBaseChange₁
      U.ι₀.isBaseChange U.ι₁.isBaseChange (C.isPullback_chart R) h.comm)
    (algHomEquivSpec r.hom₀.toAlgHom ≫ M.q₀) (algHomEquivSpec r.hom₁.toAlgHom ≫ M.q₁)
    (((congrArg (· ≫ M.q₀) e₀).symm.trans
      (congrArg (algHomEquivSpec r.hom.toAlgHom ≫ ·) M.isRealisation.comm)).trans
        (congrArg (· ≫ M.q₁) e₁))
  obtain ⟨v, rfl⟩ := exists_torsorMapAlong_of_isOpenPair (r₀ := restriction₀ M)
    (r₁ := restriction₁ M) (r₀' := restriction₀ N) (r₁' := restriction₁ N) (φ₀ := r.hom₀)
    (φ₁ := r.hom₁) (w := w) (isOpenPair_prodChart R C.isOpenPair_ι)
    (by rw [restriction₀_point, restriction₀_point]; exact h₀.symm)
    (by rw [restriction₁_point, restriction₁_point]; exact h₁.symm)
  exact ⟨v, h₀.symm, h₁.symm⟩

end MainEquivalence
