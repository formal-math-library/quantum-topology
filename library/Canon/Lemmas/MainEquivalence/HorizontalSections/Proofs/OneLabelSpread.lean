import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.SourceAndBase
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanLiftsDgBijective
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadWeights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FibreProductEquivalences

/-!
# Maps near one point of a curve

A tuple of one point of a separated curve has exactly one incidence.  So the maps to a prestack `W`
near the point are their values, and lifts of such maps along `f : Z ⟶ W` are lifts of the values.

## Main results

* `MainEquivalence.isPointwiseEquivalence_lift_entryValue`: maps near one point are their values.
* `MainEquivalence.isPointwiseEquivalence_fibreProductMap_entryValue`: lifts.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet InfinityCat
open Limits (pullback pullback.hom_ext pullback.lift_fst pullback.lift_snd pullback.lift_snd_assoc
  pullback.condition)
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory SatakeTheory.Tori

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
  (κ : Type u) [Unique κ]

/-- A tuple of one point of a separated curve has exactly one incidence. -/
theorem isIso_incidenceDeRham_hom : IsIso (incidenceDeRham X κ).hom := by
  let h := (incidenceDeRham X κ).hom
  have hs : entrySection X default ≫ h = 𝟙 _ := entrySection_hom X _
  have hd : IsDiscreteLeftFibration (𝟙 (tuplesDeRham X κ).points) :=
    fun n y y₀ hy => ⟨y, ⟨rfl, hy.symm⟩, fun y' h => h.1⟩
  have hv (t : (tuplesDeRham X κ).points _⦋0⦌) :
      h.app _ ((entrySection X default).app _ t) = t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) t
  refine IsDiscreteLeftFibration.isIso_of_bijective (isDiscreteLeftFibration_incidenceDeRham X κ) hd
    h (Category.comp_id h) ⟨fun γ γ' e => ?_, fun t => ⟨_, hv t⟩⟩
  have key (γ : (incidenceDeRham X κ).left _⦋0⦌) :
      γ = (entrySection X default).app _ (h.app _ γ) := by
    obtain ⟨a, ha⟩ := exists_eq_elementsOverVertex_incidence (g := 𝟙 _) (z := h) (l := 𝟙 _)
      ((Category.id_comp _).trans (Category.comp_id _).symm) γ
    have := isReduced_baseObject (k := k) ((h ≫ 𝟙 _ ≫ (tuplesDeRham X κ).proj).app _ γ)
    have hag : Agrees a default :=
      OneLabel.eq_of_liesInGraphs (fun j => congrArg _ (Unique.eq_default j)) a.down.2
    obtain ⟨t, rfl⟩ := (mem_range_sectionAt_iff (IsPullback.of_horiz_isIso ⟨by simp [h]⟩) default
      (s := entrySection X default) (by simp) hs ha).2 hag
    exact congrArg _ (hv t).symm
  rw [key γ, key γ', e]

/-- **The spread prestack of one label** is a product with the curve, by the value at the point. -/
theorem isPointwiseEquivalence_lift_entryValue (W : Prestack k) : IsPointwiseEquivalence
    (prod.lift (entryValue X W (default : κ)) (spreadProj X W κ)) := fun A => by
  let N := incidenceDeRham X κ
  let W' := targetOverTuples X W κ
  let φ := prod.lift (entryValue X W (default : κ)) (spreadProj X W κ)
  have hN : IsIso N.hom := isIso_incidenceDeRham_hom X κ
  have hW : leftFibrations W'.hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) W.proj _ W.property
  refine OneLabel.isWeakEquivalence_fibre_comp (p := (mappingFibration N W').hom) (q := W'.hom)
    (r := (tuplesDeRham X κ).proj) (f := Hom.points φ) (mappingFibration.leftFibrations_hom hW) hW
    (pullback.lift_snd _ _ _) (fun t => ?_) rfl rfl (Hom.points_proj φ) A
  have hz : N.hom.app _ ((entrySection X default).app _ t) = t := incidence_entrySection t default
  have h := OneLabel.isWeakEquivalence_evalFibre (W := W') hz hW
    (OneLabel.leftAnodyne_markedTriple hz Set.univ trivial (fun _ _ _ => trivial)
      (fun t _ => ⟨t ≫ inv N.hom, by simp⟩) fun f g h _ => (cancel_mono N.hom).1 h)
  refine (congrArg HigherCat.IsWeakEquivalence (pullback.hom_ext ?_ ?_)).mpr h
  · let M := mappingFibration N W'
    have hc : (pullback.fst M.hom (SSet.const (X := Δ[0]) t) ≫ M.hom) ≫ entrySection X default =
        SSet.const ((entrySection X default).app _ t) := by
      rw [pullback.condition, SSet.comp_const, SSet.const_comp]
    have hp : pullback.fst M.hom (SSet.const (X := Δ[0]) t) ≫ entryPair X W default =
        OneLabel.fibrePair (W := W') hz := by
      refine pullback.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((Category.comp_id _).trans (pullback.lift_fst _ _ _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans (hc.trans (pullback.lift_snd _ _ _).symm)))
    refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans ?_)
      exact (Category.assoc _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine pullback.condition.trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w
        (mappingFibration.eval N W'))).trans ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
      exact (OneLabel.const_comp_hom hz).trans (SSet.comp_const _ _).symm
  · exact (pullback.lift_snd _ _ _).trans
      ((Category.comp_id _).trans (pullback.lift_snd _ _ _).symm)

variable {S Z W : Prestack k} (f : Z ⟶ W) (σ : S ⟶ spreadPrestack X W κ)

/-- **Lifts of maps near one point** along `f` are lifts of their values. -/
theorem isPointwiseEquivalence_fibreProductMap_entryValue : IsPointwiseEquivalence
    (IntegralKernel.fibreProductMap (f := spreadMap X f κ) (g := σ) (f' := f)
      (g' := σ ≫ entryValue X W default) (entryValue X Z default) (𝟙 S) (entryValue X W default)
      (spreadMap_entryValue X f default).symm (Category.id_comp _)) := by
  have e : spreadMap X f κ ≫ prod.lift (entryValue X W (default : κ)) (spreadProj X W κ) =
      prod.lift (entryValue X Z (default : κ)) (spreadProj X Z κ) ≫
        prod.map f (𝟙 (tuplesDeRham X κ)) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.map_fst, ← Category.assoc,
        prod.lift_fst, spreadMap_entryValue]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.map_snd, ← Category.assoc,
        prod.lift_snd, spreadMap_proj, Category.comp_id]
  obtain ⟨θ, hθ, h₁, h₂, h₃⟩ := exists_isPointwiseEquivalence_of_comm (f := spreadMap X f κ)
    (g := σ) (f' := prod.map f (𝟙 (tuplesDeRham X κ)))
    (isPointwiseEquivalence_lift_entryValue X κ Z) (isPointwiseEquivalence_id S)
    (isPointwiseEquivalence_lift_entryValue X κ W) e (Category.id_comp _).symm
  let c := prod.fst W (tuplesDeRham X κ)
  have hc : leftFibrations (Hom.points c) := MorphismProperty.pullback_fst
    (P := leftHornInclusions.{u + 1}.rlp) W.proj _ (tuplesDeRham X κ).property
  have h := exists_trivialFibration_fibreProduct (d := 𝟙 S)
    (r' := σ ≫ prod.lift (entryValue X W (default : κ)) (spreadProj X W κ))
    (r := σ ≫ entryValue X W default)
    (by rw [Category.assoc, prod.lift_fst, Category.id_comp]) hc
    (isPullback_prodMap f (tuplesDeRham X κ))
  rw [Category.id_comp] at h
  obtain ⟨M, m₁, m₂, m₃, hM⟩ := h
  refine (congrArg IsPointwiseEquivalence (fibreProduct.hom_ext ?_ ?_ ?_)).mpr
    (hθ.comp (isPointwiseEquivalence_of_rlp hM))
  · rw [IntegralKernel.fibreProductMap_fst, Category.assoc, m₁, ← Category.assoc, h₁,
      Category.assoc, prod.lift_fst]
  · rw [IntegralKernel.fibreProductMap_snd, Category.assoc, m₂, h₂]
  · have h₄ : M.hom.left ≫ fibreProduct.path f (σ ≫ entryValue X W default) =
        fibreProduct.path _ _ ≫ VerticalPath.map c.hom.left (Over.w c.hom) := by
      refine VerticalPath.hom_ext _ ?_
      rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        VerticalPath.map_ev]
      exact m₃.trans (Category.assoc _ _ _)
    refine (IntegralKernel.fibreProductMap_path _ _ _ _ _).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (θ.hom.left ≫ ·) h₄).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (VerticalPath.hom_ext _ ?_))
    rw [comp_whiskerRight, Category.assoc, VerticalPath.map_ev, VerticalPath.map_ev,
      ← Category.assoc, VerticalPath.map_ev, Category.assoc]
    exact congrArg (_ ≫ ·) (fibreProduct.left_congr (prod.lift_fst _ _))

end MainEquivalence

end
