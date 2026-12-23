import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.SectionsFibration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.SubsetFamily

/-!
# Restriction to smaller subsets is a left fibration

Over a family of finite subsets of the points of a curve there is the prestack of the pairs of an
index and a map to `W` from the de Rham stack of the neighbourhood of its subset.  Restriction of
these maps to smaller subsets is a left fibration.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `FurtherNotions.spreadOver.leftFibrations_shrink`
* `SatakeTheory.CoarseFunctor.leftFibrations_spreads_map`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral

noncomputable section

namespace FurtherNotions.spreadOver

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (W : Prestack k)
  {N N' : CommAlgCat.{u} k ⥤ Type u} {β : N ⟶ finiteSubsets (Prestack.algebraPoints X)}
  {β' : N' ⟶ finiteSubsets (Prestack.algebraPoints X)}

/-- The graphs of smaller subsets are a part of the graphs of the larger ones. -/
theorem mono_partMap_incidenceInclusion {α : N ⟶ finiteSubsets (Prestack.algebraPoints X)}
    (h : ∀ R n, (α.app R n).1 ⊆ (β.app R n).1) :
    Mono (mappingFibration.partMap (incidenceInclusion X α β h)
      (incidenceInclusion_hom X α β h)).left := by
  let j := mappingFibration.partMap (incidenceInclusion X α β h) (incidenceInclusion_hom X α β h)
  have e₁ : j.left ≫ pullback.fst _ _ = incidenceInclusion X α β h := pullback.lift_fst _ _ _
  have e₂ : j.left ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  refine ⟨fun {K} a b e => ?_⟩
  have h₁ : a ≫ incidenceInclusion X α β h = b ≫ incidenceInclusion X α β h := by
    rw [← e₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) e
  have h₂ : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ := by
    rw [← e₂, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) e
  refine pullback.hom_ext (ranIncidence_hom_ext ?_ ?_) h₂
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, h₂, Category.assoc]
  · rw [Category.assoc, Category.assoc, ← incidenceInclusion_point X α β h, ← Category.assoc, h₁,
      Category.assoc]

/-- **Restriction to smaller subsets is a left fibration.** -/
theorem leftFibrations_shrink (φ : N ⟶ N')
    (h : ∀ R n, (β'.app R (φ.app R n)).1 ⊆ (β.app R n).1) :
    SSet.leftFibrations (Prestack.Hom.points (shrink W φ h)) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory ((functorDeRham k).obj N).points := by
    have := ((functorDeRham k).obj N).property.innerFibration
    exact SSet.quasicategory_of_innerFibration ((functorDeRham k).obj N).proj
  have h₁ := mappingFibration.leftFibrations_change (π := (Prestack.ranSpace X).proj) (W₀ := W.obj)
    (isDiscreteLeftFibration_familyMap X (φ ≫ β')) (isDiscreteLeftFibration_familyMap X β)
    ((Prestack.Hom.points_proj (familyMap X (φ ≫ β'))).trans
      (Prestack.Hom.points_proj (familyMap X β)).symm)
    (incidenceInclusion X (φ ≫ β') β h) (incidenceInclusion_hom X (φ ≫ β') β h) W.property
    (mono_partMap_incidenceInclusion h)
  have h₂ : SSet.leftFibrations (Prestack.Hom.points ((functorDeRham k).map φ)) :=
    (Prestack.isDiscreteLeftFibration_functorDeRham N').leftFibrations_of_comp
      (Prestack.Hom.points_proj _) ((functorDeRham k).obj N).property
  have e : (functorDeRham k).map φ ≫ familyMap X β' = familyMap X (φ ≫ β') :=
    ((functorDeRham k).map_comp φ β').symm
  have h₃ : SSet.leftFibrations (Prestack.Hom.points (map W ((functorDeRham k).map φ) e)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_map W _ e).flip h₂
  have e₁ : pullback.lift (spreadRestrict X W (φ ≫ β') β h) (pullback.snd _ _)
      (spreadRestrict_proj X W (φ ≫ β') β h) ≫
        Prestack.Hom.points (map W ((functorDeRham k).map φ) e) =
      Prestack.Hom.points (shrink W φ h) := by
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst _ _ _))).trans (pullback.lift_fst _ _ _).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd_assoc _ _ _ _))).trans (pullback.lift_snd _ _ _).symm
  rw [← e₁]
  exact MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _ h₁ h₃

end FurtherNotions.spreadOver

/-- **Maps of families give left fibrations of prestacks.** -/
theorem SatakeTheory.CoarseFunctor.leftFibrations_spreads_map {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} (W : Prestack k) {A B : SubsetFamily X} (f : A ⟶ B) :
    SSet.leftFibrations (Prestack.Hom.points ((spreads X W).map f)) :=
  FurtherNotions.spreadOver.leftFibrations_shrink W f.index f.subset_le

end
