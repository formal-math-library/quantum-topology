import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanCouniversal
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedRan

/-!
# Couniversal arrows over the Ran space with marked points

Evaluation on finite subsets with marks is the strict base change of evaluation over the Ran space,
so it has the same fibres over affines, and sheaves can be pushed forward along it.  An arrow out of
a pullback through which all such arrows factor uniquely keeps this property on the powers of the
curve that map to the finite subsets with marks.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.isPullback_markedEvaluation`: the strict base change.
* `SatakeTheory.exists_couniversal_markedEvaluation`: pushforward.
* `SatakeTheory.bijective_couniversal_restrictToTuple`: its restriction to powers of the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat Simplicial Opposite SSet
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open scoped Cardinal

noncomputable section

namespace SatakeTheory

section Fibres

variable {k : Type u} [Field k] [CharZero k]

/-- **Affineness of the fibres passes to strict base changes along left fibrations.** -/
theorem isAffineMorphism_fibreToProd_of_comp {U W L Y W₀ Y₀ : Prestack k} (p : Y ⟶ L) (g : Y ⟶ W)
    (s : W₀ ⟶ W) (hs : SSet.leftFibrations s.hom.left) (res : Y₀ ⟶ W₀) (t : Y₀ ⟶ Y)
    (h : IsPullback res.hom.left t.hom.left s.hom.left g.hom.left) (u : U ⟶ W₀)
    (haff : IsAffineMorphism (Hom.points (fibreToProd p (u ≫ s) g))) :
    IsAffineMorphism (Hom.points (fibreToProd (t ≫ p) u res)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have w : res ≫ s = t ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  obtain ⟨ι, hι₁, hι₂, hι⟩ : ∃ ι : Y₀ ⟶ fibreProduct s g,
      ι ≫ fibreProduct.fst s g = res ∧ ι ≫ fibreProduct.snd s g = t ∧ IsPointwiseEquivalence ι :=
    ⟨_, fibreProduct.lift_fst _ _ w, fibreProduct.lift_snd _ _ w,
      isPointwiseEquivalence_lift_left hs h w⟩
  subst hι₁ hι₂
  let κ : fibreProduct u (ι ≫ fibreProduct.fst s g) ⟶ fibreProduct u (fibreProduct.fst s g) :=
    fibreProduct.mapRight u ι rfl
  let Φ := fibreToProd (fibreProduct.snd s g ≫ p) u (fibreProduct.fst s g)
  have hκ : InfinityCat.IsEquivalence (Hom.points κ) :=
    isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_of_isPullback_left hι
      (fibreProduct.leftFibrations_snd _ _) (fibreProduct.isPullback_mapRight_snd _ _ ι))
  have hρ : InfinityCat.IsEquivalence (Hom.points (fibreProduct.pasteFst u s g)) :=
    isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_lift_right
      (fibreProduct.leftFibrations_fst s g) (fibreProduct.isPullback_fst_mapLeft u s g) _)
  have := pointSlice.quasicategory_base (prod L U)
  have := pointSlice.quasicategory_base (fibreProduct u (fibreProduct.fst s g))
  have e₁ : κ ≫ Φ = fibreToProd ((ι ≫ fibreProduct.snd s g) ≫ p) u
      (ι ≫ fibreProduct.fst s g) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, fibreProduct.mapRight_snd_assoc,
        Category.assoc]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, fibreProduct.mapRight_fst]
  have e₂ : fibreProduct.pasteFst u s g ≫ Φ = fibreToProd p (u ≫ s) g := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, fibreProduct.pasteFst,
        fibreProduct.lift_snd_assoc, fibreProduct.mapLeft_snd_assoc]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, fibreProduct.pasteFst,
        fibreProduct.lift_fst]
  rw [← e₁]
  exact (isAffineMorphism_of_isEquivalence hκ).comp
    (IsAffineMorphism.of_isEquivalence_comp (ρ := Hom.points Φ)
      (i := Hom.points (fibreProduct.pasteFst u s g))
      (e₂.symm ▸ haff : IsAffineMorphism (Hom.points (fibreProduct.pasteFst u s g ≫ Φ))) hρ)

end Fibres

section Squares

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (ι : Type u)

/-- The set of a finite subset with marks is a left fibration to the Ran space. -/
theorem leftFibrations_markedRan_subset :
    SSet.leftFibrations (Hom.points (markedRan.subset X ι)) :=
  (isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp
    (Hom.points_proj (markedRan.subset X ι)) (markedRan X ι).property

/-- Forgetting the marks is a left fibration. -/
theorem leftFibrations_markedSpread_toSpread :
    SSet.leftFibrations (Hom.points (markedSpread.toSpread X W ι)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (markedSpread.isPullback X W ι).flip (leftFibrations_markedRan_subset X ι)

/-- **Evaluation on finite subsets with marks is the strict base change** of evaluation over the
Ran space. -/
theorem isPullback_markedEvaluation :
    IsPullback (Hom.points (markedEvaluation X W ι))
      (Hom.points (Prestack.prod.map (𝟙 (localSystems X W)) (markedRan.subset X ι)))
      (Hom.points (markedSpread.toSpread X W ι)) (Hom.points (ranEvaluation X W)) := by
  have e : markedEvaluation X W ι ≫ markedSpread.toSpread X W ι =
      Prestack.prod.map (𝟙 _) (markedRan.subset X ι) ≫ ranEvaluation X W :=
    markedSpread.lift_toSpread _ _ _
  refine (IsPullback.of_bot ?_ (congrArg (fun m : _ ⟶ ranSpread X W => Hom.points m) e).symm
    (markedSpread.isPullback X W ι)).flip
  rw [show Hom.points (markedEvaluation X W ι) ≫ Hom.points (markedSpread.toRan X W ι) =
      Limits.pullback.snd _ _ from congrArg (fun m : _ ⟶ markedRan X ι => Hom.points m)
        (markedSpread.lift_toRan _ _ _),
    show Hom.points (ranEvaluation X W) ≫ Hom.points (ranSpreadProj X W) =
      Limits.pullback.snd _ _ from Over.w (mappingFibration.comap _ _ _)]
  refine IsPullback.of_right ?_ (Limits.pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [Hom.points_proj (markedRan.subset X ι), show Hom.points (Prestack.prod.map
      (𝟙 (localSystems X W)) (markedRan.subset X ι)) ≫ Limits.pullback.fst _ _ =
        Limits.pullback.fst _ _ from (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)]
  exact IsPullback.of_hasPullback _ _

variable {ι} {κ : Type u} [Finite κ] [Nonempty κ] (u : ι → κ)

/-- The prestack over tuples is a left fibration over the one for finite subsets with marks. -/
theorem leftFibrations_spreadMarked : SSet.leftFibrations (Hom.points (spreadMarked X W u)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_spreadMarked X W u).flip
    ((isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp
      (Hom.points_proj (tupleMarked X u)) (tuplesDeRham X κ).property)

end Squares

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (hL : IsPerfectArtinStack (localSystems X W))
  (haff : ∀ (I : SurjectionIndex.{u}) (U : Prestack k)
    (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
    (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
      IsAffineMorphism (dgPointsMap (pathReplacement.proj
        (fibreToProd (forgetTuple X W (ULift.down I).carrier) u₀
          (restrictToTuple X W (ULift.down I).carrier)))))
  (ι : Type u)

include hL haff in
/-- Evaluation on finite subsets with marks has perfect fibres over affines. -/
theorem qcoh_perfect_fibres_markedEvaluation (U : Prestack k) (u : U ⟶ markedSpread X W ι)
    (hU : ∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) :
    InfinityCat.IsCompactlyGenerated.{u}
        (QCoh (fibreProduct u (markedEvaluation X W ι)) : SSet.{u + 1}) ∧
      ∀ x : (QCoh (fibreProduct u (markedEvaluation X W ι)) : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x ↔
          InfinityCat.IsDualisable (qcohProj (fibreProduct u (markedEvaluation X W ι))) x :=
  qcoh_perfect_fibres_of_affine (Prestack.prod.map (𝟙 _) (markedRan.subset X ι) ≫
      Prestack.prod.fst _ _) _ hL (fun U u hU =>
    isAffineMorphism_fibreToProd_of_comp (Prestack.prod.fst _ _) (ranEvaluation X W)
      (markedSpread.toSpread X W ι) (leftFibrations_markedSpread_toSpread X W ι) _ _
      (isPullback_markedEvaluation X W ι) u
      (isAffineMorphism_points_fibreToProd_ranEvaluation X W haff U _ hU)) U u hU

include hL haff in
/-- **Pushforward along evaluation on finite subsets with marks.** -/
theorem exists_couniversal_markedEvaluation
    (y : (QCoh (Prestack.prod (localSystems X W) (markedRan X ι)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (g : (QCoh (markedSpread X W ι) : SSet.{u + 1}) _⦋0⦌)
      (θ : Edge ((underlyingPullback (markedEvaluation X W ι)).app _ g) y),
      ∀ Z, Function.Bijective (pullbackThen (markedEvaluation X W ι) (edgeHo θ) Z) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨G, ⟨adj⟩, -⟩ := exists_cocontinuous_pushforward_of_perfect_fibres
    (markedEvaluation X W ι) (qcoh_perfect_fibres_markedEvaluation X W hL haff ι)
    (quasicategory_qcoh _) (quasicategory_qcoh _)
  obtain ⟨g, θ, h, -⟩ := exists_edge_counit (markedEvaluation X W ι)
    adj.homotopyCategoryAdjunction y (fun _ _ => True) trivial
  exact ⟨g, θ, h⟩

include hL haff in
/-- **Pushforward along evaluation commutes with restriction to the powers of the curve** that map
to the finite subsets with marks. -/
theorem bijective_couniversal_restrictToTuple {ι : Type u} {κ : Type u} [Finite κ] [Nonempty κ]
    (u : ι → κ) {g : (QCoh (markedSpread X W ι) : SSet.{u + 1}) _⦋0⦌}
    {y : (QCoh (Prestack.prod (localSystems X W) (markedRan X ι)) : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge ((underlyingPullback (markedEvaluation X W ι)).app _ g) y)
    (hθ : ∀ Z, Function.Bijective (pullbackThen (markedEvaluation X W ι) (edgeHo θ) Z))
    (m : Edge ((underlyingPullback (restrictToTuple X W κ)).app _
        ((underlyingPullback (spreadMarked X W u)).app _ g))
      ((underlyingPullback (withTuplesMarked X W u)).app _ y))
    (hm : m.edge = (underlyingPullback (withTuplesMarked X W u)).app _ θ.edge) :
    ∀ Z, Function.Bijective (pullbackThen (restrictToTuple X W κ) (edgeHo m) Z) :=
  have := quasicategory_dgAlgebra k
  bijective_couniversal_of_isPullback (markedEvaluation X W ι)
    (qcoh_perfect_fibres_markedEvaluation X W hL haff ι) (spreadMarked X W u)
    (leftFibrations_spreadMarked X W u) (restrictToTuple X W κ) (withTuplesMarked X W u)
    (isPullback_restrictToTuple X W u).flip (restrictToTuple_spreadMarked X W u) θ hθ m hm

end SatakeTheory

end
