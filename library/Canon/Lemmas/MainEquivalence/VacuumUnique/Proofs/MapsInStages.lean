import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductSquares
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MapsAlong

/-!
# Maps along a morphism in stages

Let `c` be the maps from a sheaf `y₁` on `Z₁` to the values of `κ`, and `κ` the maps along the
projection of a product with `Z₂` from a sheaf `y₂` on `Z₂`.  Then `c` is the maps from the exterior
product of `y₁` and `y₂` on `Z₁ × Z₂`.

## Main results

* `MainEquivalence.VacuumUnique.IsMapsAlong.stages`,
  `MainEquivalence.VacuumUnique.IsMapsAlong.stages_right`: maps from an exterior product.
* `MainEquivalence.VacuumUnique.IsMapsAlong.comp_equivalence`: equivalent spaces.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap prodLift)

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [CharZero k] {Y : SSet.{u + 1}}

section Stages

variable [Quasicategory (DGAlgebra k)]

/-- Maps in two stages, for products `P` of `A` with `W` and `P'` of `A` with `W'`. -/
theorem IsMapsAlong.stages_of_isPullback {A W P W' P' : Prestack k} {q : P ⟶ A} {p : P ⟶ W}
    {q' : P' ⟶ A} {p' : P' ⟶ W'} (hq : IsPullback (dgPointsMap q) (dgPointsMap p)
      (dgPointsMap (toPoint A)) (dgPointsMap (toPoint W)))
    (hq' : IsPullback (dgPointsMap q') (dgPointsMap p') (dgPointsMap (toPoint A))
      (dgPointsMap (toPoint W')))
    (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra A))
    (hp : leftFibrations (Prestack.Hom.points p)) {g : W' ⟶ W} {a : P' ⟶ P}
    (w : a ≫ p = p' ≫ g) (hw : a ≫ q = q')
    (sq : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points p') (Prestack.Hom.points p)
      (Prestack.Hom.points g)) (hW' : HasPushforward (toPoint W'))
    {x y : (QCoh A : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorWith x (SSet.const y : Δ[0] ⟶ QCoh A) (SSet.const (structureSheaf A)))
    {x' y' : (QCoh W' : SSet.{u + 1}) _⦋0⦌}
    (h' : IsTensorWith x' (SSet.const y' : Δ[0] ⟶ QCoh W') (SSet.const (structureSheaf W')))
    {Q : Y ⟶ QCoh P} {κ : Y ⟶ QCoh W} {c : Y ⟶ QCoh (point k)}
    (hκ : IsMapsAlong p ((underlyingPullback q).app _ y) Q κ)
    (hc : IsMapsAlong (toPoint W') y' (κ ≫ underlyingPullback g) c)
    {z : (QCoh P' : SSet.{u + 1}) _⦋0⦌} (hz : IsTensorWith ((underlyingPullback q').app _ y)
      (SSet.const ((underlyingPullback p').app _ y') : Δ[0] ⟶ QCoh P') (SSet.const z)) :
    IsMapsAlong (toPoint P') z (Q ≫ underlyingPullback a) c := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgPoints W'
  have hl' : leftFibrations (dgPointsMap p') :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hq'
      (leftFibrations_dgPointsMap _ A.property)
  have hp' : HasPushforward p' := exists_adjunction_of_extensions hm.1 p' rfl
    (hm.1.of_isPullback isPullback_moduleOneProj) (exists_pushforward_of_hasCompactUnits p' hl'
      (hasCompactUnits_dgPointsMap hq' hA).2).1 (quasicategory_qcoh _) (quasicategory_qcoh _)
  have hu := isTensorWith_pullback_unit h q
  have e : (underlyingPullback a).app _ ((underlyingPullback q).app _ y) =
      (underlyingPullback q').app _ y := by
    rw [← NatTrans.comp_app_apply, ← underlyingPullback_comp, hw]
  have key := (hκ.baseChange hp (exists_pushforward_of_hasCompactUnits p
    (leftFibrations_dgPointsMap _ hp) (hasCompactUnits_dgPointsMap hq hA).2).1 w
      (isPullback_dgPointsMap_of_points sq w) hp' hu).comp hp' hW'
        (isTensorWith_pullback_unit hu a) h' (z := z) (e.symm ▸ hz) hc
  rwa [comp_toPoint_eq] at key

variable {G Z₁ Z₂ : ClassicalPrestack k} {x₁ y₁ : (QCoh Z₁.deRham : SSet.{u + 1}) _⦋0⦌}
  (h₁ : IsTensorWith x₁ (SSet.const y₁ : Δ[0] ⟶ QCoh Z₁.deRham)
    (SSet.const (structureSheaf Z₁.deRham))) {x₂ y₂ : (QCoh Z₂.deRham : SSet.{u + 1}) _⦋0⦌}
  (h₂ : IsTensorWith x₂ (SSet.const y₂ : Δ[0] ⟶ QCoh Z₂.deRham)
    (SSet.const (structureSheaf Z₂.deRham))) {κ : Y ⟶ QCoh G.deRham} {c : Y ⟶ QCoh (point k)}
  {z : (QCoh (Z₁.prod Z₂).deRham : SSet.{u + 1}) _⦋0⦌}

include h₁ h₂

/-- **Maps in two stages** are maps from the exterior product of the two sheaves. -/
theorem IsMapsAlong.stages (hZ₂ : HasCompactUnits (isModuleFamily_moduleFamilyProj k)
      (𝟙 (DGAlgebra k)) (dgPoints.algebra Z₂.deRham)) (hZ₁ : HasPushforward (toPoint Z₁.deRham))
    {ρ : Z₁.toBasedCategory ⥤ᵇ G.toBasedCategory} {Q : Y ⟶ QCoh (G.prod Z₂).deRham}
    (hκ : IsMapsAlong (deRhamMap (prodFst G Z₂))
      ((underlyingPullback (deRhamMap (prodSnd G Z₂))).app _ y₂) Q κ)
    (hc : IsMapsAlong (toPoint Z₁.deRham) y₁ (κ ≫ underlyingPullback (deRhamMap ρ)) c)
    (hz : IsTensorWith ((underlyingPullback (deRhamMap (prodSnd Z₁ Z₂))).app _ y₂)
      (SSet.const ((underlyingPullback (deRhamMap (prodFst Z₁ Z₂))).app _ y₁) :
        Δ[0] ⟶ QCoh (Z₁.prod Z₂).deRham) (SSet.const z)) :
    IsMapsAlong (toPoint _) z (Q ≫ underlyingPullback (deRhamMap (timesMap ρ Z₂))) c := by
  have hq (A : ClassicalPrestack k) :=
    (isPullback_dgPointsMap_toPoint (LanglandsTheory.isIso_deRhamProdComparison A Z₂)).flip
  have w : deRhamMap (timesMap ρ Z₂) ≫ deRhamMap (prodFst G Z₂) =
      deRhamMap (prodFst Z₁ Z₂) ≫ deRhamMap ρ :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm
  exact IsMapsAlong.stages_of_isPullback (hq G) (hq Z₁) hZ₂
    (ClassicalPrestack.leftFibrations_points_deRhamMap _ (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.{u + 1}.rlp) (LanglandsTheory.isPullback_pointsMap_prod G Z₂).flip
        Z₂.leftFibrations_pointsProjection)) w (deRhamMap_timesMap_snd ρ Z₂)
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_timesMap ρ Z₂).flip w) hZ₁ h₂ h₁ hκ
      hc hz

/-- **Maps in two stages**, those from the second factor last. -/
theorem IsMapsAlong.stages_right (hZ₁ : HasCompactUnits (isModuleFamily_moduleFamilyProj k)
      (𝟙 (DGAlgebra k)) (dgPoints.algebra Z₁.deRham)) (hZ₂ : HasPushforward (toPoint Z₂.deRham))
    {ρ : Z₂.toBasedCategory ⥤ᵇ G.toBasedCategory} {Q : Y ⟶ QCoh (Z₁.prod G).deRham}
    (hκ : IsMapsAlong (deRhamMap (prodSnd Z₁ G))
      ((underlyingPullback (deRhamMap (prodFst Z₁ G))).app _ y₁) Q κ)
    (hc : IsMapsAlong (toPoint Z₂.deRham) y₂ (κ ≫ underlyingPullback (deRhamMap ρ)) c)
    (hz : IsTensorWith ((underlyingPullback (deRhamMap (prodFst Z₁ Z₂))).app _ y₁)
      (SSet.const ((underlyingPullback (deRhamMap (prodSnd Z₁ Z₂))).app _ y₂) :
        Δ[0] ⟶ QCoh (Z₁.prod Z₂).deRham) (SSet.const z)) :
    IsMapsAlong (toPoint _) z (Q ≫ underlyingPullback (deRhamMap
      (prodLift (prodFst Z₁ Z₂) ((prodSnd Z₁ Z₂).comp ρ)))) c := by
  have hq (A : ClassicalPrestack k) :=
    isPullback_dgPointsMap_toPoint (LanglandsTheory.isIso_deRhamProdComparison Z₁ A)
  have w : deRhamMap (prodLift (prodFst Z₁ Z₂) ((prodSnd Z₁ Z₂).comp ρ)) ≫
      deRhamMap (prodSnd Z₁ G) = deRhamMap (prodSnd Z₁ Z₂) ≫ deRhamMap ρ :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm
  exact IsMapsAlong.stages_of_isPullback (hq G) (hq Z₂) hZ₁
    (ClassicalPrestack.leftFibrations_points_deRhamMap _ (leftFibrations_prodSnd Z₁ G)) w
    (LanglandsTheory.deRhamMap_comp_eq _ _)
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_prodSnd Z₁ ρ) w) hZ₂ h₁ h₂ hκ hc hz

end Stages

attribute [local instance] TwoCells.homCategoryQCat

/-- **Maps can be computed after pullback along an equivalence.** -/
theorem IsMapsAlong.comp_equivalence {W W' B : Prestack k} {f : W' ⟶ W}
    (hf : InfinityCat.IsEquivalence (underlyingPullback f)) {p : W ⟶ B} (hp : HasPushforward p)
    {x y : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ QCoh W) (SSet.const (structureSheaf W)))
    {Q : Y ⟶ QCoh W} {c : Y ⟶ QCoh B} (h : IsMapsAlong p y Q c) :
    IsMapsAlong (f ≫ p) ((underlyingPullback f).app _ y) (Q ≫ underlyingPullback f) c := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh W
  have := quasicategory_qcoh W'
  have hW' := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W'
  obtain ⟨R, ⟨a⟩, -, ⟨i⟩, -⟩ :=
    exists_adjoints_of_isEquivalence (Φ := sheafArrow (underlyingPullback f)) hf
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨a⟩
  have hO {A : SSet.{u + 1}} (T : A ⟶ QCoh W') : IsTensorWith (structureSheaf W') T T := by
    obtain ⟨U, hU⟩ := exists_isTensorWith hW' (structureSheaf W') T
    exact hU.congr hW' (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
      (hU.unit hW' (isUnitVertex_structureSheaf (k := k) W'))
  refine IsMapsAlong.comp (x := structureSheaf W') ⟨R, ⟨adj⟩⟩ hp (hO _) hxy (hO _)
    ⟨_, hO _, (isRightAdjointOn_iff adj _ _).2 ?_⟩ h
  have h' : AreNaturallyEquivalent (𝟙 (QCoh W : SSet.{u + 1})) (underlyingPullback f ≫ R.hom) :=
    @InfinityCat.areNaturallyEquivalent_of_isIso _ _ _ _ i.hom i.isIso_hom
  simpa only [Category.comp_id, Category.assoc] using h'.comp_left Q

end MainEquivalence.VacuumUnique

end
