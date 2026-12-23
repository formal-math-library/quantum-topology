import Canon.Lemmas.MainEquivalence.Families.ImagedObjects
import Canon.Lemmas.MainEquivalence.Families.RootReading

/-!
# Families read at chains with chosen images

The chains over one operation with chosen images over the operations under it give points of the
spaces over these operations.  So tuples of sections of a family on correspondences have readings on
the prestack of such chains.  They commute with maps of operations on the nose.

## Main definitions and results

* `SatakeTheory.MainEquivalence.imagedFamily`: the points.
* `SatakeTheory.MainEquivalence.imagedReading`: the readings.
* `SatakeTheory.MainEquivalence.imagedReading_along`: they are natural in the operation.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Sections SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) (ρ σ : Operation π)

/-- The images of objects over `ρ`. -/
abbrev chainImages : Under ρ × (imagedPrestack q hlift hfac ρ).obj ⥤ C :=
  ImagedObject.imageFunctor q ρ (isStronglyCocartesian_of_factors q hfac) ⋙ F

include hF in
theorem chainImages_comp : chainImages (hlift := hlift) (hfac := hfac) (F := F) ρ ⋙ p =
    (Under.forget ρ).prod (imagedPrestack q hlift hfac ρ).p :=
  (congrArg (ImagedObject.imageFunctor q ρ (isStronglyCocartesian_of_factors q hfac) ⋙ ·)
    hF).trans (ImagedObject.imageFunctor_comp q _)

/-- **The points of objects over one operation with their images.** -/
def imagedFamily : UnderFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (Prestack.dgPoints.algebra (imagedPrestack q hlift hfac ρ).deRham) ρ where
  path := lift (snd _ _) (fst _ _) ≫ chainPoints hc (chainImages_comp hF ρ)
  path_toOperation := by
    rw [Category.assoc, chainPoints_operation, lift_fst_assoc]
  path_base := by
    rw [Category.assoc, chainPoints_algebra, lift_snd_assoc]

variable {ρ σ} in
/-- **They are natural** in the operation. -/
theorem imagedFamily_along (u : ρ ⟶ σ) :
    _ ◁ nerveMap (Under.map u) ≫ (imagedFamily (hlift := hlift) (hfac := hfac) hc hF ρ).path =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (imagedAlong u)) ▷ _ ≫
        (imagedFamily (hlift := hlift) (hfac := hfac) hc hF σ).path := by
  let Φ : Under σ × (imagedPrestack q hlift hfac ρ).obj ⥤ C :=
    (Under.map u).prod (𝟭 _) ⋙ chainImages (hlift := hlift) (hfac := hfac) (F := F) ρ
  have hΦ : Φ ⋙ p = (Under.forget σ).prod (imagedPrestack q hlift hfac ρ).p :=
    congrArg ((Under.map u).prod (𝟭 _) ⋙ ·) (chainImages_comp hF ρ)
  have h₁ := map_chainPoints hc (chainImages_comp (hlift := hlift) (hfac := hfac) hF ρ)
    (Under.map u) (BasedFunctor.id _) hΦ rfl rfl
  have h₂ := map_chainPoints hc (chainImages_comp (hlift := hlift) (hfac := hfac) hF σ)
    (𝟭 _) (imagedAlong u) hΦ rfl (congrArg (· ⋙ F) (ImagedObject.along_imageFunctor q
      (isStronglyCocartesian_of_factors q hfac) u))
  have e : Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
      (BasedFunctor.id (imagedPrestack q hlift hfac ρ).toBasedCategory)) = 𝟙 _ :=
    Prestack.dgPointsMap_id _
  have e' : nerveMap (𝟭 (Under σ)) = 𝟙 _ := rfl
  refine Eq.trans ?_ ((lift (snd _ _) (fst _ _) ≫= h₁.trans h₂.symm).trans ?_)
  · rw [e, lift_map_assoc, Category.comp_id, imagedFamily, comp_lift_assoc, whiskerLeft_snd,
      whiskerLeft_fst]
  · rw [e', lift_map_assoc, Category.comp_id, imagedFamily, comp_lift_assoc,
      whiskerRight_snd, whiskerRight_fst]

/-- **The sections of a family at objects over one operation with their images.** -/
abbrev imagedReading : pullback (nerveMap (RootTuple.operator ρ)) (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _) (moduleFamilyProj k)) ⟶
    constantFamily (Prestack.dgPoints.algebra (imagedPrestack q hlift hfac ρ).deRham)
      (moduleFamilyProj k) :=
  rootReading (moduleFamilyProj k) (imagedFamily hc hF ρ)

variable {ρ σ} in
/-- **Readings are natural** in the operation. -/
theorem imagedReading_along (u : ρ ⟶ σ) :
    pullback.lift (pullback.fst (nerveMap (RootTuple.operator σ)) (correspondenceFamily.proj
          (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _) (moduleFamilyProj k)) ≫
          nerveMap (RootTuple.along u)) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition) ≫
          imagedReading (hlift := hlift) (hfac := hfac) hc hF ρ =
      imagedReading (hlift := hlift) (hfac := hfac) hc hF σ ≫ constantFamily.pullback _ _
        (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (imagedAlong u)))
          (Prestack.dgPointsMap_algebra _) :=
  rootReading_square _ u _ _ (imagedFamily_along hc hF u)

end SatakeTheory.MainEquivalence

end
