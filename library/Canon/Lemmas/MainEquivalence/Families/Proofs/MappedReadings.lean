import Canon.Lemmas.MainEquivalence.Families.ImagedMaps
import Canon.Lemmas.MainEquivalence.Families.Proofs.HomotopyReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.SheafValues

/-!
# Readings at objects with their images under a functor

A functor over the operations and algebras carries objects with chosen images to such objects.  The
readings of a family at the former are the inverse images of those at the latter, on the nose.

## Main results

* `SatakeTheory.MainEquivalence.rootReading_pullback`: readings at points that come from others.
* `SatakeTheory.MainEquivalence.imagedReading_imagedMap`: readings at objects with their images.
* `SatakeTheory.MainEquivalence.homotopyReading_imagedMap`: the same on homotopy categories.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Sections SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Readings at points that come from other points** are inverse images. -/
theorem rootReading_pullback {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {B E W K K' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {a : K ⟶ B} {a' : K' ⟶ B}
    {p : E ⟶ B ⊗ NFin.{w}} {ρ : Operation π} {P : UnderFamily ω β a ρ} {P' : UnderFamily ω β a' ρ}
    (g : K' ⟶ K) (hg : g ≫ a = a') (h : g ▷ _ ≫ P.path = P'.path) :
    rootReading p P ≫ constantFamily.pullback a p g hg = rootReading p P' := by
  refine span_pullback (RootTuple.positions ρ) p _ _ _ _ _ _ ?_ _ _
  rw [rootTuplePoints, keptMap, rootTuplePoints, comp_lift_assoc, pullback.lift_fst_assoc,
    pullback.lift_snd_assoc, Category.assoc, whiskerLeft_snd, ← h, lift_whiskerRight_assoc,
    Category.assoc]

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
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
  {hlift' : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac' : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) (ρ : Operation π)

omit [CharZero k] in
/-- The points of objects with their images are those of their images. -/
theorem imagedFamily_imagedMap :
    Prestack.dgPointsMap (deRhamMap (imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift')
        (hfac' := hfac') hF ρ)) ▷ _ ≫
          (imagedFamily (q := p) (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc rfl ρ).path =
      (imagedFamily (hlift := hlift) (hfac := hfac) hc hF ρ).path := by
  have h := map_chainPoints hc
    (chainImages_comp (q := p) (hlift := hlift') (hfac := hfac') (F := 𝟭 C) rfl ρ)
    (𝟭 _) (imagedMap (hlift := hlift) (hfac := hfac) hF ρ) (chainImages_comp hF ρ) rfl
      (ImagedObject.map_imageFunctor hF ρ (isStronglyCocartesian_of_factors q hfac)
        (isStronglyCocartesian_of_factors p hfac')).symm
  have e : nerveMap (𝟭 (Under ρ)) = 𝟙 _ := rfl
  refine Eq.trans ?_ (lift (snd _ _) (fst _ _) ≫= h)
  rw [e, lift_map_assoc, Category.comp_id, imagedFamily, comp_lift_assoc, whiskerRight_snd,
    whiskerRight_fst]

/-- **Readings at objects with their images** are inverse images of those at their images. -/
theorem imagedReading_imagedMap :
    imagedReading (q := p) (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc rfl ρ ≫
        pullValues (deRhamMap (imagedMap (hlift := hlift) (hfac := hfac) hF ρ)) =
      imagedReading (hlift := hlift) (hfac := hfac) hc hF ρ :=
  rootReading_pullback
    (P := imagedFamily (q := p) (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc rfl ρ)
    (P' := imagedFamily (hlift := hlift) (hfac := hfac) hc hF ρ)
    (Prestack.dgPointsMap (deRhamMap (imagedMap hF ρ))) (Prestack.dgPointsMap_algebra _)
      (imagedFamily_imagedMap hc hF ρ)

variable {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)

/-- **Readings on homotopy categories** are inverse images of those at the images. -/
theorem homotopyReading_imagedMap :
    homotopyReading (q := p) (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc rfl hα m hm ρ ⋙
        mapHo (pullValues (deRhamMap (imagedMap (hlift := hlift) (hfac := hfac) hF ρ))) =
      homotopyReading (hlift := hlift) (hfac := hfac) hc hF hα m hm ρ := by
  let ℓ := pullback.lift (pullback.fst (nerveMap (RootTuple.operator ρ)) α) (pullback.snd _ _ ≫ m)
    (familyMap_condition m hm _)
  have h := imagedReading_imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift')
    (hfac' := hfac') hc hF ρ
  have h₁ : mapHo (ℓ ≫ imagedReading (q := p) (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc
      rfl ρ) ⋙ mapHo (pullValues (deRhamMap (imagedMap (hlift := hlift) (hfac := hfac) hF ρ))) =
        mapHo (ℓ ≫ imagedReading (hlift := hlift) (hfac := hfac) hc hF ρ) := by
    rw [← h, ← mapHo_comp, Category.assoc]
  exact congrArg (baseChangeHo _ hα ⋙ ·) h₁

end SatakeTheory.MainEquivalence

end
