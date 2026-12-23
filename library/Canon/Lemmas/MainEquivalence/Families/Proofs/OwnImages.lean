import Canon.Lemmas.InfinityCat.RelativeLocalization.CartesianCounit
import Canon.Lemmas.MainEquivalence.Families.Proofs.ChainReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedEquivalences
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedPullbacks
import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleComponents
import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions

/-!
# Comparisons of the readings at one position

A tuple with one position is read at its image along the identity alone.  So comparisons of the
readings at chosen images depend on the image at the position, and not on the other images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.RootTuple.alone`: a tuple with one position, at the identity.
* `SatakeTheory.MainEquivalence.ImagedReadings.SeesOwnImages`: readings at such tuples are inverse
  images from the image along the identity.
* `SatakeTheory.MainEquivalence.ImagedReadings.seesOwnImages_ofFamily`: those of a family are.
* `SatakeTheory.MainEquivalence.Comparison.map_app_heq`: comparisons depend on one image.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Sections SatakeTheory.CoarseFunctor
  _root_.MainEquivalence
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap isWeakEquivalence_fibre_deRhamMap)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Maps between inverse images along an equivalence have the same inverse images along morphisms
that agree after it. -/
theorem map_pullValues_heq {k : Type u} [Field k] [CharZero k] {P U V : ClassicalPrestack k}
    {f : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (hf : IsPointEquivalence f)
    {t t' : P.toBasedCategory ⥤ᵇ U.toBasedCategory} (h : t.comp f = t'.comp f)
    {x y : ((truncation 2).obj (valueTensor U.deRham).total).HomotopyCategory}
    (hx : ∃ z, x = (mapHo (pullValues (deRhamMap f))).obj z)
    (hy : ∃ z, y = (mapHo (pullValues (deRhamMap f))).obj z) (g : x ⟶ y) :
    (mapHo (pullValues (deRhamMap t))).map g ≍ (mapHo (pullValues (deRhamMap t'))).map g := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  have : (mapHo (pullValues (deRhamMap f))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_pullValues
      (isWeakEquivalence_fibre_deRhamMap _ fun R _ => hf.isEquivalence_fibre R))
  obtain ⟨g, rfl⟩ := (mapHo (pullValues (deRhamMap f))).map_surjective g
  have e (s : P.toBasedCategory ⥤ᵇ U.toBasedCategory) : mapHo (pullValues (deRhamMap f)) ⋙
      mapHo (pullValues (deRhamMap s)) = mapHo (pullValues (deRhamMap (s.comp f))) :=
    pullValues_comp (deRhamMap_comp' s f).symm
  exact Functor.hcongr_hom ((e t).trans ((congrArg (fun s => mapHo (pullValues (deRhamMap s)))
    h).trans (e t').symm)) g

/-- A functor all of whose values are one initial object is constant. -/
theorem eq_const_of_isInitial {D A : Type*} [Category* D] [Category* A] {F : D ⥤ A} {a : A}
    (ha : IsInitial a) (h : ∀ d, F.obj d = a) : F = (Functor.const D).obj a :=
  CategoryTheory.Functor.ext h fun d _ _ => (ha.ofIso (eqToIso (h d).symm)).hom_ext _ _

namespace RootTuple

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {ρ : Operation π} (T : PartTuple π)
  {s : Fin T.part.card} (hs : ∀ j, j = s)

/-- **A tuple with one position**, at the identity. -/
def alone : RootTuple (Operation.identity T.whole (T.position s)) where
  tuple := T
  pre := 𝟙 _
  post := 𝟙 _
  fac := Category.comp_id _
  positionMap_eq j := (congrFun (positionMap_id π _) _).trans
    (congrArg (fun j => some (T.position j)) (hs j))

/-- Every tuple with one position comes from there. -/
theorem along_alone (Y : RootTuple ρ) {s : Fin Y.tuple.part.card} (hs : ∀ j, j = s) :
    (along (Y.toPosition s)).obj (alone Y.tuple hs) = Y := by
  obtain ⟨T, pre, post, h, h'⟩ := Y
  have key : ∀ {a a' : ρ.src ⟶ T.whole} (_ : a = a') {b b' : T.whole ⟶ ρ.tgt} (_ : b = b')
      (h₁ h₂ h₁' h₂'), (⟨T, a, b, h₁, h₂⟩ : RootTuple ρ) = ⟨T, a', b', h₁', h₂'⟩ := by
    rintro _ _ rfl _ _ rfl _ _ _ _
    rfl
  exact key (Category.comp_id pre) (Category.id_comp post) _ _ _ _

end RootTuple

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}

section Own

variable (q hlift hfac) (ρ : Operation π)

/-- The image along the identity, without further images. -/
@[reducible] def ownImage : (imagedPrestack q hlift hfac ρ).toBasedCategory ⥤ᵇ
    (operationFibre q hlift hfac ρ).toBasedCategory :=
  (imagedAlong (𝟙 ρ)).comp (forgetImages q hlift hfac ρ)

omit [CharZero k] in
theorem isPointEquivalence_ownImage : IsPointEquivalence (ownImage q hlift hfac ρ) := by
  have h : IsPointEquivalence (BasedFunctor.id (imagedPrestack q hlift hfac ρ).toBasedCategory) :=
    ⟨fun _ _ => Function.bijective_id, fun x => ⟨x, 𝟙 _, IsHomLift.id rfl⟩⟩
  exact (h.of_comp_hom h (invTransformation (toImagedAlong ρ))).comp
    (isPointEquivalence_forgetImages q hlift hfac ρ)

/-- The reading of a tuple with one position is an inverse image from its image along the identity,
without further images. -/
def ImagedReadings.SeesOwnImages {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O}
    (R : ImagedReadings hlift hfac P) : Prop :=
  ∀ (T : PartTuple π) {s : Fin T.part.card} (hs : ∀ j, j = s) {x : 𝒴} (h : P.obj x = T.whole),
    ∃ z, (R.read _).obj ⟨RootTuple.alone T hs, x, h⟩ =
      (mapHo (pullValues (deRhamMap (ownImage q hlift hfac _)))).obj z

end Own

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {F : Q ⥤ C} (hF : F ⋙ p = q)
  {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)

/-- **A tuple with one position is read at its image along the identity.** -/
theorem ImagedReadings.seesOwnImages_ofFamily :
    (ofFamily (hlift := hlift) (hfac := hfac) hc hF hα m hm).SeesOwnImages := by
  intro T s hs x h
  let ρ := Operation.identity T.whole (T.position s)
  let G : Codiscrete PUnit.{u + 2} ⥤ RootTuple ρ := (Functor.const _).obj (RootTuple.alone T hs)
  let ι := (RootTuple.positions ρ).along G
  let V := operationFibre q hlift hfac ρ
  have hU : KeptOperation.along (RootTuple.positions ρ) G ⋙ RootTuple.toUnder ρ =
      (Functor.const _).obj (Under.mk (𝟙 ρ)) := by
    have key : ∀ {t : Fin (π.obj T.whole).card} (_ : t = T.position s) h h',
        (Under.mk (Y := (⟨T.whole, T.whole, 𝟙 _, t⟩ : Operation π)) ⟨𝟙 _, 𝟙 _, h, h'⟩ : Under ρ) =
          Under.mk (𝟙 _) := by
      rintro _ rfl _ _
      rfl
    exact eq_const_of_isInitial Under.mkIdInitial fun τ =>
      key (congrArg T.position (hs τ.root)) _ _
  have hV : (Functor.Fiber.fiberInclusion : V.obj ⥤ Q) ⋙ q =
      Functor.prod' ((Functor.const _).obj ρ) V.p :=
    congrArg (fun G => Functor.prod' G V.p) Functor.Fiber.fiberInclusion_comp_eq_const
  have hΦ : (CategoryTheory.Prod.snd (KeptOperation ι) V.obj ⋙ Functor.Fiber.fiberInclusion ⋙ F) ⋙
      p = (KeptOperation.toWhole ι ⋙ Operation.along (G ⋙ RootTuple.operator ρ) π).prod V.p := by
    refine (congrArg (CategoryTheory.Prod.snd (KeptOperation ι) V.obj ⋙
      Functor.Fiber.fiberInclusion ⋙ ·) hF).trans ((congrArg (_ ⋙ ·) hV).trans ?_)
    exact (congrArg (fun G : KeptOperation ι ⥤ Under ρ => (G ⋙ Under.forget ρ).prod V.p) hU).symm
  have h₂ : ((KeptOperation.along (RootTuple.positions ρ) G).prod (𝟭 _) ⋙
      rootChains (hlift := hlift) (hfac := hfac) F ρ) ⋙ p = (KeptOperation.toWhole ι ⋙
        Operation.along (G ⋙ RootTuple.operator ρ) π).prod (imagedPrestack q hlift hfac ρ).p :=
    congrArg ((KeptOperation.along (RootTuple.positions ρ) G).prod (𝟭 _) ⋙ ·)
      (rootChains_comp hF ρ)
  have k₁ := moveBase_chainReadings hc hα hm (RootTuple.positions ρ) (rootChains_comp hF ρ) G
    (BasedFunctor.id _) h₂ rfl
  have k₂ := moveBase_chainReadings hc hα hm ι hΦ (𝟭 _) (ownImage q hlift hfac ρ) h₂ (by
    refine (congrArg (fun G : KeptOperation ι ⥤ Under ρ => G.prod (𝟭 _) ⋙
      chainImages (hlift := hlift) (hfac := hfac) (F := F) ρ) hU).symm)
  have e : mapHo (pullValues (deRhamMap (BasedFunctor.id
      (imagedPrestack q hlift hfac ρ).toBasedCategory))) = 𝟭 _ :=
    (congrArg (fun t => mapHo (pullValues t)) (rfl : deRhamMap (BasedFunctor.id _) = 𝟙 _)).trans
      (mapHo_pullValues_id _)
  rw [e, ← homotopyReading_eq hc hα hm hF ρ] at k₁
  exact ⟨_, Functor.congr_obj (k₁.trans k₂.symm) ⟨⟨PUnit.unit⟩, x, h⟩⟩

omit [CharZero k] in
/-- The image along a map of operations. -/
theorem comp_imagedAlong_ownImage {P : ClassicalPrestack k} {ρ σ : Operation π}
    (t : P.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory) (u : ρ ⟶ σ) :
    ((t.comp (imagedAlong u)).comp (ownImage q hlift hfac σ)).toFunctor ⋙
        Functor.Fiber.fiberInclusion =
      t.toFunctor ⋙ CategoryTheory.Prod.sectR (Under.mk u) _ ⋙
        ImagedObject.imageFunctor q ρ (isStronglyCocartesian_of_factors q hfac) := by
  have h := congrArg (t.toFunctor ⋙ CategoryTheory.Prod.sectR (Under.mk (𝟙 σ)) _ ⋙ ·)
    (ImagedObject.along_imageFunctor q (isStronglyCocartesian_of_factors q hfac) u)
  exact h.trans (congrArg (fun v => t.toFunctor ⋙ CategoryTheory.Prod.sectR (Under.mk v) _ ⋙
    ImagedObject.imageFunctor q ρ (isStronglyCocartesian_of_factors q hfac)) (Category.comp_id u))

namespace Comparison

variable {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ : 𝒴₁} {x₂ : 𝒴₂} (c : Comparison R₁ R₂ Z x₁ x₂)
  {P : ClassicalPrestack k}

/-- Comparisons at one position come from the identity. -/
theorem map_app_alone {ρ : Operation π} (hρ : Z ρ) (Y : RootTuple ρ) {s : Fin Y.tuple.part.card}
    (hs : ∀ j, j = s) (hσ : Z (Operation.identity Y.tuple.whole (Y.tuple.position s)))
    (t : P.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory) (h₁ h₂ h₁' h₂') :
    (mapHo (pullValues (deRhamMap t))).map (c.app hρ Y h₁ h₂) ≍
      (mapHo (pullValues (deRhamMap (t.comp (imagedAlong (Y.toPosition s)))))).map
        (c.app hσ (RootTuple.alone Y.tuple hs) h₁' h₂') := by
  let T := RootTuple.alone Y.tuple hs
  let u := Y.toPosition s
  have key : ∀ {Y' : RootTuple ρ} (_ : (RootTuple.along u).obj T = Y') (k₁ k₂),
      (mapHo (pullValues (deRhamMap t))).map (c.app hρ Y' k₁ k₂) ≍
        (pullImaged u ⋙ mapHo (pullValues (deRhamMap t))).map (c.app hσ T h₁' h₂') := by
    rintro _ rfl k₁ k₂
    have key' : ∀ {a b a' b'} (_ : a = a') (_ : b = b') {f : a ⟶ b} {g : a' ⟶ b'} (_ : f ≍ g),
        (mapHo (pullValues (deRhamMap t))).map f ≍ (mapHo (pullValues (deRhamMap t))).map g := by
      rintro _ _ _ _ rfl rfl _ _ h
      exact heq_of_eq (congrArg _ (eq_of_heq h))
    exact key' (Functor.congr_obj (R₁.moveBase_read u) ⟨T, x₁, h₁'⟩)
      (Functor.congr_obj (R₂.moveBase_read u) ⟨T, x₂, h₂'⟩) (c.along hρ hσ u T h₁' h₂')
  have e : pullImaged (hlift := hlift) (hfac := hfac) u ⋙ mapHo (pullValues (deRhamMap t)) =
      mapHo (pullValues (deRhamMap (t.comp (imagedAlong u)))) :=
    pullValues_comp (deRhamMap_comp' t (imagedAlong u)).symm
  exact (key (RootTuple.along_alone Y hs) h₁ h₂).trans (Functor.hcongr_hom e _)

/-- **Comparisons at one position depend on its image alone.** -/
theorem map_app_heq (hR₁ : R₁.SeesOwnImages) (hR₂ : R₂.SeesOwnImages) {ρ ρ' : Operation π}
    (hρ : Z ρ) (hρ' : Z ρ') {Y : RootTuple ρ} {Y' : RootTuple ρ'} (hY : Y.tuple = Y'.tuple)
    {s : Fin Y.tuple.part.card} {s' : Fin Y'.tuple.part.card} (hs : ∀ j, j = s)
    (hs' : ∀ j, j = s') (hσ : Z (Operation.identity Y.tuple.whole (Y.tuple.position s)))
    {t : P.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
    {t' : P.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ').toBasedCategory}
    (h : t.toFunctor ⋙ CategoryTheory.Prod.sectR (Under.mk (Y.toPosition s)) _ ⋙
        ImagedObject.imageFunctor q ρ (isStronglyCocartesian_of_factors q hfac) =
      t'.toFunctor ⋙ CategoryTheory.Prod.sectR (Under.mk (Y'.toPosition s')) _ ⋙
        ImagedObject.imageFunctor q ρ' (isStronglyCocartesian_of_factors q hfac)) (h₁ h₂ h₁' h₂') :
    (mapHo (pullValues (deRhamMap t))).map (c.app hρ Y h₁ h₂) ≍
      (mapHo (pullValues (deRhamMap t'))).map (c.app hρ' Y' h₁' h₂') := by
  obtain ⟨T, pre, post, hf, hp⟩ := Y
  obtain ⟨_, pre', post', hf', hp'⟩ := Y'
  obtain rfl : T = _ := hY
  obtain rfl : s' = s := hs s'
  refine (c.map_app_alone hρ _ hs hσ t h₁ h₂ h₁ h₂).trans (HEq.trans ?_
    (c.map_app_alone hρ' _ hs hσ t' h₁' h₂' h₁ h₂).symm)
  exact map_pullValues_heq (isPointEquivalence_ownImage q hlift hfac _)
    (ModuleFibre.eq_of_toFunctor_eq (fiber_functor_ext ((comp_imagedAlong_ownImage t _).trans
      (h.trans (comp_imagedAlong_ownImage t' _).symm)))) (hR₁ T hs h₁) (hR₂ T hs h₂) _

end Comparison

end SatakeTheory.MainEquivalence

end
