import Canon.Lemmas.MainEquivalence.CasselmanShalika.Translations
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SmoothFibresUniversal
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CrystalRestriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SpreadFunctor

/-!
# Translations of universal arrows

Let `τ` be a family, over `Z`, of bijections of a prestack `T`, which moves the points of a part `O`
of `T` within `O`.  If `η : M ⟶ c ^* W` is universal to pullback of crystals along `c : O ⟶ T`, and
the translations multiply `M` with a sheaf `E` on `Z`, then they multiply `W` with `E`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_prod`: exterior products.
* `SatakeTheory.MainEquivalence.nonempty_iso_of_translate`: translations.
-/

universe u v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory LanglandsSpectral LanglandsTheory SatakeTheory.OneLabel
open DerivedGeometry hiding pointsMap
open DerivedGeometry.ClassicalPrestack (pointsMap deRhamMap prodLift HasSmoothFibres)

noncomputable section

/-- In a square of functors with the same equivalence onto all objects on both sides, the lower
functor is an equivalence if the upper one is and keeps the property of the objects. -/
theorem SatakeTheory.OneLabel.IsEquivalenceOnto.isEquivalence_of_square {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] {F : D ⥤ C} {Z : ObjectProperty D}
    (h : IsEquivalenceOnto F Z ⊤) {U : D ⥤ D} [U.IsEquivalence] (hU : ∀ a, Z a → Z (U.obj a))
    {K : C ⥤ C} (e : F ⋙ K ≅ U ⋙ F) : K.IsEquivalence := by
  have key (M N : C) : Function.Bijective (K.map : (M ⟶ N) → _) := by
    obtain ⟨a, ha, ⟨i⟩⟩ := h.exists_iso (b := M) trivial
    obtain ⟨b, hb, ⟨j⟩⟩ := h.exists_iso (b := N) trivial
    have h₁ : (fun φ => K.map (i.homCongr j φ)) ∘ (F.map : (a ⟶ b) → _) =
        ((e.app a).symm ≪≫ K.mapIso i).homCongr ((e.app b).symm ≪≫ K.mapIso j) ∘ F.map ∘
          U.map := by
      funext φ
      have := e.hom.naturality φ
      simp [Iso.homCongr, ← reassoc_of% this]
    have h₂ : Function.Bijective (U.map : (a ⟶ b) → _) := ⟨U.map_injective, U.map_surjective⟩
    have h₃ := (Function.Bijective.of_comp_iff _ (h.bijective ha hb)).1
      (h₁ ▸ (Equiv.bijective _).comp ((h.bijective (hU a ha) (hU b hb)).comp h₂))
    exact (Function.Bijective.of_comp_iff _ (i.homCongr j).bijective).1 h₃
  have : K.Full := ⟨fun f => (key _ _).2 f⟩
  have : K.Faithful := ⟨fun {_ _} _ _ f => (key _ _).1 f⟩
  have : K.EssSurj := ⟨fun N => by
    obtain ⟨b, hb, ⟨j⟩⟩ := h.exists_iso (b := N) trivial
    exact ⟨F.obj (U.objPreimage b), ⟨e.app _ ≪≫ F.mapIso (U.objObjPreimageIso b) ≪≫ j⟩⟩⟩
  exact {}

/-- The identity has smooth fibres. -/
theorem DerivedGeometry.ClassicalPrestack.hasSmoothFibres_id {k : Type u} [CommRing k]
    {T : ClassicalPrestack k} : HasSmoothFibres (BasedFunctor.id T.toBasedCategory) := by
  have h (a : T.obj) : (T.p.map (𝟙 a)).hom.toRingHom.Smooth := by
    rw [T.p.map_id]
    exact RingHom.Smooth.id _
  exact fun a => ⟨a, 𝟙 a, h a, fun f => ⟨f, Category.id_comp f, fun g hg =>
    (Category.id_comp g).symm.trans hg⟩⟩

namespace SatakeTheory.MainEquivalence

section Swap

variable {k : Type u} [CommRing k] (T Z : ClassicalPrestack k)

/-- The factors of a product in the other order. -/
@[reducible] def swapFactors : (T.prod Z).toBasedCategory ⥤ᵇ (Z.prod T).toBasedCategory :=
  prodLift (prodSnd T Z) (prodFst T Z)

theorem swapFactors_comp : (swapFactors T Z).comp (swapFactors Z T) = BasedFunctor.id _ :=
  (DerivedFoundations.existsUnique_prodLift (prodFst T Z) (prodSnd T Z)).unique ⟨rfl, rfl⟩
    ⟨rfl, rfl⟩

instance : IsIso (pointsMap (swapFactors T Z)) :=
  ⟨pointsMap (swapFactors Z T), congrArg pointsMap (swapFactors_comp T Z),
    congrArg pointsMap (swapFactors_comp Z T)⟩

end Swap

variable {k : Type u} [Field k] [CharZero k] {O T Z : ClassicalPrestack k}

/-- A sheaf times the inverse image of the unit. -/
def tensorUnitIso (F : T.toBasedCategory ⥤ᵇ Z.toBasedCategory) (M : sheafColours T.deRham) :
    M ⊗ (colourPullback (deRhamMap F)).obj (𝟙_ _) ≅ M :=
  whiskerLeftIso M (Functor.Monoidal.εIso (colourPullback (deRhamMap F))).symm ≪≫ ρ_ M

/-- **Exterior products of universal arrows** with sheaves are universal. -/
theorem exists_isUniversalArrowTo_prod {c : O.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {M : sheafColours O.deRham} {W : sheafColours T.deRham}
    {η : M ⟶ (colourPullback (deRhamMap c)).obj W}
    (hη : (colourPullback (deRhamMap c)).IsUniversalArrowTo η) (F : sheafColours Z.deRham) :
    ∃ ε : (colourPullback (deRhamMap (prodFst O Z))).obj M ⊗
        (colourPullback (deRhamMap (prodSnd O Z))).obj F ⟶
      (colourPullback (deRhamMap (timesMap c Z))).obj
        ((colourPullback (deRhamMap (prodFst T Z))).obj W ⊗
          (colourPullback (deRhamMap (prodSnd T Z))).obj F),
      (colourPullback (deRhamMap (timesMap c Z))).IsUniversalArrowTo ε := by
  have h : prodLift (prodFst T Z) (prodSnd T Z) = BasedFunctor.id _ :=
    (DerivedFoundations.existsUnique_prodLift (prodFst T Z) (prodSnd T Z)).unique ⟨rfl, rfl⟩
      ⟨rfl, rfl⟩
  have ha : HasSmoothFibres (prodLift (prodFst T Z) (prodSnd T Z)) := by
    rw [h]
    exact ClassicalPrestack.hasSmoothFibres_id
  have e : (colourPullback (deRhamMap (prodSnd O Z))).obj F =
      (colourPullback (deRhamMap (timesMap c Z))).obj
        ((colourPullback (deRhamMap (prodSnd T Z))).obj F) :=
    colourPullback_deRhamMap_comp_obj (timesMap c Z) (prodSnd T Z) F
  rw [e]
  exact exists_isUniversalArrowTo_tensor ha hη F

/-- **Families of bijections** are equivalences on crystals. -/
theorem isEquivalence_colourPullback_prodLift {τ : (T.prod Z).toBasedCategory ⥤ᵇ T.toBasedCategory}
    (h : IsPullback (pointsMap τ) (pointsMap (prodSnd T Z)) T.pointsProjection Z.pointsProjection) :
    (colourPullback (deRhamMap (prodLift τ (prodSnd T Z)))).IsEquivalence := by
  have h₁ : IsPullback (pointsMap (prodLift τ (prodSnd T Z))) (pointsMap (prodSnd T Z))
      (pointsMap (prodSnd T Z)) (𝟙 _) :=
    IsPullback.of_right (h₁₁ := pointsMap (prodLift τ (prodSnd T Z)))
      (h₁₂ := pointsMap (prodFst T Z)) (h₂₂ := Z.pointsProjection) (by rwa [Category.id_comp]) rfl
        (isPullback_pointsMap_prod T Z)
  exact Tori.isEquivalence_colourPullback (Prestack.isPointwiseEquivalence_of_rlp
    (MorphismProperty.of_isPullback (ClassicalPrestack.isPullback_deRhamPoints _)
      (MorphismProperty.of_isPullback h₁.flip (MorphismProperty.id_mem _ _))))

/-- Sheaves that a translation multiplies, with the factors in the other order. -/
theorem nonempty_iso_of_swapFactors {τ : (Z.prod T).toBasedCategory ⥤ᵇ T.toBasedCategory}
    {W : sheafColours T.deRham} {E : sheafColours Z.deRham}
    (w : (colourPullback (deRhamMap (prodLift ((swapFactors T Z).comp τ) (prodSnd T Z)))).obj
        ((colourPullback (deRhamMap (prodFst T Z))).obj W ⊗
          (colourPullback (deRhamMap (prodSnd T Z))).obj (𝟙_ _)) ≅
      (colourPullback (deRhamMap (prodFst T Z))).obj W ⊗
        (colourPullback (deRhamMap (prodSnd T Z))).obj E) :
    Nonempty ((colourPullback (deRhamMap τ)).obj W ≅
      (colourPullback (deRhamMap (prodFst Z T))).obj E ⊗
        (colourPullback (deRhamMap (prodSnd Z T))).obj W) := by
  let s := prodLift ((swapFactors T Z).comp τ) (prodSnd T Z)
  have h : (swapFactors Z T).comp ((swapFactors T Z).comp τ) = τ :=
    congrArg (fun F : _ ⥤ᵇ _ => F.comp τ) (swapFactors_comp Z T)
  have e : (colourPullback (deRhamMap τ)).obj W = (colourPullback (deRhamMap
      (swapFactors Z T))).obj ((colourPullback (deRhamMap ((swapFactors T Z).comp τ))).obj W) :=
    (congrArg (fun F => (colourPullback (deRhamMap F)).obj W) h.symm).trans
      (colourPullback_deRhamMap_comp_obj _ _ W)
  have i₁ := (colourPullback (deRhamMap s)).mapIso (tensorUnitIso (prodSnd T Z)
    ((colourPullback (deRhamMap (prodFst T Z))).obj W))
  have i₂ := eqToIso (colourPullback_deRhamMap_comp_obj s (prodFst T Z) W) ≪≫ i₁.symm ≪≫ w
  have i₃ : (colourPullback (deRhamMap (swapFactors Z T))).obj
      ((colourPullback (deRhamMap (prodFst T Z))).obj W) ≅
        (colourPullback (deRhamMap (prodSnd Z T))).obj W :=
    eqToIso (colourPullback_deRhamMap_comp_obj (swapFactors Z T) (prodFst T Z) W).symm
  have i₄ : (colourPullback (deRhamMap (swapFactors Z T))).obj
      ((colourPullback (deRhamMap (prodSnd T Z))).obj E) ≅
        (colourPullback (deRhamMap (prodFst Z T))).obj E :=
    eqToIso (colourPullback_deRhamMap_comp_obj (swapFactors Z T) (prodSnd T Z) E).symm
  exact ⟨eqToIso e ≪≫ (colourPullback (deRhamMap (swapFactors Z T))).mapIso i₂ ≪≫
    (Functor.Monoidal.μIso (colourPullback (deRhamMap (swapFactors Z T))) _ _).symm ≪≫ β_ _ _ ≪≫
      (i₄ ⊗ᵢ i₃)⟩

/-- **Translations of universal arrows.**  Let a family of bijections `τ` of `T` move the points of
`O` within `O`, as `t` does.  If it multiplies a sheaf on `O` with a sheaf `E` of the parameters, it
does so with the end of a universal arrow out of this sheaf. -/
theorem nonempty_iso_of_translate {τ : (Z.prod T).toBasedCategory ⥤ᵇ T.toBasedCategory}
    (hτ : IsPullback (pointsMap (prodFst Z T)) (pointsMap τ) Z.pointsProjection T.pointsProjection)
    {c : O.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {A : ObjectProperty (sheafColours (T.prod Z).deRham)}
    (hc : IsEquivalenceOnto (colourPullback (deRhamMap (timesMap c Z))) A ⊤)
    (hA : ∀ K, A K → A ((colourPullback (deRhamMap
      (prodLift ((swapFactors T Z).comp τ) (prodSnd T Z)))).obj K))
    {t : (O.prod Z).toBasedCategory ⥤ᵇ O.toBasedCategory}
    (β : (timesMap c Z).comp ((swapFactors T Z).comp τ) ⟶ t.comp c) {M : sheafColours O.deRham}
    {W : sheafColours T.deRham} {η : M ⟶ (colourPullback (deRhamMap c)).obj W}
    (hη : (colourPullback (deRhamMap c)).IsUniversalArrowTo η) {E : sheafColours Z.deRham}
    (j : (colourPullback (deRhamMap t)).obj M ≅ (colourPullback (deRhamMap (prodFst O Z))).obj M ⊗
      (colourPullback (deRhamMap (prodSnd O Z))).obj E) :
    Nonempty ((colourPullback (deRhamMap τ)).obj W ≅
      (colourPullback (deRhamMap (prodFst Z T))).obj E ⊗
        (colourPullback (deRhamMap (prodSnd Z T))).obj W) := by
  let s := prodLift ((swapFactors T Z).comp τ) (prodSnd T Z)
  let s' := prodLift t (prodSnd O Z)
  let u := timesMap c Z
  have : (colourPullback (deRhamMap s)).IsEquivalence :=
    isEquivalence_colourPullback_prodLift (by
      have h : IsPullback (pointsMap (swapFactors T Z)) (pointsMap (prodSnd T Z))
          (pointsMap (prodFst Z T)) (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
      have h' := h.paste_horiz hτ.flip
      rwa [Category.id_comp] at h')
  obtain ⟨e₁⟩ := nonempty_colourPullback_comp_iso s' u
  obtain ⟨e₂⟩ := nonempty_colourPullback_comp_iso u s
  obtain ⟨e₃⟩ := nonempty_colourPullback_iso (ModuleFibre.prodLiftMap β (𝟙 (prodSnd O Z)))
  let q : colourPullback (deRhamMap u) ⋙ colourPullback (deRhamMap s') ≅
      colourPullback (deRhamMap s) ⋙ colourPullback (deRhamMap u) := e₁ ≪≫ e₃.symm ≪≫ e₂.symm
  have : (colourPullback (deRhamMap s')).IsEquivalence := hc.isEquivalence_of_square hA q
  obtain ⟨ε₁, hε₁⟩ := exists_isUniversalArrowTo_prod hη (𝟙_ (sheafColours Z.deRham))
  obtain ⟨ε₂, hε₂⟩ := exists_isUniversalArrowTo_prod hη E
  have i := (colourPullback (deRhamMap s')).mapIso (tensorUnitIso (prodSnd O Z)
    ((colourPullback (deRhamMap (prodFst O Z))).obj M)) ≪≫
      eqToIso (colourPullback_deRhamMap_comp_obj s' (prodFst O Z) M).symm ≪≫ j
  obtain ⟨w⟩ := CoarseFunctor.nonempty_iso_of_isUniversalArrowTo i
    ((Functor.IsUniversalArrowTo.map_equivalence_iff q ε₁).2 hε₁) hε₂
  exact nonempty_iso_of_swapFactors w

end SatakeTheory.MainEquivalence

end
