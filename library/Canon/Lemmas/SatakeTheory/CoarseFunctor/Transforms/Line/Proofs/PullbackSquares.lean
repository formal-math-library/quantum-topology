import Canon.Lemmas.LanglandsTheory.HalfTwist.NegatedSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints

/-!
# Inverse images in squares, and squares of products

Inverse images of crystals along equal composites are isomorphic as monoidal functors.  Universal
arrows are compatible with base change and tensor products.  A product with a scheme has a square
over the first factor, with a diagonal.

## Main results

* `SatakeTheory.Transforms.Crystals.exists_pull_square`: squares.
* `SatakeTheory.Transforms.HasDirectImages.isUniversalArrowTo_tensor`: universal arrows.
* `SatakeTheory.Transforms.exists_diagonal`, `SatakeTheory.Transforms.IsProduct.exists_square`: squares.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Spec IsSeparated LocallyOfFiniteType QuasiCompact)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

namespace Crystals

variable {X Y Y' Z : ClassicalPrestack k}

/-- **Inverse images along equal composites** are isomorphic as monoidal functors. -/
theorem exists_pull_square {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} {f' : X.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
    {g' : Y'.toBasedCategory ⥤ᵇ Z.toBasedCategory} (w : f.comp g = f'.comp g') :
    ∃ e : pull g ⋙ pull f ≅ pull g' ⋙ pull f', NatTrans.IsMonoidal e.hom ∧
      ∀ A, ∃ h, e.hom.app A = eqToHom h := by
  obtain ⟨e, he, he'⟩ := LanglandsSpectral.exists_colourPullback_square
    ((LanglandsTheory.deRhamMap_comp_eq f g).trans ((congrArg deRhamMap w).trans
      (LanglandsTheory.deRhamMap_comp_eq f' g').symm))
  exact ⟨e, he, fun A => ⟨_, he' A⟩⟩

/-- Inverse images along a map and a section of it. -/
theorem exists_pull_id {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {g : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} (w : f.comp g = BasedFunctor.id _) :
    ∃ e : pull g ⋙ pull f ≅ 𝟭 (Crystals X), NatTrans.IsMonoidal e.hom ∧
      ∀ A, ∃ h, e.hom.app A = eqToHom h := by
  obtain ⟨e, he, he'⟩ := LanglandsSpectral.exists_colourPullback_id
    ((LanglandsTheory.deRhamMap_comp_eq f g).trans ((congrArg deRhamMap w).trans
      (LanglandsTheory.deRhamMap_basedId _)))
  exact ⟨e, he, fun A => ⟨_, he' A⟩⟩

end Crystals

open Crystals

variable {X Y P W : ClassicalPrestack k} {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {t : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {a : W.toBasedCategory ⥤ᵇ P.toBasedCategory}
  {s : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}

omit [CharZero k] in
/-- The points of the field are determined by their algebras. -/
theorem mono_pointsProjection_final :
    Mono (schemePoints (Over.mk (𝟙 (Spec (.of k))))).pointsProjection := by
  let T := schemePoints (k := k) (Over.mk (𝟙 (Spec (.of k))))
  have hT : Function.Injective T.p.obj := by
    rintro ⟨R, x⟩ ⟨S, y⟩ h
    obtain rfl : R = S := h
    exact congrArg (Sigma.mk R) (Over.mkIdTerminal.hom_ext x y)
  have hT' : T.p.Faithful := inferInstanceAs (CategoryOfElements.π _).Faithful
  have : ∀ n, Mono (T.pointsProjection.app n) := fun n => (mono_iff_injective _).2 fun x y h => by
    refine CategoryTheory.Functor.ext (fun i => hT (Functor.congr_obj h i)) fun i j f =>
      T.p.map_injective ?_
    rw [T.p.map_comp, T.p.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h f
  exact NatTrans.mono_of_mono_app _

/-- Universal arrows after base change. -/
theorem HasDirectImages.isUniversalArrowTo_push (hf : HasDirectImages f)
    (sq : IsCartesian t a f s) {e : pull f ⋙ pull t ≅ pull s ⋙ pull a}
    (he : ∀ A, ∃ h, e.hom.app A = eqToHom h) {M : Crystals X} {V : Crystals Y}
    {η : M ⟶ (pull f).obj V} (hη : (pull f).IsUniversalArrowTo η) :
    (pull a).IsUniversalArrowTo ((pull t).map η ≫ e.hom.app V) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact LanglandsSpectral.isUniversalArrowTo_colourPullback_push sq.deRhamMap_comp
    (fun ζ hζ => (hf.2.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
      (leftFibrations_points_deRhamMap f hf.1) (isPullback_points_deRhamMap sq sq.deRhamMap_comp)
        sq.deRhamMap_comp hζ) hη fun A => (he A).choose_spec

/-- Universal arrows, tensored with a crystal from the base. -/
theorem HasDirectImages.isUniversalArrowTo_whiskerRight (hf : HasDirectImages f) {M : Crystals X}
    {V : Crystals Y} {η : M ⟶ (pull f).obj V} (hη : (pull f).IsUniversalArrowTo η)
    (K : Crystals Y) : (pull f).IsUniversalArrowTo (η ▷ (pull f).obj K ≫ μ (pull f) V K) :=
  have := quasicategory_dgAlgebra k
  LanglandsSpectral.isUniversalArrowTo_whiskerRight_colourPullback
    (isCoCartesianFamily_moduleFamilyProj k) hf.2 hη K

/-- **Universal arrows after base change**, tensored with a crystal. -/
theorem HasDirectImages.isUniversalArrowTo_tensor (hf : HasDirectImages f)
    (sq : IsCartesian t a f s) {e : pull f ⋙ pull t ≅ pull s ⋙ pull a}
    (he : ∀ A, ∃ h, e.hom.app A = eqToHom h) {M : Crystals X} {V : Crystals Y}
    {η : M ⟶ (pull f).obj V} (hη : (pull f).IsUniversalArrowTo η) (K : Crystals P) :
    (pull a).IsUniversalArrowTo (((pull t).map η ≫ e.hom.app V) ▷ (pull a).obj K ≫
      μ (pull a) _ K) :=
  (hf.of_isCartesian sq).isUniversalArrowTo_whiskerRight (hf.isUniversalArrowTo_push sq he hη) K

/-- The product of a scheme with itself and the diagonal. -/
theorem exists_diagonal (Q : Over (Spec (.of k))) [IsSeparated Q.hom] [LocallyOfFiniteType Q.hom]
    [QuasiCompact Q.hom] : ∃ (D : Over (Spec (.of k))) (p₁ p₂ : D ⟶ Q) (δ : Q ⟶ D),
      IsProduct (schemeMap p₁) (schemeMap p₂) ∧ δ ≫ p₁ = 𝟙 Q ∧ δ ≫ p₂ = 𝟙 Q ∧
        HasDirectImages (schemeMap δ) := by
  let T : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let q : Q ⟶ T := Over.homMk Q.hom
  have : IsSeparated q.left := inferInstanceAs (IsSeparated Q.hom)
  have sq : IsPullback (Limits.pullback.fst q q) (Limits.pullback.snd q q) q q :=
    IsPullback.of_hasPullback _ _
  refine ⟨Limits.pullback q q, Limits.pullback.fst q q, Limits.pullback.snd q q,
    Limits.pullback.lift (𝟙 _) (𝟙 _) rfl, ?_, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _, ?_⟩
  · have h1 : IsPullback _ _ _ _ := isCartesian_schemeMap sq
    have := mono_pointsProjection_final (k := k)
    have hq : pointsMap (schemeMap q) ≫ (schemePoints T).pointsProjection =
      (schemePoints Q).pointsProjection := pointsMap_pointsProjection _
    have h2 := PullbackCone.isLimitOfCompMono _ _ (schemePoints T).pointsProjection _ h1.isLimit
    rw [IsProduct, ← hq]
    exact IsPullback.of_isLimit h2
  · have sq' : IsPullback (Limits.pullback.fst q q).left (Limits.pullback.snd q q).left q.left
      q.left := sq.map (Over.forget _)
    have : IsSeparated (Limits.pullback.fst q q).left :=
      MorphismProperty.of_isPullback sq'.flip inferInstance
    have h1 : (Limits.pullback.lift (𝟙 _) (𝟙 _) rfl : Q ⟶ Limits.pullback q q).left ≫
        (Limits.pullback.fst q q).left = 𝟙 _ := by
      rw [← Over.comp_left, Limits.pullback.lift_fst]
      rfl
    have : AlgebraicGeometry.IsClosedImmersion
        (Limits.pullback.lift (𝟙 _) (𝟙 _) rfl : Q ⟶ Limits.pullback q q).left :=
      have : AlgebraicGeometry.IsClosedImmersion
          ((Limits.pullback.lift (𝟙 _) (𝟙 _) rfl : Q ⟶ Limits.pullback q q).left ≫
            (Limits.pullback.fst q q).left) := h1 ▸ inferInstance
      .of_comp _ (Limits.pullback.fst q q).left
    have : LocallyOfFiniteType (Limits.pullback.fst q q).left :=
      MorphismProperty.of_isPullback sq'.flip (inferInstanceAs (LocallyOfFiniteType Q.hom))
    have : QuasiCompact (Limits.pullback.fst q q).left :=
      MorphismProperty.of_isPullback sq'.flip (inferInstanceAs (QuasiCompact Q.hom))
    have h2 : (Limits.pullback q q).hom = (Limits.pullback.fst q q).left ≫ Q.hom :=
      (Over.w (Limits.pullback.fst q q)).symm
    have : IsSeparated (Limits.pullback q q).hom := h2 ▸ inferInstance
    have : LocallyOfFiniteType (Limits.pullback q q).hom := h2 ▸ inferInstance
    have : QuasiCompact (Limits.pullback q q).hom := h2 ▸ inferInstance
    exact hasDirectImages_schemeMap _

section Squares

variable {E X W : ClassicalPrestack k} {Q D : Over (Spec (.of k))}
  {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory}

omit [CharZero k] in
/-- **The square of a product over the first factor.** -/
theorem IsProduct.exists_square (hE : IsProduct s t) {p₁ p₂ : D ⟶ Q}
    (hD : IsProduct (schemeMap p₁) (schemeMap p₂)) {δ : Q ⟶ D} (h₁ : δ ≫ p₁ = 𝟙 Q)
    (h₂ : δ ≫ p₂ = 𝟙 Q) : ∃ (W : ClassicalPrestack k)
      (r₁ r₂ : W.toBasedCategory ⥤ᵇ E.toBasedCategory)
      (w : W.toBasedCategory ⥤ᵇ (schemePoints D).toBasedCategory)
      (Δ : E.toBasedCategory ⥤ᵇ W.toBasedCategory),
      IsCartesian r₁ r₂ s s ∧ r₁.comp s = r₂.comp s ∧ r₁.comp t = w.comp (schemeMap p₁) ∧
        r₂.comp t = w.comp (schemeMap p₂) ∧ IsCartesian t Δ (schemeMap δ) w ∧
        Δ.comp r₁ = BasedFunctor.id _ ∧ Δ.comp r₂ = BasedFunctor.id _ := by
  let sW := fiberProductFst X.toFinal (schemePoints D).toFinal
  let tW := fiberProductSnd X.toFinal (schemePoints D).toFinal
  have hW : IsProduct sW tW := isProduct_prod X (schemePoints D)
  obtain ⟨r₁, hr₁, hr₁'⟩ := hE.exists_lift sW (tW.comp (schemeMap p₁))
  obtain ⟨r₂, hr₂, hr₂'⟩ := hE.exists_lift sW (tW.comp (schemeMap p₂))
  obtain ⟨Δ, hΔ, hΔ'⟩ := hW.exists_lift s (t.comp (schemeMap δ))
  have h3 := hE.isCartesian hW hr₁ hr₁'
  have h4 := hW.isCartesian hE hΔ hΔ'
  refine ⟨X.prod (schemePoints D), r₁, r₂, tW, Δ, ?_, hr₁.trans hr₂.symm, hr₁', hr₂', h4.flip,
    hE.hom_ext ?_ ?_, hE.hom_ext ?_ ?_⟩
  · have h5 : IsPullback _ _ _ _ := (IsPullback.flip h3).paste_horiz (IsPullback.flip hD)
    have e₁ : pointsMap tW ≫ pointsMap (schemeMap p₂) = pointsMap r₂ ≫ pointsMap t :=
      congrArg ClassicalPrestack.pointsMap hr₂'.symm
    have e₂ : pointsMap t ≫ (schemePoints Q).pointsProjection =
        pointsMap s ≫ X.pointsProjection :=
      (pointsMap_pointsProjection t).trans (pointsMap_pointsProjection s).symm
    rw [e₁, e₂] at h5
    exact (IsPullback.of_right h5 (congrArg ClassicalPrestack.pointsMap (hr₂.trans hr₁.symm))
      (IsPullback.flip hE)).flip
  · exact (congrArg Δ.comp hr₁).trans hΔ
  · have e₁ : (Δ.comp r₁).comp t = t.comp (schemeMap (δ ≫ p₁)) := by
      rw [← schemeMap_comp]
      exact (congrArg Δ.comp hr₁').trans (congrArg (·.comp (schemeMap p₁)) hΔ')
    rw [e₁, h₁, schemeMap_id]
    rfl
  · exact (congrArg Δ.comp hr₂).trans hΔ
  · have e₁ : (Δ.comp r₂).comp t = t.comp (schemeMap (δ ≫ p₂)) := by
      rw [← schemeMap_comp]
      exact (congrArg Δ.comp hr₂').trans (congrArg (·.comp (schemeMap p₂)) hΔ')
    rw [e₁, h₂, schemeMap_id]
    rfl

end Squares

end SatakeTheory.Transforms

end
