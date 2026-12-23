import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.CategoryTheory.UniversalArrowActions
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.AdjointableTransfer
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LeftAdjointColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback

/-!
# Direct images of crystals with action

The direct image of a crystal is given by a universal arrow to a pullback.  An algebra that acts on
the crystal acts on its direct image.

## Main definitions and results

* `SatakeTheory.Transforms.IsPushed`: direct images of crystals with action.
* `SatakeTheory.Transforms.HasDirectImages`: proper maps with discrete fibres.
* `SatakeTheory.Transforms.IsPushed.baseChange`: base change.
* `SatakeTheory.Transforms.IsPushed.tensor`, `SatakeTheory.Transforms.IsDirectImage.tensor`: the
  projection formula.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec Scheme IsProper)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open Functor.LaxMonoidal (μ)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

open Crystals

section Actions

variable {A : Type u} [CommRing A] [Algebra k A]

/-- The action on the value of a linear functor. -/
abbrev mapAction {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k] {M : C} (α : A →ₐ[k] End M) :
    A →ₐ[k] End (F.obj M) :=
  (F.mapEndAlgHom M).comp α

variable {X Y P W : ClassicalPrestack k}

/-- The action on the tensor product with a crystal. -/
abbrev tensorAction (K : Crystals X) {M : Crystals X} (α : A →ₐ[k] End M) :
    A →ₐ[k] End (K ⊗ M) :=
  mapAction (tensorLeft K) α

/-- The direct image of a crystal: a universal arrow to a pullback. -/
def IsDirectImage (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (M : Crystals X) (V : Crystals Y) :
    Prop :=
  ∃ η : M ⟶ (pull f).obj V, (pull f).IsUniversalArrowTo η

/-- The direct image of a crystal with action: a universal arrow to a pullback that commutes with
the actions. -/
def IsPushed (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {M : Crystals X} (α : A →ₐ[k] End M)
    {V : Crystals Y} (β : A →ₐ[k] End V) : Prop :=
  ∃ η : M ⟶ (pull f).obj V, (pull f).IsUniversalArrowTo η ∧
    ∀ a, α a ≫ η = η ≫ (pull f).map (β a)

/-- Proper maps with discrete fibres, in terms of crystals. -/
structure HasDirectImages (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) : Prop where
  leftFibrations : SSet.leftFibrations (pointsMap f)
  isUniversallyLeftAdjointable : IsUniversallyLeftAdjointable (deRhamMap f)

variable {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {t : W.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {a : W.toBasedCategory ⥤ᵇ P.toBasedCategory} {s : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}

omit [CharZero k] in
/-- The square of de Rham prestacks of a square whose points form a pullback. -/
theorem IsCartesian.deRhamMap_comp (h : IsCartesian t a f s) :
    deRhamMap t ≫ deRhamMap f = deRhamMap a ≫ deRhamMap s :=
  (LanglandsTheory.deRhamMap_comp_eq t f).trans ((congrArg deRhamMap
    (eq_of_pointsMap_eq (F := t.comp f) (G := a.comp s) h.w)).trans
      (LanglandsTheory.deRhamMap_comp_eq a s).symm)

/-- Direct images exist after base change. -/
theorem HasDirectImages.of_isCartesian (hf : HasDirectImages f) (h : IsCartesian t a f s) :
    HasDirectImages a :=
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  ⟨MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h hf.1,
    hf.2.of_isPullback (leftFibrations_points_deRhamMap f hf.1)
      (isPullback_points_deRhamMap h h.deRhamMap_comp)⟩

/-- Direct images exist along composites. -/
theorem HasDirectImages.comp {g : Y.toBasedCategory ⥤ᵇ P.toBasedCategory} (hf : HasDirectImages f)
    (hg : HasDirectImages g) : HasDirectImages (f.comp g) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine ⟨leftHornInclusions.rlp.comp_mem (pointsMap f) (pointsMap g) hf.1 hg.1, ?_⟩
  rw [← LanglandsTheory.deRhamMap_comp_eq]
  exact IsUniversallyLeftAdjointable.comp (fun _ _ => hf.2.isLeftAdjointableAt_field _) hg.2

/-- The points of a scheme over the field. -/
abbrev schemePoints (Q : Over (Spec (.of k))) : ClassicalPrestack k :=
  ofFunctor ((Scheme.schemePoints (.of k)).obj Q)

/-- The map of points of a map of schemes over the field. -/
abbrev schemeMap {S Q : Over (Spec (.of k))} (φ : S ⟶ Q) :
    (schemePoints S).toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory :=
  ofFunctorMap ((Scheme.schemePoints (.of k)).map φ)

omit [CharZero k] in
/-- Maps of functors of sets give left fibrations of points. -/
theorem leftFibrations_pointsMap_ofFunctorMap {F G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G) :
    SSet.leftFibrations (pointsMap (ofFunctorMap α)) := by
  refine leftFibrations_nerveMap_of_existsUnique (CategoryOfElements.map α) ?_ ?_
  · rintro ⟨R, x⟩ ⟨S, s⟩ (f : {f : R ⟶ S // G.map f (α.app R x) = s})
    obtain ⟨f, hf⟩ := f
    obtain rfl : α.app S (F.map f x) = s := (NatTrans.naturality_apply α f x).trans hf
    exact ⟨⟨S, F.map f x⟩, ⟨f, rfl⟩, IsHomLift.map (CategoryOfElements.map α)
      (CategoryOfElements.homMk ⟨R, x⟩ ⟨S, F.map f x⟩ f rfl)⟩
  · intro a b φ c g w h
    have h' : φ.1 ≫ w.1 = g.1 := congrArg Subtype.val h
    refine ⟨CategoryOfElements.homMk b c w.1 ?_, ⟨rfl, CategoryOfElements.ext F _ _ h'⟩,
      fun χ hχ => CategoryOfElements.ext F _ _ (congrArg Subtype.val hχ.1 :)⟩
    rw [← φ.2, ← g.2, ← h']
    exact (Functor.map_comp_apply F φ.1 w.1 a.2).symm

/-- **Proper maps of schemes.** -/
theorem hasDirectImages_schemeMap {S Q : Over (Spec (.of k))} (φ : S ⟶ Q) [IsProper φ.left]
    [AlgebraicGeometry.IsSeparated Q.hom] [AlgebraicGeometry.LocallyOfFiniteType Q.hom]
    [AlgebraicGeometry.QuasiCompact Q.hom] : HasDirectImages (schemeMap φ) :=
  ⟨leftFibrations_pointsMap_ofFunctorMap _,
    LanglandsTheory.isUniversallyLeftAdjointable_schemeDeRham_of_isProper φ
      ⟨inferInstance, inferInstance, inferInstance⟩⟩

/-- **Proper schemes.** -/
theorem hasDirectImages_toFinal {Q : Over (Spec (.of k))} [IsProper Q.hom] :
    HasDirectImages (schemePoints Q).toFinal := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let T := schemePoints (k := k) (Over.mk (𝟙 (Spec (.of k))))
  have : IsIso (base k).pointsProjection :=
    inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat.{u} k))))
  have : IsIso (base k).deRham.proj := (isPullback_fibreProduct (base k).pointsProjection
    (animatedAlgebras.reducedPiZero k)).isIso_snd_of_isIso
  have : IsIso (Prestack.Hom.points (deRhamMap T.toFinal) ≫ (base k).deRham.proj) :=
    Prestack.Hom.points_proj (deRhamMap T.toFinal) ▸ Prestack.isIso_proj_schemeDeRham_final
  have : IsIso (Prestack.Hom.points (deRhamMap T.toFinal)) :=
    IsIso.of_isIso_comp_right _ (base k).deRham.proj
  have hT : HasDirectImages T.toFinal := ⟨T.leftFibrations_pointsProjection,
    LanglandsTheory.Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence
      (Prestack.isPointwiseEquivalence_of_rlp (MorphismProperty.rlp_of_isIso _ _))⟩
  let q : Q ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk Q.hom
  have : IsProper q.left := ‹IsProper Q.hom›
  have : IsProper (Over.mk (𝟙 (Spec (.of k)))).hom := inferInstanceAs (IsProper (𝟙 _))
  exact (hasDirectImages_schemeMap q).comp hT

variable {M M' : Crystals X} {α : A →ₐ[k] End M} {α' : A →ₐ[k] End M'} {V V' : Crystals Y}
  {β : A →ₐ[k] End V} {β' : A →ₐ[k] End V'}

/-- Direct images without actions. -/
theorem IsPushed.isDirectImage (h : IsPushed f α β) : IsDirectImage f M V :=
  h.imp fun _ h => h.1

/-- Direct images of shifts. -/
theorem IsDirectImage.shift (h : IsDirectImage f M V) (n : ℤ) :
    IsDirectImage f (M⟦n⟧) (V⟦n⟧) :=
  let ⟨η, hη⟩ := h
  ⟨_, (Functor.IsUniversalArrowTo.map_equivalence_iff ((pull f).commShiftIso n).symm η).2 hη⟩

/-- Direct images form a functor that is left adjoint to pullback. -/
theorem HasDirectImages.isRightAdjoint_pull (hf : HasDirectImages f) : (pull f).IsRightAdjoint :=
  have := quasicategory_dgAlgebra k
  LanglandsSpectral.isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hf.2

/-- Direct images exist. -/
theorem HasDirectImages.exists_isPushed (hf : HasDirectImages f) (α : A →ₐ[k] End M) :
    ∃ (V : Crystals Y) (β : A →ₐ[k] End V), IsPushed f α β := by
  have := hf.isRightAdjoint_pull
  have hη := (Adjunction.ofIsRightAdjoint (pull f)).isUniversalArrowTo_unit M
  obtain ⟨β, hβ⟩ := hη.exists_action α
  exact ⟨_, β, _, hη, hβ⟩

/-- Direct images are unique. -/
theorem IsPushed.exists_iso (h : IsPushed f α β) (h' : IsPushed f α β') :
    ∃ e : V ≅ V', ∀ a, β a ≫ e.hom = e.hom ≫ β' a := by
  obtain ⟨η, hη, he⟩ := h
  obtain ⟨η', hη', he'⟩ := h'
  obtain ⟨e, rfl⟩ := hη.exists_iso hη'
  refine ⟨e, fun a => (hη V').1 ?_⟩
  have h := he' a
  dsimp only
  rw [Functor.map_comp, Functor.map_comp, ← reassoc_of% he a, h, Category.assoc]

/-- Direct images of isomorphic crystals. -/
theorem IsPushed.of_iso (h : IsPushed f α β) (e : M ≅ M') (he : ∀ a, α a ≫ e.hom = e.hom ≫ α' a)
    (e' : V ≅ V') (he' : ∀ a, β a ≫ e'.hom = e'.hom ≫ β' a) : IsPushed f α' β' := by
  obtain ⟨η, hη, h⟩ := h
  refine ⟨e.inv ≫ η ≫ (pull f).map e'.hom, (Functor.IsUniversalArrowTo.precomp_iff e.inv _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff e'.hom η).2 hη), fun a => ?_⟩
  rw [← cancel_epi e.hom, ← reassoc_of% he a, e.hom_inv_id_assoc, reassoc_of% h a, Category.assoc,
    Category.assoc, e.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp, he']

/-- Pullback of crystals along a composite. -/
theorem Crystals.pull_comp (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (g : Y.toBasedCategory ⥤ᵇ P.toBasedCategory) : pull (f.comp g) = pull g ⋙ pull f :=
  have := quasicategory_dgAlgebra k
  (pullbackColourMap_comp (isCoCartesianFamily_moduleFamilyProj k)
    (LanglandsTheory.deRhamMap_comp_eq f g)).symm

/-- Direct images along a composite. -/
theorem IsPushed.comp {g : Y.toBasedCategory ⥤ᵇ P.toBasedCategory} {U : Crystals P}
    {γ : A →ₐ[k] End U} (h : IsPushed f α β) (h' : IsPushed g β γ) :
    IsPushed (f.comp g) α γ := by
  obtain ⟨η, hη, h⟩ := h
  obtain ⟨θ, hθ, h'⟩ := h'
  rw [IsPushed, pull_comp]
  refine ⟨η ≫ (pull f).map θ, (hη.comp_iff θ).2 hθ, fun a => ?_⟩
  rw [reassoc_of% h a, ← Functor.map_comp, h', Functor.map_comp, Category.assoc]
  rfl

/-- A direct image along a composite is one along the second map. -/
theorem IsPushed.of_comp {g : Y.toBasedCategory ⥤ᵇ P.toBasedCategory} {U : Crystals P}
    {γ : A →ₐ[k] End U} (h : IsPushed f α β) (h' : IsPushed (f.comp g) α γ) : IsPushed g β γ := by
  obtain ⟨η, hη, h⟩ := h
  rw [IsPushed, pull_comp] at h'
  obtain ⟨ζ, hζ, h'⟩ := h'
  obtain ⟨θ, rfl⟩ := (hη _).2 ζ
  refine ⟨θ, (hη.comp_iff θ).1 hζ, fun a => (hη _).1 ?_⟩
  have h₁ := h' a
  dsimp only at h₁ ⊢
  rw [Functor.map_comp, ← reassoc_of% h a, h₁, Functor.map_comp, Category.assoc]
  rfl

/-- **Base change of universal arrows.** -/
theorem HasDirectImages.exists_iso (hf : HasDirectImages f) (sq : IsCartesian t a f s) :
    ∃ e : pull f ⋙ pull t ≅ pull s ⋙ pull a, ∀ {M : Crystals X} {V : Crystals Y}
      {η : M ⟶ (pull f).obj V}, (pull f).IsUniversalArrowTo η →
        (pull a).IsUniversalArrowTo (N := (pull s).obj V) ((pull t).map η ≫ e.hom.app V) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w := sq.deRhamMap_comp
  obtain ⟨e, -, he⟩ := LanglandsSpectral.exists_colourPullback_square w
  exact ⟨e, fun hη => LanglandsSpectral.isUniversalArrowTo_colourPullback_push w
    (fun ζ hζ => (hf.2.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
      (leftFibrations_points_deRhamMap f hf.1) (isPullback_points_deRhamMap sq w) w hζ) hη he⟩

/-- **Base change.** -/
theorem IsPushed.baseChange (h : IsPushed f α β) (hf : HasDirectImages f)
    (sq : IsCartesian t a f s) : IsPushed a (mapAction (pull t) α) (mapAction (pull s) β) :=
  let ⟨η, hη, h⟩ := h
  let ⟨e, he⟩ := hf.exists_iso sq
  ⟨_, he hη, fun x => by
    change (pull t).map (α x) ≫ (pull t).map η ≫ _ = (_ ≫ _) ≫ (pull a).map ((pull s).map (β x))
    rw [← Functor.map_comp_assoc, h x, Functor.map_comp_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (e.hom.naturality (β x))⟩

/-- **Base change** without actions. -/
theorem IsDirectImage.baseChange (h : IsDirectImage f M V) (hf : HasDirectImages f)
    (sq : IsCartesian t a f s) : IsDirectImage a ((pull t).obj M) ((pull s).obj V) :=
  let ⟨_, hη⟩ := h
  let ⟨_, he⟩ := hf.exists_iso sq
  ⟨_, he hη⟩

/-- **The projection formula**, for actions on the other factor. -/
theorem IsDirectImage.tensor (h : IsDirectImage f M V) (hf : HasDirectImages f) {K : Crystals Y}
    (κ : A →ₐ[k] End K) :
    IsPushed f (tensorAction M (mapAction (pull f) κ)) (tensorAction V κ) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨η, hη⟩ := h
  refine ⟨η ▷ (pull f).obj K ≫ μ (pull f) V K,
    LanglandsSpectral.isUniversalArrowTo_whiskerRight_colourPullback
      (isCoCartesianFamily_moduleFamilyProj k) hf.2 hη K, fun x => ?_⟩
  change M ◁ (pull f).map (κ x) ≫ _ ▷ _ ≫ _ = (_ ▷ _ ≫ _) ≫ (pull f).map (V ◁ κ x)
  rw [whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_right, Category.assoc]

/-- **The projection formula**, for actions on the crystal that is pushed. -/
theorem IsPushed.tensor (h : IsPushed f α β) (hf : HasDirectImages f) (K : Crystals Y) :
    IsPushed f (tensorAction ((pull f).obj K) α) (tensorAction K β) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨η, hη, h⟩ := h
  have hη' : (pull f).IsUniversalArrowTo (η ▷ (pull f).obj K ≫ μ (pull f) V K) :=
    LanglandsSpectral.isUniversalArrowTo_whiskerRight_colourPullback
      (isCoCartesianFamily_moduleFamilyProj k) hf.2 hη K
  have key : (pull f).obj K ◁ η ≫ μ (pull f) K V =
      (β_ _ _).hom ≫ (η ▷ (pull f).obj K ≫ μ (pull f) V K) ≫ (pull f).map (β_ _ _).hom := by
    rw [Category.assoc, Functor.LaxBraided.braided,
      ← BraidedCategory.braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc]
  refine ⟨_, key ▸ (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 hη'), fun x => ?_⟩
  change (pull f).obj K ◁ α x ≫ _ ◁ _ ≫ _ = (_ ◁ _ ≫ _) ≫ (pull f).map (K ◁ β x)
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h x, MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, Functor.LaxMonoidal.μ_natural_right]

/-- **Base change and the projection formula**, for actions on the crystal that is pushed. -/
theorem IsPushed.baseChange_tensor (h : IsPushed f α β) (hf : HasDirectImages f)
    (sq : IsCartesian t a f s) (K : Crystals P) :
    IsPushed a (tensorAction ((pull a).obj K) (mapAction (pull t) α))
      (tensorAction K (mapAction (pull s) β)) :=
  (h.baseChange hf sq).tensor (hf.of_isCartesian sq) K

/-- **Base change and the projection formula**, for actions on the other factor. -/
theorem IsDirectImage.baseChange_tensor (h : IsDirectImage f M V) (hf : HasDirectImages f)
    (sq : IsCartesian t a f s) {K : Crystals P} (κ : A →ₐ[k] End K) :
    IsPushed a (tensorAction ((pull t).obj M) (mapAction (pull a) κ))
      (tensorAction ((pull s).obj V) κ) :=
  (h.baseChange hf sq).tensor (hf.of_isCartesian sq) κ

end Actions

end SatakeTheory.Transforms

end
