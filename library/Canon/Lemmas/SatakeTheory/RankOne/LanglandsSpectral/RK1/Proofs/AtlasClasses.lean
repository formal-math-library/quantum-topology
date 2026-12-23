import Canon.Lemmas.LanglandsSpectral.RK1.ComonadicClasses
import Canon.Lemmas.SatakeTheory.RankOne.IntegralTransform.Proofs.CofreeOrthogonal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TriangulatedColours
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.AtlasComonad

/-!
# Classes of degree two killed on the atlas `S ⟶ S × X`

Let `G₀` be a point of `X` reaching it smooth locally whose automorphisms have the de Rham
cohomology of a circle.  When the unit of the sheaves on `S_dR` has no negative self-extensions
the same holds on `(S × X)_dR`, its endomorphisms are those of the unit on `S_dR`, and one class
of degree two killed on the atlas generates all others, freely when the unit on `S_dR` has no
extension of degree one by itself.

See more: Lurie, *Higher algebra*, Section 4.7.3.

## Main results

* `LanglandsSpectral.RK1.exists_atlasClass`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open MonoidalCategory InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.Operators
  InfinityFoundations
open SatakeTheory.RankOne.LanglandsSpectral.RankOne (suspensionHoQCoh
  isStableCategory_underlyingSSet_qcohMonoidal)
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral.RK1

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat DivisionRing.toRatAlgebra
  RankOne.quasicategory_underlyingSSet_qcohMonoidal RankOne.preadditive_hoQCoh
  RankOne.hasShift_hoQCoh RankOne.hasZeroObject_hoQCoh RankOne.additive_shift_hoQCoh
  RankOne.pretriangulated_hoQCoh

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- **No maps downwards over a reached cover**: if the counit of pullback and pushforward along a
cover reaching every point smooth locally is split with kernel desuspension and `x` has no
negative self-extensions, maps between objects over shifts of `x` vanish downwards. -/
theorem eq_zero_of_shift_lt_of_reached {Z Y : ClassicalPrestack k}
    (G : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (hG : ∀ (y : Y.obj) (p : PrimeSpectrum (Y.p.obj y)), ∃ (z : Z.obj) (b : Y.obj) (m : y ⟶ b),
      Nonempty (G.obj z ⟶ b) ∧ (Y.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Y.p.map m).hom.toRingHom))
    {g' : underlyingQCat (qcohMonoidal hq Z.deRham) ⟶ underlyingQCat (qcohMonoidal hq Y.deRham)}
    (adj : Bicategory.Adjunction (underlyingFunctor (C := qcohMonoidal hq Y.deRham)
      (D := qcohMonoidal hq Z.deRham)
      (isSymMonFunctor_pullback hq (ClassicalPrestack.deRhamMap G))) g')
    {F : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y.deRham)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq Z.deRham))}
    (hF : F = (hoFunctor.map
      (underlyingPullback (ClassicalPrestack.deRhamMap G))).toFunctor)
    (hsplit :
      letI hS : IsStableCategory (underlyingSSet (qcohMonoidal hq Z.deRham)) :=
        isStableCategory_qcoh Z.deRham
      letI := hS.quasicategory
      letI := hoPreadditive hS
      letI := suspensionHasShift hS
      ∀ {f : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y.deRham)) ⥤
          hoFunctor.obj (underlyingSSet (qcohMonoidal hq Z.deRham))}
        (_ : f = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq Y.deRham)
          (D := qcohMonoidal hq Z.deRham)
          (isSymMonFunctor_pullback hq (ClassicalPrestack.deRhamMap G))))
        {g : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Z.deRham)) ⥤
          hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y.deRham))} (adj : f ⊣ g),
      ∃ (ι : shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Z.deRham))) (-1 : ℤ) ⟶
          g ⋙ f) (w : ∀ x, ι.app x ≫ adj.counit.app x = 0),
        ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting)
    (x : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Z.deRham)))
    (hx : ∀ j : ℤ, j < 0 → ∀ θ : x ⟶ x⟦j⟧, θ = 0)
    {a b : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y.deRham))} {i i' : ℤ} (hlt : i' < i)
    (ha : Nonempty (F.obj a ≅ x⟦i⟧)) (hb : Nonempty (F.obj b ≅ x⟦i'⟧)) (φ : a ⟶ b) : φ = 0 := by
  subst hF
  let F' : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y.deRham)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq Z.deRham)) :=
    (hoFunctor.map (underlyingPullback (ClassicalPrestack.deRhamMap G))).toFunctor
  obtain ⟨hc, ht⟩ := exists_isTriangulated_of_preservesSmallColimits.{u}
    (C := underlyingSSet (qcohMonoidal hq Y.deRham)) (D :=
        underlyingSSet (qcohMonoidal hq Z.deRham))
    (F := underlyingPullback (ClassicalPrestack.deRhamMap G))
    (preservesSmallColimits_underlyingPullback_field _)
    (isStableCategory_underlyingSSet_qcohMonoidal hq Z.deRham).exists_zero
    (suspensionHoQCoh hq Y.deRham) (suspensionHoQCoh hq Z.deRham)
    (isStableCategory_underlyingSSet_qcohMonoidal hq Y.deRham).exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y.deRham) fun _ => inferInstance)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  let : F'.CommShift ℤ := hc
  have : F'.IsTriangulated := ht
  obtain ⟨ι, w, hs⟩ := hsplit rfl (TwoCells.homotopyAdjunction adj)
  let hstS := isStableCategory_underlyingSSet_qcohMonoidal hq Z.deRham
  let : Preadditive ((truncation 2).obj (underlyingQCat
      (qcohMonoidal hq Z.deRham)).obj).HomotopyCategory :=
    hoPreadditive hstS
  let : HasShift ((truncation 2).obj (underlyingQCat (qcohMonoidal hq
      Z.deRham)).obj).HomotopyCategory ℤ :=
    suspensionHasShift hstS
  have : ∀ n : ℤ, (shiftFunctor ((truncation 2).obj
      (underlyingQCat (qcohMonoidal hq Z.deRham)).obj).HomotopyCategory n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hstS n
  let ι' : shiftFunctor ((truncation 2).obj
      (underlyingQCat (qcohMonoidal hq Z.deRham)).obj).HomotopyCategory (-1 : ℤ) ⟶
      TwoCells.toHo.obj (g' ≫ underlyingFunctor (C := qcohMonoidal hq Y.deRham)
        (D := qcohMonoidal hq Z.deRham)
        (isSymMonFunctor_pullback hq (ClassicalPrestack.deRhamMap G))) :=
    { app := fun x => ι.app x
      naturality := fun x z m => by
        obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
        obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective z
        exact (ι.naturality m).trans
          (congrArg (ι.app _ ≫ ·) (TwoCells.functor_comp_map g' _ m).symm) }
  have hw : ∀ x, ι'.app x ≫ (TwoCells.toHo.map adj.counit).app x = 0 := fun x => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    exact w _
  refine (TwoCells.subsingleton_hom_of_comonadic adj
    (ClassicalPrestack.isConservative_dmodPullback_of_reached G fun y _ => hG y)
    (ClassicalPrestack.hasPreservedTotalization_dmodPullback_of_reached G fun y _ => hG y)
    (isStableCategory_underlyingSSet_qcohMonoidal hq Y.deRham) (fun n v hv => ?_)
    (fun y => ⟨Iso.refl _⟩) hw (fun z => ?_) x hx a b hlt ha hb).elim _ _
  · obtain ⟨z⟩ := nonempty_shift_iso_of_isSuspension (suspensionHoQCoh hq Y.deRham) hv
    exact ⟨((F'.commShiftIso (1 : ℤ)).app _).symm ≪≫ F'.mapIso z⟩
  · obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective z
    exact hs _

variable (S : ClassicalPrestack k) {X : ClassicalPrestack k}
  (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  {A : CommAlgCat.{u} k ⥤ Type u}
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G₀.obj R ⟶ G₀.obj R // X.p.map g = 𝟙 _} ≃
    A.obj ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G₀.obj R ⟶ G₀.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G₀.obj R' ⟶ G₀.obj R') (hg' : X.p.map g' = 𝟙 _),
    G₀.map m ≫ g' = g ≫ G₀.map m →
      e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG₀ : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G₀.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
  {Gq : underlyingQCat (qcohMonoidal hq (ofFunctor A).deRham) ⟶
    underlyingQCat (qcohMonoidal hq (Prestack.point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
    (D := qcohMonoidal hq (ofFunctor A).deRham)
    (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)
  (h : ∀ {F₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham))}
    (_ : F₀ = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
      (D := qcohMonoidal hq (ofFunctor A).deRham)
      (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))))
    {R₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))}
    (adj₀ : F₀ ⊣ R₀),
    letI e₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
      SSet.hoObj (structureSheaf (Prestack.point k))
    ∃ (p : R₀.obj (F₀.obj e₀) ⟶ e₀) (s : R₀.obj (F₀.obj e₀) ⟶ e₀⟦(-1 : ℤ)⟧)
      (j : e₀⟦(-1 : ℤ)⟧ ⟶ R₀.obj (F₀.obj e₀)),
      adj₀.unit.app e₀ ≫ p = 𝟙 e₀ ∧ j ≫ s = 𝟙 _ ∧
        (p ≫ adj₀.unit.app e₀ : _ ⟶ R₀.obj (F₀.obj e₀)) + s ≫ j = 𝟙 _)

include e he hG₀ adjq hGq h in
/-- **The class of the atlas.** -/
theorem exists_atlasClass
    {a : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (S.prod X).deRham))}
    {F : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (S.prod X).deRham)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq S.deRham))}
    (hF : F = (hoFunctor.map
      (underlyingPullback (ClassicalPrestack.deRhamMap (prodAtlas S G₀)))).toFunctor)
    (hneg : ∀ j : ℤ, j < 0 → ∀ θ : F.obj a ⟶ (F.obj a)⟦j⟧, θ = 0)
    {L : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (S.prod X).deRham))}
    (i : L ≅ a⟦(2 : ℤ)⟧) :
    Function.Bijective (F.map : (a ⟶ a) → _) ∧
      (∀ j : ℤ, j < 0 → ∀ θ : a ⟶ a⟦j⟧, θ = 0) ∧
      ∃ c : a ⟶ L, F.map c = 0 ∧ (∀ e' : a ⟶ L, F.map e' = 0 → ∃ φ : a ⟶ a, e' = φ ≫ c) ∧
        ((∀ θ : F.obj a ⟶ (F.obj a)⟦(1 : ℤ)⟧, θ = 0) →
          ∀ φ : a ⟶ a, φ ≫ c = 0 → φ = 0) := by
  let Z := (S.prod X).deRham
  obtain ⟨⟨g', ⟨adj⟩⟩, hsplit⟩ := exists_atlasAdjunction hq S G₀ e he hG₀ adjq hGq h
  subst hF
  let F' : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Z)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq S.deRham)) :=
    (hoFunctor.map (underlyingPullback (ClassicalPrestack.deRhamMap (prodAtlas S G₀)))).toFunctor
  obtain ⟨hc, ht⟩ := exists_isTriangulated_of_preservesSmallColimits.{u}
    (C := underlyingSSet (qcohMonoidal hq Z)) (D := underlyingSSet (qcohMonoidal hq S.deRham))
    (F := underlyingPullback (ClassicalPrestack.deRhamMap (prodAtlas S G₀)))
    (preservesSmallColimits_underlyingPullback_field _)
    (isStableCategory_underlyingSSet_qcohMonoidal hq S.deRham).exists_zero
    (suspensionHoQCoh hq Z) (suspensionHoQCoh hq S.deRham)
    (isStableCategory_underlyingSSet_qcohMonoidal hq Z).exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Z) fun _ => inferInstance)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  let : F'.CommShift ℤ := hc
  have : F'.IsTriangulated := ht
  obtain ⟨ι, w, hs⟩ := hsplit rfl (TwoCells.homotopyAdjunction adj)
  have hdown : ∀ (a' b : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Z))) (i i' : ℤ), i' < i →
      Nonempty (F'.obj a' ≅ (F'.obj a)⟦i⟧) → Nonempty (F'.obj b ≅ (F'.obj a)⟦i'⟧) →
      ∀ φ : a' ⟶ b, φ = 0 := fun a' b i₁ i₂ hlt ha hb =>
    eq_zero_of_shift_lt_of_reached hq (prodAtlas S G₀) (exists_smooth_reach_prodAtlas S G₀ hG₀)
      adj rfl hsplit _ hneg hlt ha hb
  have hM : ∀ y : hoFunctor.obj (underlyingSSet (qcohMonoidal hq S.deRham)),
      Nonempty ((shiftFunctor _ (-1 : ℤ)).obj y ≅ y⟦(-1 : ℤ)⟧) := fun y => ⟨Iso.refl _⟩
  let adj' : F' ⊣ HoCat.functor g' := TwoCells.homotopyAdjunction adj
  refine ⟨bijective_map_of_splitting_counit adj' hM hs hdown ⟨Iso.refl _⟩ ⟨Iso.refl _⟩,
    fun j hj => hdown a _ 0 j hj ⟨((shiftFunctorZero _ ℤ).app _).symm⟩
      ⟨(F'.commShiftIso j).app a⟩, ?_⟩
  obtain ⟨c, hc₀, hgen, hfree⟩ := exists_class_generating_kernel adj' hM hs hdown
  refine ⟨c ≫ i.inv, ?_, fun e' he' => ?_, fun hext φ hφ => hfree hext φ ?_⟩
  · exact (F'.map_comp _ _).trans ((congrArg (· ≫ F'.map i.inv) hc₀).trans zero_comp)
  · obtain ⟨φ, hφ⟩ := hgen (e' ≫ i.hom)
      ((F'.map_comp _ _).trans ((congrArg (· ≫ F'.map i.hom) he').trans zero_comp))
    exact ⟨φ, by rw [← Category.assoc, ← hφ, Category.assoc, i.hom_inv_id, Category.comp_id]⟩
  · rwa [← Category.assoc, ← cancel_mono i.hom, Category.assoc, i.inv_hom_id, Category.comp_id,
      zero_comp] at hφ

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
