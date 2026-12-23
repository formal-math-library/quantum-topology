import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.BundleComonad
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Comonadic.Proofs.GmUnitSplitting
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ProductFrameData

/-!
# The comonad of the atlas `S ⟶ S × X` of a pointed prestack

Let `G₀` be a point of `X` reaching it smooth locally, with automorphisms the values of a functor
`A`, such that the pushforward of the unit from the de Rham prestack of `A` to the point is the
unit plus its desuspension.  Pullback of D-modules along `S ⟶ S × X` has a right adjoint and the
counit is naturally split with kernel desuspension, for every prestack in groupoids `S`.

See more: Lurie, *Higher algebra*, Section 4.7.3.

## Main results

* `LanglandsSpectral.RK1.exists_adjunction_of_isEquivalence`: equivalences are left adjoints;
* `LanglandsSpectral.RK1.exists_atlasAdjunction`: the adjunction with its splitting.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral.RK1

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat DivisionRing.toRatAlgebra

/-- An equivalence of quasicategories is a left adjoint. -/
theorem exists_adjunction_of_isEquivalence {C D : SSet.QCat.{u}} {F : C ⟶ D}
    (h : InfinityCat.IsEquivalence F.hom) :
    ∃ G : D ⟶ C, Nonempty (InfinityCat.Adjunction F G) := by
  obtain ⟨-, -, g, ⟨a, a₀, a₁, ha⟩, b, b₀, b₁, hb⟩ := h
  let G : D ⟶ C := ObjectProperty.homMk g
  obtain ⟨⟨a', ha₁, ha₂⟩⟩ := TwoCells.isIso_twoCell (f := 𝟙 C) (g := F ≫ G) a a₀ a₁ ha
  obtain ⟨⟨b', hb₁, hb₂⟩⟩ := TwoCells.isIso_twoCell (f := G ≫ F) (g := 𝟙 D) b b₀ b₁ hb
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit
    ⟨TwoCells.twoCell a a₀ a₁, a', ha₁, ha₂⟩ ⟨TwoCells.twoCell b b₀ b₁, b', hb₁, hb₂⟩
  exact ⟨G, (InfinityCat.Adjunction.nonempty_iff_bicategory F G).2
    ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

section Bundle

variable {K B P W Y T : Prestack k} {π : P ⟶ B} (hπ : SSet.leftFibrations (Hom.points π))
  {pr : W ⟶ Y} (hpr : SSet.leftFibrations (Hom.points pr)) {i : Y ⟶ P} {vB : B ⟶ Y}
  {r : B ⟶ T} {t : Y ⟶ T} {a : W ⟶ P} {c : W ⟶ K}
  (hu : i ≫ π ≫ r = t) (hvB : i ≫ π ≫ vB = 𝟙 Y) (hsq : a ≫ π = pr ≫ i ≫ π)
  (hA : IsPullback (dgPointsMap a) (dgPointsMap pr) (dgPointsMap π) (dgPointsMap (i ≫ π)))
  (hC : IsPullback (dgPointsMap c) (dgPointsMap pr) (dgPointsMap (toPoint K))
    (dgPointsMap (toPoint Y)))
  (hloc : IsSliceProduct K π hπ)
  (hi : InfinityCat.IsEquivalence (underlyingPullback i))
  (hr : InfinityCat.IsEquivalence (underlyingPullback r))
  {Gq : underlyingQCat (qcohMonoidal hq K) ⟶ underlyingQCat (qcohMonoidal hq (Prestack.point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
    (D := qcohMonoidal hq K) (isSymMonFunctor_pullback hq (toPoint K))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)

-- the composites of the pullbacks are identified by unfolding

set_option maxHeartbeats 1000000 in
-- the composites of the pullbacks are identified by unfolding
include hπ hpr hu hvB hsq hA hC hloc hi hr adjq hGq in
/-- **Pullback along a cover through a bundle with a section has a right adjoint, and the counit
is split with kernel desuspension.** -/
theorem exists_adjunction_splitting_of_bundle
    (h : letI h₀ : IsStableCategory (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
        isStableCategory_qcoh (Prestack.point k)
      letI := h₀.quasicategory
      letI := hoPreadditive h₀
      letI := suspensionHasShift h₀
      ∀ {F₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) ⥤
          hoFunctor.obj (underlyingSSet (qcohMonoidal hq K))}
        (_ : F₀ = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
          (D := qcohMonoidal hq K)
          (isSymMonFunctor_pullback hq (toPoint K))))
        {R₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq K)) ⥤
          hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))}
        (adj₀ : F₀ ⊣ R₀),
      letI e₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
        SSet.hoObj (structureSheaf (Prestack.point k))
      ∃ (p : R₀.obj (F₀.obj e₀) ⟶ e₀) (s : R₀.obj (F₀.obj e₀) ⟶ e₀⟦(-1 : ℤ)⟧)
        (j : e₀⟦(-1 : ℤ)⟧ ⟶ R₀.obj (F₀.obj e₀)),
        adj₀.unit.app e₀ ≫ p = 𝟙 e₀ ∧ j ≫ s = 𝟙 _ ∧
          (p ≫ adj₀.unit.app e₀ : _ ⟶ R₀.obj (F₀.obj e₀)) + s ≫ j = 𝟙 _) :
    (∃ g' : underlyingQCat (qcohMonoidal hq Y) ⟶
        underlyingQCat (qcohMonoidal hq T),
      Nonempty (Bicategory.Adjunction (underlyingFunctor (C := qcohMonoidal hq T)
        (D := qcohMonoidal hq Y)
        (isSymMonFunctor_pullback hq t)) g')) ∧
      letI hS : IsStableCategory (underlyingSSet (qcohMonoidal hq Y)) :=
        isStableCategory_qcoh Y
      letI := hS.quasicategory
      letI := hoPreadditive hS
      letI := suspensionHasShift hS
      ∀ {f : hoFunctor.obj (underlyingSSet (qcohMonoidal hq T)) ⥤
          hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))}
        (_ : f = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq T)
          (D := qcohMonoidal hq Y)
          (isSymMonFunctor_pullback hq t)))
        {g : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y)) ⥤
          hoFunctor.obj (underlyingSSet (qcohMonoidal hq T))} (adj : f ⊣ g),
      ∃ (ι : shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))) (-1 : ℤ) ⟶
          g ⋙ f) (w : ∀ x, ι.app x ≫ adj.counit.app x = 0),
        ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting := by
  obtain ⟨Gπ, adjπ, -⟩ := exists_pushforward_of_isSliceProduct hq hloc adjq hGq
  let fr := underlyingFunctor (C := qcohMonoidal hq T) (D := qcohMonoidal hq B)
    (isSymMonFunctor_pullback hq r)
  let fi := underlyingFunctor (C := qcohMonoidal hq P) (D := qcohMonoidal hq Y)
    (isSymMonFunctor_pullback hq i)
  obtain ⟨Gi, ⟨adji⟩⟩ := exists_adjunction_of_isEquivalence (F := fi) hi
  obtain ⟨Gr, ⟨adjr⟩⟩ := exists_adjunction_of_isEquivalence (F := fr) hr
  obtain ⟨adjπi⟩ := adjπ.nonempty_comp adji
  obtain ⟨adju⟩ := adjr.nonempty_comp adjπi
  have heq : fr ≫ underlyingFunctor (C := qcohMonoidal hq B) (D := qcohMonoidal hq P)
      (isSymMonFunctor_pullback hq π) ≫ fi =
      underlyingFunctor (C := qcohMonoidal hq T) (D := qcohMonoidal hq Y)
        (isSymMonFunctor_pullback hq t) := by
    refine ObjectProperty.hom_ext _ ?_
    change underlyingPullback r ≫ underlyingPullback π ≫ underlyingPullback i =
      underlyingPullback t
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, Category.assoc, hu]
  rw [heq] at adju
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adju⟩
  refine ⟨⟨_, ⟨adj⟩⟩, ?_⟩
  have hS : IsStableCategory (underlyingSSet (qcohMonoidal hq Y)) :=
    isStableCategory_qcoh Y
  have := hS.quasicategory
  let := hoPreadditive hS
  let := suspensionHasShift hS
  intro f hf g adjf
  have h₀ : IsStableCategory (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
    isStableCategory_qcoh (Prestack.point k)
  let := h₀.quasicategory
  let := hoPreadditive h₀
  let := hasZeroObject_hoFunctor h₀.exists_zero
  let := suspensionHasShift h₀
  let := additive_shiftFunctor_hoFunctor h₀
  let := cofiberPretriangulated h₀ (suspensionShiftIso h₀)
  let := hasZeroObject_hoFunctor hS.exists_zero
  let := additive_shiftFunctor_hoFunctor hS
  let := cofiberPretriangulated hS (suspensionShiftIso hS)
  obtain ⟨adj₀⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjq⟩
  exact exists_splitting_counit_of_bundle hq hπ hpr hu hvB hsq hA hC hloc hi hr adjq hGq
    (suspensionShiftIso h₀) (fun _ => Iff.rfl) (suspensionShiftIso hS) (fun _ => Iff.rfl)
    (e₀ := SSet.hoObj (structureSheaf (Prestack.point k)))
    (nonempty_iso_unit_structureSheaf k hq)
    rfl (TwoCells.homotopyAdjunction adj₀) (h rfl (TwoCells.homotopyAdjunction adj₀)) hf adjf

end Bundle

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

include e he hG₀ adjq hGq in
/-- **Pullback of D-modules along the atlas has a right adjoint, and the counit is split with
kernel desuspension.** -/
theorem exists_atlasAdjunction
    (h : letI h₀ : IsStableCategory (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
        isStableCategory_qcoh (Prestack.point k)
      letI := h₀.quasicategory
      letI := hoPreadditive h₀
      letI := suspensionHasShift h₀
      ∀ {F₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) ⥤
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
          (p ≫ adj₀.unit.app e₀ : _ ⟶ R₀.obj (F₀.obj e₀)) + s ≫ j = 𝟙 _) :
    (∃ g' : underlyingQCat (qcohMonoidal hq S.deRham) ⟶
        underlyingQCat (qcohMonoidal hq (S.prod X).deRham),
      Nonempty (Bicategory.Adjunction (underlyingFunctor (C := qcohMonoidal hq (S.prod X).deRham)
        (D := qcohMonoidal hq S.deRham)
        (isSymMonFunctor_pullback hq (ClassicalPrestack.deRhamMap (prodAtlas S G₀)))) g')) ∧
      letI hS : IsStableCategory (underlyingSSet (qcohMonoidal hq S.deRham)) :=
        isStableCategory_qcoh S.deRham
      letI := hS.quasicategory
      letI := hoPreadditive hS
      letI := suspensionHasShift hS
      ∀ {f : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (S.prod X).deRham)) ⥤
          hoFunctor.obj (underlyingSSet (qcohMonoidal hq S.deRham))}
        (_ : f = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (S.prod X).deRham)
          (D := qcohMonoidal hq S.deRham)
          (isSymMonFunctor_pullback hq (ClassicalPrestack.deRhamMap (prodAtlas S G₀)))))
        {g : hoFunctor.obj (underlyingSSet (qcohMonoidal hq S.deRham)) ⥤
          hoFunctor.obj (underlyingSSet (qcohMonoidal hq (S.prod X).deRham))} (adj : f ⊣ g),
      ∃ (ι : shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq S.deRham))) (-1 : ℤ) ⟶
          g ⋙ f) (w : ∀ x, ι.app x ≫ adj.counit.app x = 0),
        ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting := by
  obtain ⟨B, P, W, π, hπ, pr, i, vB, r, a, c, hpr, hu, hvB, hsq, hA, hC, hloc, hi, hr⟩ :=
    exists_prodFrameData S G₀ e he hG₀
  exact exists_adjunction_splitting_of_bundle hq hπ hpr hu hvB hsq hA hC hloc hi hr adjq hGq h

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
