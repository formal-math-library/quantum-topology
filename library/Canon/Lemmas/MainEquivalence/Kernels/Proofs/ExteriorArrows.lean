import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CoverSquares
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantKernels
import Canon.Lemmas.MainEquivalence.Kernels.SeenArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineInclusions

/-!
# Arrows from exterior products

Let `z : U ⟶ W` be a map of prestacks and `w : E ⟶ z^* y` an arrow of sheaves along which the arrows
from `y` to certain sheaves are seen, for example a chart that shows the coefficients of a universal
object.  Let `T` be a prestack with a perfect cover, for example a smooth variety or its de Rham
prestack.  Then the arrows from the exterior products of `y` with sheaves on `T` are seen along the
exterior products of `w`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exteriorArrow`: the exterior product of an arrow with a sheaf.
* `SatakeTheory.MainEquivalence.bijective_exteriorArrow_comp`: arrows from exterior products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Products of arrows to inverse images, restricted. -/
theorem tensorHom_μ_restrictArrow {A B C : Prestack k} {σ : A ⟶ B} {s : B ⟶ C} {j : A ⟶ C}
    (h : σ ≫ s = j) {X Y : sheafColours C} {P Q : sheafColours B} {P' Q' : sheafColours A}
    (x : P ⟶ (colourPullback s).obj X) (y : Q ⟶ (colourPullback s).obj Y)
    (x' : P' ⟶ (colourPullback σ).obj P) (y' : Q' ⟶ (colourPullback σ).obj Q) :
    ((x' ⊗ₘ y') ≫ μ (colourPullback σ) P Q) ≫ restrictArrow (colourPullback σ)
        (colourPullback_of_comp h) ((x ⊗ₘ y) ≫ μ (colourPullback s) X Y) =
      ((x' ≫ restrictArrow (colourPullback σ) (colourPullback_of_comp h) x) ⊗ₘ
        (y' ≫ restrictArrow (colourPullback σ) (colourPullback_of_comp h) y)) ≫
          μ (colourPullback j) X Y := by
  have h₁ := restrictArrow_μ h X Y
  simp only [restrictArrow] at h₁ ⊢
  simp only [Functor.map_comp, Category.assoc, ← tensorHom_comp_tensorHom, ← h₁, μ_natural_assoc]

section Squares

variable {W U T Z Z' : Prestack k} {z : U ⟶ W} {p : Z ⟶ W} {t : Z ⟶ T} {p' : Z' ⟶ U} {t' : Z' ⟶ T}
  {ζ : Z' ⟶ Z} (hp : p' ≫ z = ζ ≫ p) (ht : ζ ≫ t = t') {y : sheafColours W} {E : sheafColours U}
  (w : E ⟶ (colourPullback z).obj y)

/-- The exterior product of an arrow to an inverse image with a sheaf on another factor. -/
def exteriorArrow (A : sheafColours T) :
    (colourPullback p').obj E ⊗ (colourPullback t').obj A ⟶
      (colourPullback ζ).obj ((colourPullback p).obj y ⊗ (colourPullback t).obj A) :=
  (squareArrow ((colourPullback_of_comp hp).trans (colourPullback_comp rfl)) w ⊗ₘ
    eqToHom (Functor.congr_obj (colourPullback_of_comp ht) A).symm) ≫ μ (colourPullback ζ) _ _

theorem exteriorArrow_naturality {A B : sheafColours T} (f : A ⟶ B) :
    (colourPullback p').obj E ◁ (colourPullback t').map f ≫ exteriorArrow hp ht w B =
      exteriorArrow hp ht w A ≫ (colourPullback ζ).map
        ((colourPullback p).obj y ◁ (colourPullback t).map f) := by
  have h := Functor.congr_hom (colourPullback_of_comp ht).symm f
  simp only [Functor.comp_map] at h
  rw [exteriorArrow, exteriorArrow, Category.assoc, ← μ_natural_right]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, h, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]

variable {Y P P' : Prestack k} {c : Y ⟶ T} {q : P ⟶ W} {s : P ⟶ Y} {d : P ⟶ Z} {q' : P' ⟶ U}
  {s' : P' ⟶ Y} {d' : P' ⟶ Z'} {j : P' ⟶ P} {V : sheafColours Y} {S : sheafColours T}
  (η : V ⟶ (colourPullback c).obj S)

variable (y) in
/-- The exterior product of a sheaf with an arrow to an inverse image on another factor. -/
def coverArrow (hq : d ≫ p = q) (hs : s ≫ c = d ≫ t) :
    (colourPullback q).obj y ⊗ (colourPullback s).obj V ⟶
      (colourPullback d).obj ((colourPullback p).obj y ⊗ (colourPullback t).obj S) :=
  (eqToHom (Functor.congr_obj (colourPullback_of_comp hq) y).symm ⊗ₘ
    squareArrow ((colourPullback_of_comp hs).trans (colourPullback_comp rfl)) η) ≫
      μ (colourPullback d) _ _

/-- The exterior products of two arrows can be taken in either order. -/
theorem coverArrow_comp_exteriorArrow (hq : d ≫ p = q) (hs : s ≫ c = d ≫ t) (hq' : d' ≫ p' = q')
    (hs' : s' ≫ c = d' ≫ t') (hz : q' ≫ z = j ≫ q) (hj : j ≫ s = s') (hd : j ≫ d = d' ≫ ζ) :
    coverArrow E η hq' hs' ≫ restrictArrow (colourPullback d') (colourPullback_of_comp rfl)
        (exteriorArrow hp ht w S) =
      exteriorArrow hz hj w V ≫ restrictArrow (colourPullback j) (colourPullback_of_comp hd)
        (coverArrow y η hq hs) := by
  have h₀ := colourPullback_of_comp (rfl : d' ≫ ζ = _)
  have h₁ := eqToHom_comp_restrictArrow_squareArrow h₀ (colourPullback_of_comp hd)
    ((colourPullback_of_comp hp).trans (colourPullback_comp rfl)) (colourPullback_of_comp hq)
    (colourPullback_of_comp hq') ((colourPullback_of_comp hz).trans (colourPullback_comp rfl)) w
  have h₂ := eqToHom_comp_restrictArrow_squareArrow (colourPullback_of_comp hd) h₀
    ((colourPullback_of_comp hs).trans (colourPullback_comp rfl)) (colourPullback_of_comp ht)
    (colourPullback_of_comp hj) ((colourPullback_of_comp hs').trans (colourPullback_comp rfl)) η
  rw [coverArrow, coverArrow, exteriorArrow, exteriorArrow, tensorHom_μ_restrictArrow rfl,
    tensorHom_μ_restrictArrow hd, h₁, h₂]

/-- Exterior products with universal arrows are universal. -/
theorem isUniversalArrowTo_coverArrow (hq : d ≫ p = q) (hs : s ≫ c = d ≫ t)
    (hc : IsUniversallyLeftAdjointable c) (hl : SSet.leftFibrations (Hom.points c))
    (sq : IsPullback (Hom.points s) (Hom.points d) (Hom.points c) (Hom.points t))
    {η : V ⟶ (colourPullback c).obj S} (hη : (colourPullback c).IsUniversalArrowTo η)
    (y : sheafColours W) : (colourPullback d).IsUniversalArrowTo (coverArrow y η hq hs) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨e, -, he⟩ := exists_colourPullback_square hs
  have h := isUniversalArrowTo_whiskerLeft (hc.of_isPullback hl sq)
    (isUniversalArrowTo_colourPullback_push hs (fun ζ hζ => (hc.isLeftAdjointableAt_field
      (𝟙 T)).isKeptUniversal_of_isPullback hl sq hs hζ) hη he) ((colourPullback p).obj y)
  rw [coverArrow, MonoidalCategory.tensorHom_def, Category.assoc, squareArrow]
  rw [he] at h
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2 h

/-- **Arrows from inverse images** are seen along a base change if those to direct images are. -/
theorem bijective_squareArrow_comp_of_isDirectImage (hz : q' ≫ z = j ≫ q) {R : sheafColours P}
    {F : sheafColours W} {a : (colourPullback q).obj F ⟶ R} (ha : IsDirectImage q a)
    (ha' : IsDirectImage q' (MainEquivalence.pullImage hz.symm a))
    (h : Function.Bijective fun φ : y ⟶ F => w ≫ (colourPullback z).map φ) :
    Function.Bijective fun ψ : (colourPullback q).obj y ⟶ R =>
      squareArrow ((colourPullback_of_comp hz).trans (colourPullback_comp rfl)) w ≫
        (colourPullback j).map ψ := by
  refine (Function.Bijective.of_comp_iff _ (ha y)).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp ((ha' E).comp h)
  have := squareArrow_comp ((colourPullback_of_comp hz).trans (colourPullback_comp rfl)) w φ
  simp only [Function.comp_apply, Functor.map_comp, ← reassoc_of% this, MainEquivalence.pullImage]
  simp [squareArrow]

end Squares

variable {W U Y : Prestack k}

omit [CharZero k] in
/-- The cover of a product by a cover of one factor. -/
theorem exists_coverMap {T Z : Prestack k} {p : Z ⟶ W} {t : Z ⟶ T} (hZ : IsIso (prod.lift p t))
    (c : Y ⟶ T) : ∃ d : prod W Y ⟶ Z, d ≫ p = prod.fst W Y ∧ prod.snd W Y ≫ c = d ≫ t ∧
      IsPullback (Hom.points (prod.snd W Y)) (Hom.points d) (Hom.points c) (Hom.points t) := by
  have h₁ : (prod.map (𝟙 W) c ≫ inv (prod.lift p t)) ≫ p = prod.fst W Y := by
    rw [Category.assoc, (IsIso.inv_comp_eq _).2 (prod.lift_fst p t).symm, prod.map_fst,
      Category.comp_id]
  have h₂ : (prod.map (𝟙 W) c ≫ inv (prod.lift p t)) ≫ t = prod.snd W Y ≫ c := by
    rw [Category.assoc, (IsIso.inv_comp_eq _).2 (prod.lift_snd p t).symm, prod.map_snd]
  exact ⟨_, h₁, h₂.symm, (LanglandsTheory.isPullback_points_of_bases (isPullback_points_of_isIso hZ)
    (LanglandsTheory.isPullback_points_prodSnd W Y) h₂ h₁).flip⟩

variable [SSet.Quasicategory (DGAlgebra k)]

/-- Pushforward from a product with a perfect Artin stack to the other factor is pointwise. -/
theorem hasPointwisePushforward_prodFst (hY : IsPerfectArtinStack Y) (W : Prestack k) :
    HasPointwisePushforward (prod.fst W Y) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨G, adj, hG⟩ := exists_pushforward_toPoint hm Y hY.2.1 hY.2.2
  exact hasPointwisePushforward_of_isSliceProduct hm (IsSliceProduct.of_isPullback_toPoint
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (LanglandsTheory.isPullback_points_prodFst W Y).flip Y.property)
    (isPullback_dgPointsMap_of_points (t := prod.snd W Y) (b := toPoint Y) (s := toPoint W)
      (LanglandsTheory.isPullback_points_prodSnd W Y) (toPoint_ext _ _))) adj hG

/-- The case of a sheaf with a dual on a perfect Artin stack. -/
theorem bijective_exteriorArrow_comp_of_dual (hY : IsPerfectArtinStack Y) {z : U ⟶ W}
    {y : sheafColours W} {E : sheafColours U} (w : E ⟶ (colourPullback z).obj y)
    {M : sheafColours (prod W Y)} (V V' : sheafColours Y) [ExactPairing V V']
    (h : ∀ {F : sheafColours W} {a : (colourPullback (prod.fst W Y)).obj F ⟶
      M ⊗ (colourPullback (prod.snd W Y)).obj V'}, IsDirectImage _ a →
        Function.Bijective fun φ : y ⟶ F => w ≫ (colourPullback z).map φ) :
    Function.Bijective fun φ : (colourPullback (prod.fst W Y)).obj y ⊗
        (colourPullback (prod.snd W Y)).obj V ⟶ M =>
      exteriorArrow (prod.map_fst z (𝟙 Y)).symm ((prod.map_snd z (𝟙 Y)).trans (Category.comp_id _))
        w V ≫ (colourPullback (prod.map z (𝟙 Y))).map φ := by
  have hz := (prod.map_fst z (𝟙 Y)).symm
  have hj := (prod.map_snd z (𝟙 Y)).trans (Category.comp_id _)
  have hl : SSet.leftFibrations (Hom.points (prod.fst W Y)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (LanglandsTheory.isPullback_points_prodFst W Y).flip Y.property
  have hP := hasPointwisePushforward_prodFst hY W
  let _ := Functor.Monoidal.mapExactPairing (colourPullback (prod.snd W Y)) V V'
  obtain ⟨F, a, ha⟩ := exists_isDirectImage_of_leftFibration hl hP
    (M ⊗ (colourPullback (prod.snd W Y)).obj V')
  have ha' := ha.pullImage_of_leftFibration hl hP (isPullback_dgPointsMap_of_points
    (LanglandsTheory.isPullback_points_of_bases (LanglandsTheory.isPullback_points_prodFst W Y)
      (LanglandsTheory.isPullback_points_prodFst U Y) hz.symm hj) hz.symm) hz.symm
  have h₁ := bijective_whiskerRight_comp_map (colourPullback (prod.map z (𝟙 Y))) _
    ((colourPullback (prod.snd W Y)).obj V) ((colourPullback (prod.snd W Y)).obj V')
    (bijective_squareArrow_comp_of_isDirectImage w hz ha ha' (h ha))
  let e := eqToIso (Functor.congr_obj (colourPullback_of_comp hj) V).symm
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((whiskerLeftIso ((colourPullback (prod.fst U Y)).obj E) e).homFromEquiv.symm.bijective.comp h₁)
  simp only [exteriorArrow, MonoidalCategory.tensorHom_def', Category.assoc]
  rfl

section Colours

variable {T Z Z' : Prestack k} {hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

/-- Arrows from exterior products are seen along a natural map if this holds for sheaves with a
universal arrow from a sheaf with a dual on a perfect cover. -/
theorem bijective_comp_map_of_isPerfectCover {c : Y ⟶ T} (hc : IsPerfectCover c) {t : Z ⟶ T}
    {t' : Z' ⟶ T} {ζ : Z' ⟶ Z} {K N : ColoursQCoh hm Z} {K' : ColoursQCoh hm Z'}
    (τ : pullbackColourMap hm t' ⋙ tensorLeft K' ⟶
      (pullbackColourMap hm t ⋙ tensorLeft K) ⋙ pullbackColourMap hm ζ)
    (h : ∀ {V V' : ColoursQCoh hm Y} [ExactPairing V V'] {S : ColoursQCoh hm T}
      {η : V ⟶ (pullbackColourMap hm c).obj S}, (pullbackColourMap hm c).IsUniversalArrowTo η →
        Function.Bijective fun φ : K ⊗ (pullbackColourMap hm t).obj S ⟶ N =>
          τ.app S ≫ (pullbackColourMap hm ζ).map φ) (A : ColoursQCoh hm T) :
    Function.Bijective fun φ : K ⊗ (pullbackColourMap hm t).obj A ⟶ N =>
      τ.app A ≫ (pullbackColourMap hm ζ).map φ := by
  obtain ⟨L, x, hx, hdet⟩ := exists_dualisable_generators hm hc.isPerfectArtinStack
  let Q := pullbackColourMap hm c
  have : Q.IsRightAdjoint := isRightAdjoint_colourPullback hm hc.isUniversallyLeftAdjointable
  have := (hc.hasCompactGenerators (hm := hm)).1
  let adj := Adjunction.ofIsRightAdjoint Q
  have hη (l) := (adj.isUniversalArrowTo_unit (x l)).shift
  refine bijective_comp_map_of_compact τ (fun l => Q.leftAdjoint.obj (x l)) (fun l => ?_)
    (fun M hM => hc.isZero hm (hdet _ fun l n f => ?_)) (fun l n => ?_) A
  · obtain ⟨P, ⟨_⟩⟩ := hx l 0
    exact factorsFiniteSums_obj adj ((factorsFiniteSums _).prop_of_iso
      ((shiftFunctorZero _ ℤ).app _)
        (factorsFiniteSums_of_exactPairing hc.isPerfectArtinStack ((x l)⟦(0 : ℤ)⟧) P))
  · obtain ⟨g, rfl⟩ := (hη l n M).2 f
    simp only [hM l n g, Functor.map_zero, Limits.comp_zero]
  · obtain ⟨P, ⟨_⟩⟩ := hx l n
    exact h (V := (x l)⟦n⟧) (V' := P) (hη l n)

end Colours

variable {T Z Z' : Prestack k} {z : U ⟶ W} {p : Z ⟶ W} {t : Z ⟶ T} {p' : Z' ⟶ U} {t' : Z' ⟶ T}
  {ζ : Z' ⟶ Z} (hp : p' ≫ z = ζ ≫ p) (ht : ζ ≫ t = t') {y : sheafColours W} {E : sheafColours U}
  (w : E ⟶ (colourPullback z).obj y) (hZ : IsIso (prod.lift p t)) (hZ' : IsIso (prod.lift p' t'))
  {c : Y ⟶ T} (hc : IsPerfectCover c) {N : sheafColours Z}
  (hN : ∀ {d : prod W Y ⟶ Z}, d ≫ p = prod.fst W Y → d ≫ t = prod.snd W Y ≫ c →
    ∀ (V V' : sheafColours Y) [ExactPairing V' V] {F : sheafColours W}
      {a : (colourPullback (prod.fst W Y)).obj F ⟶
        (colourPullback d).obj N ⊗ (colourPullback (prod.snd W Y)).obj V}, IsDirectImage _ a →
          Function.Bijective fun φ : y ⟶ F => w ≫ (colourPullback z).map φ)

include hZ hZ' hc hN

/-- The case of a sheaf with a universal arrow from a sheaf with a dual on the cover. -/
theorem bijective_exteriorArrow_comp_of_universal {V V' : sheafColours Y} [ExactPairing V V']
    {S : sheafColours T} {η : V ⟶ (colourPullback c).obj S}
    (hη : (colourPullback c).IsUniversalArrowTo η) :
    Function.Bijective fun φ : (colourPullback p).obj y ⊗ (colourPullback t).obj S ⟶ N =>
      exteriorArrow hp ht w S ≫ (colourPullback ζ).map φ := by
  obtain ⟨d, hdp, hdt, sq⟩ := exists_coverMap hZ c
  obtain ⟨d', hdp', hdt', sq'⟩ := exists_coverMap hZ' c
  have hz := prod.map_fst z (𝟙 Y)
  have hj := (prod.map_snd z (𝟙 Y)).trans (Category.comp_id _)
  have hd : prod.map z (𝟙 Y) ≫ d = d' ≫ ζ := by
    rw [← cancel_mono (prod.lift p t)]
    refine prod.hom_ext ?_ ?_
    · simp only [Category.assoc, prod.lift_fst, hdp, hz, ← hp, reassoc_of% hdp']
    · simp only [Category.assoc, prod.lift_snd, ht, ← hdt, ← hdt', reassoc_of% hj]
  have hl := hc.isUniversallyLeftAdjointable
  exact bijective_comp_map_of_universal (colourPullback_of_comp rfl) (colourPullback_of_comp hd)
    (isUniversalArrowTo_coverArrow hdp hdt hl hc.leftFibrations sq hη y)
    (isUniversalArrowTo_coverArrow hdp' hdt' hl hc.leftFibrations sq' hη E)
    (coverArrow_comp_exteriorArrow hp ht w η hdp hdt hdp' hdt' hz.symm hj hd)
    (bijective_exteriorArrow_comp_of_dual hc.isPerfectArtinStack w V V' fun ha =>
      hN hdp hdt.symm V' V ha)

/-- **Arrows from exterior products** of `y` with sheaves on a base with a perfect cover are seen
along exterior products of `w` if the arrows from `y` to direct images are seen along `w`. -/
theorem bijective_exteriorArrow_comp (A : sheafColours T) :
    Function.Bijective fun φ : (colourPullback p).obj y ⊗ (colourPullback t).obj A ⟶ N =>
      exteriorArrow hp ht w A ≫ (colourPullback ζ).map φ :=
  bijective_comp_map_of_isPerfectCover (hm := isCoCartesianFamily_moduleFamilyProj k) hc
    (t' := t') (K' := (colourPullback p').obj E)
    { app := exteriorArrow hp ht w
      naturality _ _ f := exteriorArrow_naturality hp ht w f }
    (fun {V V'} _ _ _ hη =>
      bijective_exteriorArrow_comp_of_universal (V := V) (V' := V') hp ht w hZ hZ' hc hN hη) A

end SatakeTheory.MainEquivalence

end
