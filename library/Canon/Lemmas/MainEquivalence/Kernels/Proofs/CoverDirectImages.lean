import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImagePush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Detection
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColocalTensor
import Canon.Lemmas.SatakeTheory.Tori.Mates.ProjectionSums

/-!
# Direct images along prestacks with a perfect cover

Let `A` be a prestack with compact units and a perfect cover, such as the de Rham prestack of a
smooth variety, and `p : W ⟶ D` a map of prestacks such that pullback along `p` has a left adjoint
that commutes with base change.  Direct images along `A` carry universal arrows over `A × D` to
universal arrows over `D`.

## Main results

* `SatakeTheory.MainEquivalence.exists_pushforward_prodSnd_of_hasCompactUnits`: pushforward along `A`.
* `SatakeTheory.MainEquivalence.IsDirectImage.isUniversalArrowTo_of_isPerfectCover`: universal arrows.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor InfinityCat.Operators
open Limits (PreservesColimitsOfShape IsZero)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Colours

variable [SSet.Quasicategory (DGAlgebra k)]
  {hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

variable {A A₀ B B₀ V : Prestack k} {q : A ⟶ A₀} {r : B ⟶ B₀} {p : A₀ ⟶ B₀} {p' : A ⟶ B}
  {b : V ⟶ A} {s : V ⟶ A₀}

/-- Direct images of universal arrows are universal if this holds for the images of sheaves with
duals on a cover. -/
theorem isUniversalArrowTo_of_isImageArrow_of_cover
    [(pullbackColourMap hm p).IsRightAdjoint] [(pullbackColourMap hm p').IsRightAdjoint]
    {e : pullbackColourMap hm r ⋙ pullbackColourMap hm p' ≅
      pullbackColourMap hm p ⋙ pullbackColourMap hm q}
    {S : ColoursQCoh hm A ⥤ ColoursQCoh hm A₀} (adj : pullbackColourMap hm q ⊣ S)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) S]
    {T : ColoursQCoh hm B ⥤ ColoursQCoh hm B₀} (adj' : pullbackColourMap hm r ⊣ T)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) T]
    (hθ : ∀ V, KeepsCounits e V) [(pullbackColourMap hm b).IsRightAdjoint]
    (hb : ∀ M, IsZero ((pullbackColourMap hm b).obj M) → IsZero M)
    {U : ColoursQCoh hm V ⥤ ColoursQCoh hm A₀} (adjU : pullbackColourMap hm s ⊣ U)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) U] {L : Type u}
    {o o' : L → ColoursQCoh hm V} [∀ l, ExactPairing (o l) (o' l)]
    (hdet : DetectZero fun l => pullbackColourMap hm s ⋙ tensorRight (o l))
    (ho : ∀ l X, ∃ (Z : _)
      (i : (pullbackColourMap hm s).obj X ⊗ o l ⟶ (pullbackColourMap hm b).obj Z) (N : _)
      (u : Z ⟶ (pullbackColourMap hm p').obj N) (R₀ : ColoursQCoh hm A₀) (N₀ : ColoursQCoh hm B₀)
      (u₀ : R₀ ⟶ (pullbackColourMap hm p).obj N₀), (pullbackColourMap hm b).IsUniversalArrowTo i ∧
        (pullbackColourMap hm p').IsUniversalArrowTo u ∧ IsImageArrow e u u₀ ∧
          (pullbackColourMap hm p).IsUniversalArrowTo u₀)
    {R : ColoursQCoh hm A} {N : ColoursQCoh hm B} {u : R ⟶ (pullbackColourMap hm p').obj N}
    {R₀ : ColoursQCoh hm A₀} {N₀ : ColoursQCoh hm B₀} {u₀ : R₀ ⟶ (pullbackColourMap hm p).obj N₀}
    (h : IsImageArrow e u u₀) (hu : (pullbackColourMap hm p').IsUniversalArrowTo u) :
    (pullbackColourMap hm p).IsUniversalArrowTo u₀ := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let := adj'.rightAdjointCommShift ℤ
  have := adj'.commShift_of_leftAdjoint ℤ
  have := adj'.isTriangulated_rightAdjoint
  let := adjU.rightAdjointCommShift ℤ
  have := adjU.commShift_of_leftAdjoint ℤ
  have := adjU.isTriangulated_rightAdjoint
  let adjb := Adjunction.ofIsRightAdjoint (pullbackColourMap hm b)
  let a (l : L) : pullbackColourMap hm s ⋙ tensorRight (o l) ⊣ tensorRight (o' l) ⋙ U :=
    adjU.comp (tensorRightAdjunction _ _)
  refine h.isUniversalArrowTo e adj adj' hθ (fun l => (a l).comp adjb)
    (fun X hX => hb X (hdet.isZero _ fun l V => ((a l).homEquiv V _).subsingleton_congr.2
      ⟨fun f g => (hX l).eq_of_tgt f g⟩)) (fun l X => ?_) hu
  obtain ⟨Z, i, N, u, R₀, N₀, u₀, hi, hu, h, hu₀⟩ := ho l X
  have hη := adjb.isUniversalArrowTo_unit ((pullbackColourMap hm s).obj X ⊗ o l)
  obtain ⟨j, rfl⟩ := (hη Z).2 i
  have := hη.isIso_of_comp hi
  exact ⟨N, j ≫ u, R₀, N₀, u₀, (Functor.IsUniversalArrowTo.precomp_iff j u).2 hu,
    h.precomp (asIso j), hu₀⟩

/-- **Pushforward along the projection** from the product with a prestack with compact units is
pointwise, preserves coproducts and satisfies the projection formula. -/
theorem exists_pushforward_prodSnd_of_hasCompactUnits {A : Prestack k}
    (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra A)) (W : Prestack k) :
    HasPointwisePushforward (prod.snd A W) ∧
      ∃ (S : ColoursQCoh hm (prod A W) ⥤ ColoursQCoh hm W)
        (adj : pullbackColourMap hm (prod.snd A W) ⊣ S),
        (∀ J : Type u, PreservesColimitsOfShape (Discrete J) S) ∧
          ∀ M N, IsIso (adj.projectionMapRight M N) := by
  have h := hA.of_isPullback (isPullback_dgPointsMap_prod A W).flip
    (leftFibrations_dgPointsAlgebra W)
  rw [Category.comp_id] at h
  have hl := LanglandsTheory.leftFibrations_dgPointsMap_prodSnd A W
  obtain ⟨S, adj, hS⟩ := exists_projection_of_hasCompactUnits hl h
  exact ⟨(exists_pushforward_of_hasCompactUnits _ hl h).1, S, adj, fun J =>
    preservesColimitsOfShape_of_projectionMapRight (C := ColoursQCoh hm W)
      (D := ColoursQCoh hm (prod A W)) adj J, hS⟩

end Colours

/-- Conservative pullback detects zero sheaves in the monoidal homotopy category. -/
theorem isZero_of_isZero_colourPullback {Y T : Prestack k} (φ : Y ⟶ T)
    [(sheafPullback φ).ReflectsIsomorphisms] {M : sheafColours T}
    (hM : IsZero ((colourPullback φ).obj M)) : IsZero M := by
  have := quasicategory_dgAlgebra k
  have hE (P : Prestack k) : (toSheafColours P).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor P)
  exact IsZero.of_full_of_faithful_of_isZero (toSheafColours T).inv M <|
    isZero_of_isZero_sheafPullback φ <| IsZero.of_full_of_faithful_of_isZero (toSheafColours Y) _ <|
      hM.of_iso (((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).app _).symm ≪≫
        (colourPullback φ).mapIso ((toSheafColours T).asEquivalence.counitIso.app M))

variable [SSet.Quasicategory (DGAlgebra k)] {A D W Y : Prestack k} {c : Y ⟶ A}
  (hc : IsPerfectCover c)
  (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra A))
  {p : W ⟶ D} (hp : IsUniversallyLeftAdjointable p)

include hc hA hp

/-- **Direct images along prestacks with a perfect cover keep universal arrows**: the left adjoint
of pullback along `p` commutes with pushforward along such a prestack. -/
theorem IsDirectImage.isUniversalArrowTo_of_isPerfectCover {N : sheafColours (prod A W)}
    {F : sheafColours (prod A D)} {u : N ⟶ (colourPullback (prod.map (𝟙 A) p)).obj F}
    (hu : (colourPullback (prod.map (𝟙 A) p)).IsUniversalArrowTo u) {R : sheafColours W}
    {a : (colourPullback (prod.snd A W)).obj R ⟶ N} (ha : IsDirectImage _ a) {F₀ : sheafColours D}
    {b : (colourPullback (prod.snd A D)).obj F₀ ⟶ F} (hb : IsDirectImage _ b)
    {u₀ : R ⟶ (colourPullback p).obj F₀}
    (h : (colourPullback (prod.snd A W)).map u₀ ≫ MainEquivalence.pullImage (prod.map_snd _ _) b =
      a ≫ u) : (colourPullback p).IsUniversalArrowTo u₀ := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hl : SSet.leftFibrations (Hom.points (prod.snd A D)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (LanglandsTheory.isPullback_points_prodSnd A D).flip A.property
  have sq := (Tori.isPullback_prodMap_id A p).flip
  have w := prod.map_snd (𝟙 A) p
  have hp' := isUniversallyLeftAdjointable_of_isPullback hl sq hp
  have hr := isRightAdjoint_colourPullback hm hp
  have := isRightAdjoint_colourPullback hm hp'
  obtain ⟨e, he, he'⟩ := exists_colourPullback_square w
  have hinv (N : sheafColours D) : e.inv.app N = eqToHom (colourPullback_obj_eq w N).symm := by
    rw [← cancel_epi (e.hom.app N), Iso.hom_inv_id_app, he', eqToHom_trans, eqToHom_refl]
  obtain ⟨-, S, adj, hS, hS'⟩ := exists_pushforward_prodSnd_of_hasCompactUnits (hm := hm) hA W
  obtain ⟨hD, T, adj', hT, hT'⟩ := exists_pushforward_prodSnd_of_hasCompactUnits (hm := hm) hA D
  have hθ (V : sheafColours (prod A D)) : KeepsCounits e V := fun M c hc N => by
    simpa only [hinv, MainEquivalence.pullImage] using IsDirectImage.pullImage_of_leftFibration hl
      hD (isPullback_dgPointsMap_of_points sq.flip w) w hc N
  -- the cover of the product
  have := hm.1.1
  have := SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  let c' : prod Y W ⟶ prod A W := prod.map c (𝟙 W)
  have sqc := LanglandsTheory.isPullback_points_of_bases
    (LanglandsTheory.isPullback_points_prodFst A W) (LanglandsTheory.isPullback_points_prodFst Y W)
    (prod.map_fst c (𝟙 W)) ((prod.map_snd _ _).trans (Category.comp_id _))
  have hc' : IsUniversallyLeftAdjointable c' :=
    hc.isUniversallyLeftAdjointable.of_isPullback hc.leftFibrations sqc.flip
  have := isRightAdjoint_colourPullback hm hc'
  have := isRightAdjoint_colourPullback hm hc.isUniversallyLeftAdjointable
  obtain ⟨U, adjU, hU, -⟩ := exists_pushforward_prodSnd (hm := hm) hc.isPerfectArtinStack W
  obtain ⟨L, x, -, -, hx, hdet⟩ := exists_dualisable_family hc.isPerfectArtinStack
  choose x' hx' using hx
  let _ (l : L) : ExactPairing ((colourPullback (prod.fst Y W)).obj (x l))
      ((colourPullback (prod.fst Y W)).obj (x' l)) :=
    let _ := (hx' l).some
    Functor.Monoidal.mapExactPairing (colourPullback (prod.fst Y W)) (x l) (x' l)
  have hl' : prod.lift (prod.fst Y W) (prod.snd Y W) = 𝟙 _ :=
    prod.hom_ext (by rw [prod.lift_fst, Category.id_comp]) (by rw [prod.lift_snd, Category.id_comp])
  have hz := detectZero_of_isPerfectArtinStack hc.isPerfectArtinStack (fun l => ⟨_, hx' l⟩) hdet
    (hl' ▸ isPointwiseEquivalence_id _) fun l => Tori.toSkeleton_colourPullback (prod.fst Y W) (x l)
  refine isUniversalArrowTo_of_isImageArrow_of_cover (hm := hm) (b := c') (e := e)
    (o' := fun l => (colourPullback (prod.fst Y W)).obj (x' l)) adj adj' hθ (fun M hM => ?_)
    adjU hz (fun l X => ?_) ⟨a, b, ha, hb, ?_⟩ hu
  · have := hc.reflectsIsomorphisms
    have := reflectsIsomorphisms_sheafPullback_prodMap_left c W
    exact isZero_of_isZero_colourPullback c' hM
  · let y := (colourPullback c).leftAdjoint.obj (x l)
    let z := (colourPullback (prod.fst A D)).obj y
    have hκ := (Adjunction.ofIsRightAdjoint (colourPullback p)).isUniversalArrowTo_unit X
    have hκ' := isUniversalArrowTo_colourPullback_push (e := e.symm) w.symm (fun η hη =>
      LanglandsTheory.isKeptUniversal_of_isPullback_right hp hl sq w.symm hη) hκ hinv
    have h := isUniversalArrowTo_whiskerLeft hp' hκ' z
    obtain ⟨e₁, -, he₁⟩ := exists_colourPullback_square (prod.map_fst c (𝟙 W)).symm
    have hi := isUniversalArrowTo_pullback_tensor hc.isUniversallyLeftAdjointable hc.leftFibrations
      sqc.flip (fun A => ⟨_, he₁ A⟩)
      ((Adjunction.ofIsRightAdjoint (colourPullback c)).isUniversalArrowTo_unit (x l))
      ((colourPullback (prod.snd A W)).obj X)
    obtain ⟨j⟩ : Nonempty ((colourPullback (prod.snd Y W)).obj X ≅
        (colourPullback c').obj ((colourPullback (prod.snd A W)).obj X)) :=
      CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
        rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
          Tori.toSkeleton_colourPullback, pullbackClass_pullbackClass, prod.map_snd,
          Category.comp_id])
    obtain ⟨j'⟩ : Nonempty ((colourPullback (prod.fst A W)).obj y ≅
        (colourPullback (prod.map (𝟙 A) p)).obj z) :=
      CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
        rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
          Tori.toSkeleton_colourPullback, pullbackClass_pullbackClass, prod.map_fst,
          Category.comp_id])
    exact ⟨_, (β_ _ _ ≪≫ whiskerLeftIso _ j).hom ≫ _, _, (whiskerRightIso j' _).hom ≫ _, _, _, _,
      (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hi,
      (Functor.IsUniversalArrowTo.precomp_iff _ _).2 h,
      (IsImageArrow.tensor adj adj' hθ _ fun N => (adj'.homEquiv N z).symm.bijective).precomp
        (whiskerRightIso j' _), isUniversalArrowTo_whiskerLeft hp hκ (T.obj z)⟩
  · simpa only [hinv, MainEquivalence.pullImage] using h

end SatakeTheory.MainEquivalence
