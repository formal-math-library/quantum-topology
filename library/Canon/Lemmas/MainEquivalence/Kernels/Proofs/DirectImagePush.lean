import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceUniversal
import Canon.Lemmas.MainEquivalence.Kernels.CouniversalDescent
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageCharts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PerfectCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ProductDetection
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorTransform

/-!
# Direct images along perfect stacks and left adjoints of pullback

Let `A` be a perfect stack and `p : W ⟶ D` a map of prestacks such that pullback along `p` has a
left adjoint that commutes with base change.  Direct images along `A` carry universal arrows over
`A × D` to universal arrows over `D`.

## Main result

* `SatakeTheory.MainEquivalence.IsDirectImage.isUniversalArrowTo`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory
open Limits (PreservesColimitsOfShape)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A D : Prestack k}

section Colours

variable [SSet.Quasicategory (DGAlgebra k)]
  {hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Pushforward along the projection** from the product with a perfect stack preserves coproducts
and satisfies the projection formula. -/
theorem exists_pushforward_prodSnd (hA : IsPerfectArtinStack A) (W : Prestack k) :
    ∃ (S : ColoursQCoh hm (prod A W) ⥤ ColoursQCoh hm W)
      (adj : pullbackColourMap hm (prod.snd A W) ⊣ S),
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) S) ∧
        ∀ M N, IsIso (adj.projectionMapRight M N) := by
  obtain ⟨G, adj, hG⟩ := exists_cocontinuous_pushforward_prodSnd hm hA W
  obtain ⟨S, ⟨adjS⟩, -⟩ := exists_adjunction_homotopyColours (C := qcohMonoidal hm W)
    (D := qcohMonoidal hm (prod A W)) (isSymMonFunctor_pullback hm (prod.snd A W)) adj
  obtain ⟨G', adj', hG'⟩ := Tori.exists_projectionFormula_prodSnd (hq := hm) hA W
  exact ⟨S, adjS, fun J => preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hm W)
    (D := qcohMonoidal hm (prod A W)) (isSymMonFunctor_pullback hm (prod.snd A W))
    (isCocomplete_qcoh _) adj hG adjS J, fun M N =>
      isIso_projectionMapRight (C := qcohMonoidal hm W) (D := qcohMonoidal hm (prod A W))
        (isSymMonFunctor_pullback hm (prod.snd A W)) adj' hG' adjS M N⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

/-- Direct images of universal arrows are universal if this holds for products with sheaves with
duals. -/
theorem isUniversalArrowTo_of_isImageArrow {W : Prestack k} {p : W ⟶ D} {p' : prod A W ⟶ prod A D}
    [(pullbackColourMap hm p).IsRightAdjoint] [(pullbackColourMap hm p').IsRightAdjoint]
    {e : pullbackColourMap hm (prod.snd A D) ⋙ pullbackColourMap hm p' ≅
      pullbackColourMap hm p ⋙ pullbackColourMap hm (prod.snd A W)}
    {S : ColoursQCoh hm (prod A W) ⥤ ColoursQCoh hm W}
    (adj : pullbackColourMap hm (prod.snd A W) ⊣ S)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) S]
    {T : ColoursQCoh hm (prod A D) ⥤ ColoursQCoh hm D}
    (adj' : pullbackColourMap hm (prod.snd A D) ⊣ T)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) T]
    (hθ : ∀ V, KeepsCounits e V) {L : Type u} {o o' : L → ColoursQCoh hm (prod A W)}
    [∀ l, ExactPairing (o l) (o' l)]
    (hdet : DetectZero fun l => pullbackColourMap hm (prod.snd A W) ⋙ tensorRight (o l))
    (ho : ∀ l X, ∃ (N : _) (u : (pullbackColourMap hm (prod.snd A W)).obj X ⊗ o l ⟶
      (pullbackColourMap hm p').obj N) (R₀ : ColoursQCoh hm W) (N₀ : ColoursQCoh hm D)
      (u₀ : R₀ ⟶ (pullbackColourMap hm p).obj N₀), (pullbackColourMap hm p').IsUniversalArrowTo u ∧
        IsImageArrow e u u₀ ∧ (pullbackColourMap hm p).IsUniversalArrowTo u₀)
    {R : ColoursQCoh hm (prod A W)} {N : ColoursQCoh hm (prod A D)}
    {u : R ⟶ (pullbackColourMap hm p').obj N} {R₀ : ColoursQCoh hm W} {N₀ : ColoursQCoh hm D}
    {u₀ : R₀ ⟶ (pullbackColourMap hm p).obj N₀} (h : IsImageArrow e u u₀)
    (hu : (pullbackColourMap hm p').IsUniversalArrowTo u) :
    (pullbackColourMap hm p).IsUniversalArrowTo u₀ := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let := adj'.rightAdjointCommShift ℤ
  have := adj'.commShift_of_leftAdjoint ℤ
  have := adj'.isTriangulated_rightAdjoint
  let a (l : L) : pullbackColourMap hm (prod.snd A W) ⋙ tensorRight (o l) ⊣
      tensorRight (o' l) ⋙ S := adj.comp (tensorRightAdjunction _ _)
  exact h.isUniversalArrowTo e adj adj' hθ a (fun X hX => hdet.isZero X fun l V =>
    ((a l).homEquiv V X).subsingleton_congr.2 ⟨fun f g => (hX l).eq_of_tgt f g⟩) ho hu

end Colours

/-- **Direct images along perfect stacks keep universal arrows**: the left adjoint of pullback along
`p` commutes with pushforward along a perfect stack. -/
theorem IsDirectImage.isUniversalArrowTo (hA : IsPerfectArtinStack A) {W : Prestack k} {p : W ⟶ D}
    (hp : IsUniversallyLeftAdjointable p) {R : sheafColours (prod A W)}
    {G : sheafColours (prod A D)} {u : R ⟶ (colourPullback (prod.map (𝟙 A) p)).obj G}
    (hu : (colourPullback (prod.map (𝟙 A) p)).IsUniversalArrowTo u) {R₀ : sheafColours W}
    {a : (colourPullback (prod.snd A W)).obj R₀ ⟶ R} (ha : IsDirectImage _ a) {G₀ : sheafColours D}
    {b : (colourPullback (prod.snd A D)).obj G₀ ⟶ G} (hb : IsDirectImage _ b)
    {u₀ : R₀ ⟶ (colourPullback p).obj G₀}
    (h : (colourPullback (prod.snd A W)).map u₀ ≫ MainEquivalence.pullImage (prod.map_snd _ _) b =
      a ≫ u) : (colourPullback p).IsUniversalArrowTo u₀ := by
  have := quasicategory_dgAlgebra k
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
  have hθ (V : sheafColours (prod A D)) : KeepsCounits e V := fun M c hc N => by
    simpa only [hinv, MainEquivalence.pullImage] using IsDirectImage.pullImage_of_leftFibration hl
      (LanglandsTheory.hasPointwisePushforward_prodSnd hm hA D)
        (isPullback_dgPointsMap_of_points sq.flip w) w hc N
  obtain ⟨S, adj, hS, hS'⟩ := exists_pushforward_prodSnd (hm := hm) hA W
  obtain ⟨T, adj', hT, hT'⟩ := exists_pushforward_prodSnd (hm := hm) hA D
  obtain ⟨L, x, -, -, hx, hdet⟩ := exists_dualisable_family hA
  let z (l : L) := (colourPullback (prod.fst A D)).obj (x l)
  let o (l : L) := (colourPullback (prod.map (𝟙 A) p)).obj (z l)
  have ho (l : L) : toSkeleton (o l) = pullbackClass (prod.fst A W) (toSkeleton (x l)) := by
    rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
      pullbackClass_pullbackClass, prod.map_fst, Category.comp_id]
  choose x' hx' using hx
  let o' (l : L) := (colourPullback (prod.map (𝟙 A) p)).obj
    ((colourPullback (prod.fst A D)).obj (x' l))
  let _ (l : L) : ExactPairing (o l) (o' l) :=
    let _ := (hx' l).some
    let _ := Functor.Monoidal.mapExactPairing (colourPullback (prod.fst A D)) (x l) (x' l)
    Functor.Monoidal.mapExactPairing (colourPullback (prod.map (𝟙 A) p)) (z l) _
  have hl' : prod.lift (prod.fst A W) (prod.snd A W) = 𝟙 _ :=
    prod.hom_ext (by rw [prod.lift_fst, Category.id_comp]) (by rw [prod.lift_snd, Category.id_comp])
  have hz := detectZero_of_isPerfectArtinStack hA (fun l => ⟨_, hx' l⟩) hdet
    (hl' ▸ isPointwiseEquivalence_id _) ho
  refine isUniversalArrowTo_of_isImageArrow (hm := hm) (p' := prod.map (𝟙 A) p) (o' := o') (e := e)
    adj adj' hθ hz (fun l X => ?_) ⟨a, b, ha, hb, ?_⟩ hu
  · have hκ := (Adjunction.ofIsRightAdjoint (colourPullback p)).isUniversalArrowTo_unit X
    have hκ' := isUniversalArrowTo_colourPullback_push (e := e.symm) w.symm (fun η hη =>
      LanglandsTheory.isKeptUniversal_of_isPullback_right hp hl sq w.symm hη) hκ hinv
    have h := isUniversalArrowTo_whiskerLeft hp' hκ' (z l)
    exact ⟨_, _, _, _, _, (Functor.IsUniversalArrowTo.precomp_iff (β_ _ _).hom _).2 h,
      (IsImageArrow.tensor adj adj' hθ _ fun N => (adj'.homEquiv N (z l)).symm.bijective).precomp
        (β_ _ _), isUniversalArrowTo_whiskerLeft hp hκ (T.obj (z l))⟩
  · simpa only [hinv, MainEquivalence.pullImage] using h

end SatakeTheory.MainEquivalence
