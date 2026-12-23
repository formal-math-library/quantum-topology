import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ColourRightAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Acyclic
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses

/-!
# Sums of crystals without cohomology along an affine space

Pushforward along a map that is a product over slices preserves coproducts, as it does over each
slice.  So the cohomology of crystals along an affine space preserves them, and the crystals without
such cohomology form a localizing subcategory.

## Main results

* `SatakeTheory.Transforms.preservesCoproducts_of_isSliceProduct`
* `SatakeTheory.Transforms.isLocalizing_isAcyclic`
-/

noncomputable section

universe w u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor.Frame
open InfinityCat.Operators (isLeftAdjoint_colourFunctor isEquivalence_underlyingToColours)
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace CategoryTheory

/-- A functor preserves colimits if it does so after functors that jointly reflect isomorphisms. -/
theorem JointlyReflectIsomorphisms.preservesColimitsOfShape {J C D ι : Type*} [Category* J]
    [Category* C] [Category* D] {E : ι → Type*} [∀ i, Category* (E i)] {F : ∀ i, D ⥤ E i}
    (hF : JointlyReflectIsomorphisms F) {R : C ⥤ D} [HasColimitsOfShape J D]
    [∀ i, PreservesColimitsOfShape J (F i)] [∀ i, PreservesColimitsOfShape J (R ⋙ F i)] :
    PreservesColimitsOfShape J R where
  preservesColimit {K} := ⟨fun {c} hc => by
    have h := colimit.isColimit (K ⋙ R)
    refine h.nonempty_isColimit_iff_isIso_desc.2 ((hF.isIso_iff _).2 fun i => ?_)
    have h' := isColimitOfPreserves (F i) h
    let t := (F i).mapCocone (R.mapCocone c)
    have e : (F i).map (h.desc (R.mapCocone c)) = h'.desc t := h'.hom_ext fun j =>
      ((F i).map_comp _ _).symm.trans ((congrArg (F i).map (h.fac _ j)).trans (h'.fac t j).symm)
    exact e ▸ h'.nonempty_isColimit_iff_isIso_desc.1 ⟨isColimitOfPreserves (R ⋙ F i) hc⟩⟩

/-- **The objects that are killed by an exact functor** that preserves coproducts form a localizing
subcategory. -/
theorem Functor.isLocalizing_isZero_obj {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] :
    ObjectProperty.IsLocalizing.{w} fun X => IsZero (F.obj X) :=
  have : ObjectProperty.IsClosedUnderIsomorphisms fun X => IsZero (F.obj X) :=
    ⟨fun e h => h.of_iso (F.mapIso e.symm)⟩
  { exists_zero := ⟨_, isZero_zero C, F.map_isZero (isZero_zero C)⟩
    isStableUnderShiftBy n := ⟨fun _ h =>
      ((shiftFunctor D n).map_isZero h).of_iso ((F.commShiftIso n).app _)⟩
    toIsTriangulatedClosed₂ := .mk' fun _ hT =>
      Pretriangulated.Triangle.isZero₂_of_isZero₁₃ _ (F.map_distinguished _ hT)
    isClosedUnderCoproducts _ := ⟨fun _ ⟨p⟩ => (IsZero.iff_id_eq_zero _).2
      ((isColimitOfPreserves F p.isColimit).hom_ext fun j => (p.prop_diag_obj j).eq_of_src _ _)⟩ }

end CategoryTheory

namespace SatakeTheory.Transforms

section Products

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {G P B : Prestack k} {π : P ⟶ B} {hπ : SSet.leftFibrations (Hom.points π)}
  (hloc : IsSliceProduct G π hπ)
  {Gq : underlyingQCat (qcohMonoidal hq G) ⟶ underlyingQCat (qcohMonoidal hq (point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
    (D := qcohMonoidal hq G) (isSymMonFunctor_pullback hq (toPoint G))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)

/-- Pullbacks of sheaves to the slices under all dg points detect isomorphisms. -/
theorem jointlyReflectIsomorphisms_pointSlice (B : Prestack k) :
    JointlyReflectIsomorphisms fun y : (dgPoints B : SSet.{u + 1}) _⦋0⦌ =>
      pullbackColourMap hq (pointSlice.toBase B y.1.1) where
  isIso f hf := by
    have (Y : Prestack k) : (hoToColours hq Y).IsEquivalence := isEquivalence_underlyingToColours _
    let E := hoToColours hq B
    have : IsIso (E.inv.map f) := isIso_of_forall_pullback hq
      (fun y : (dgPoints B : SSet.{u + 1}) _⦋0⦌ => pointSlice.toBase B y.1.1)
      (fun y => ⟨y, _, pointSlice.dgPointsMap_identityDGPoint B y⟩) _ fun y => by
        have h := (NatIso.isIso_map_iff (Functor.isoWhiskerLeft E.inv (Tori.hoToColoursSquare hq
          (pointSlice.toBase B y.1.1)) ≪≫ (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight E.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _) f).2 (hf y)
        have hr : (hoToColours hq (pointSlice B y.1.1)).ReflectsIsomorphisms := inferInstance
        exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (hoToColours hq (pointSlice B y.1.1)) h hr
    exact isIso_of_reflects_iso f E.inv

include hloc adjq hGq in
/-- **Pushforward along a map that is a product over slices** preserves coproducts. -/
theorem preservesCoproducts_of_isSliceProduct {R : ColoursQCoh hq P ⥤ ColoursQCoh hq B}
    (adj : pullbackColourMap hq π ⊣ R) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) R := by
  obtain ⟨Gπ, adjπ, -⟩ := exists_pushforward_of_isSliceProduct hq hloc adjq hGq
  have hP := hasPointwisePushforward_of_isSliceProduct hq hloc adjq hGq
  have {X Y : Prestack k} (f : X ⟶ Y) := Tori.preservesCoproducts_pullbackColourMap (hq := hq) f J
  have := SatakeTheory.CoarseFunctor.hasCoproductsColours hq B J
  have (y : (dgPoints B : SSet.{u + 1}) _⦋0⦌) : PreservesColimitsOfShape (Discrete J)
      (R ⋙ pullbackColourMap hq (pointSlice.toBase B y.1.1)) := by
    let r := pointSlice.toBase B y.1.1
    obtain ⟨-, G', adj', hG', -⟩ := exists_slicePushforward hq hloc adjq hGq y
    have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq (pointSlice B y.1.1))
      (D := qcohMonoidal hq (strictPullback r π hπ))
      (isSymMonFunctor_pullback hq (strictPullback.fst r π hπ)) adj'
    let R' := (pullbackColourMap hq (strictPullback.fst r π hπ)).rightAdjoint
    let A' : pullbackColourMap hq (strictPullback.fst r π hπ) ⊣ R' :=
      CategoryTheory.Adjunction.ofIsLeftAdjoint _
    have := preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hq (pointSlice B y.1.1))
      (D := qcohMonoidal hq (strictPullback r π hπ))
      (isSymMonFunctor_pullback hq (strictPullback.fst r π hπ)) (isCocomplete_qcoh _) adj' hG' A' J
    obtain ⟨e, he⟩ := exists_colourSquare_isIso_exchangeMap hq hπ hP
      (strictPullback.condition r π hπ).symm (strictPullback.isPullback_dgPointsMap r π hπ).flip
        adjπ adj' adj A'
    let i : pullbackColourMap hq (strictPullback.snd r π hπ) ⋙ R' ≅ R ⋙ pullbackColourMap hq r :=
      (NatIso.ofComponents (fun N => @asIso _ _ _ _ _ (he N)) fun f =>
        Adjunction.exchangeMap_naturality adj A' e.hom f).symm
    exact preservesColimitsOfShape_of_natIso i
  exact (jointlyReflectIsomorphisms_pointSlice hq B).preservesColimitsOfShape

end Products

variable {k : Type u} [Field k] [CharZero k] {n : ℕ} {E W : ClassicalPrestack k}
  {u : E.toBasedCategory ⥤ᵇ (schemePoints (affineSpace k n)).toBasedCategory}
  {w : E.toBasedCategory ⥤ᵇ W.toBasedCategory}

/-- **Crystals without cohomology along an affine space** form a localizing subcategory. -/
theorem isLocalizing_isAcyclic (h : IsProduct u w) :
    ObjectProperty.IsLocalizing.{u} (IsAcyclic w) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, hG⟩ := exists_pushforward_affineSpace hq n
  have := h.isLeftAdjoint_pull
  let R := (Crystals.pull w).rightAdjoint
  let adj : Crystals.pull w ⊣ R := CategoryTheory.Adjunction.ofIsLeftAdjoint _
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) R :=
    preservesCoproducts_of_isSliceProduct hq h.isSliceProduct adjq hG adj J
  rw [show IsAcyclic w = fun M => IsZero (R.obj M) from
    funext fun M => propext (isAcyclic_iff_isZero adj)]
  exact R.isLocalizing_isZero_obj

end SatakeTheory.Transforms

end
