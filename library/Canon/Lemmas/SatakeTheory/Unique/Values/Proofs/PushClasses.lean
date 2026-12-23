import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourSquare
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.Unique.AdjointEquivalences

/-!
# Direct images of classes of sheaves along affine monomorphisms

Let `p : U ⟶ B` be an affine monomorphism of prestacks, as the inclusion of an affine open of a
curve.  The direct image of sheaves along a base change of `p` is fully faithful, and by base change
and the projection formula it takes the product of a sheaf pulled back from `U` with a restricted
sheaf to the product of the pulled back direct image with that sheaf.

## Main results

* `SatakeTheory.sheafClass_rightAdjoint`: the right adjoint of pullback on monoidal homotopy
  categories is the direct image.
* `SatakeTheory.exists_pushClass`: direct images along base changes of an affine monomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {U B Y Z : Prestack k}

/-- The class of a direct image, through monoidal homotopy categories. -/
theorem sheafClass_rightAdjoint {j : Y ⟶ Z} {R : qcohHo.obj (op Y) ⥤ qcohHo.obj (op Z)}
    (adj : sheafPullback j ⊣ R) {Γ : sheafColours Y ⥤ sheafColours Z} (adj' : colourPullback j ⊣ Γ)
    {N : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {A : sheafColours Y} (h : sheafClass N = toSkeleton A) :
    sheafClass (R.obj (hoObj N)).as.as = toSkeleton (Γ.obj A) := by
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  have : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Z)
  obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(rightAdjointIso adj adj'
    (A := toSheafColours Z) (B := toSheafColours Y)
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback j))).app (hoObj N) ≪≫
      Γ.mapIso e⟩

/-- The direct image of sheaves along an affine monomorphism is fully faithful. -/
theorem exists_fullyFaithful_rightAdjoint (j : Y ⟶ Z) (hj : leftFibrations (Hom.points j))
    (ha : IsAffineMorphism (Hom.points j)) (hm : Mono (Hom.points j)) :
    ∃ (R : qcohHo.obj (op Y) ⥤ qcohHo.obj (op Z)) (_ : sheafPullback j ⊣ R),
      R.Full ∧ R.Faithful := by
  obtain ⟨G, adj, hinv, -⟩ := exists_affinePushforward j (leftFibrations_dgPointsMap j hj)
    (isAffineMorphism_dgPointsMap j hj (isEquivalence_toAnimated k) ha)
    (isStableCategory_qcoh Z).quasicategory (isStableCategory_qcoh Y).quasicategory
  obtain ⟨ff⟩ := adj.isInvertibleTransformation_counit_iff_fullyFaithful.1
    (hinv (MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
      (isPullback_dgPointsMap j) ((MorphismProperty.monomorphisms.iff _).2 hm)))
  exact ⟨(hoFunctor.map G.hom).toFunctor, adj.homotopyCategoryAdjunction, ff.full, ff.faithful⟩

/-- **Direct images of classes along an affine monomorphism**, with base change and the projection
formula. -/
theorem exists_pushClass (p : U ⟶ B) (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) (hm : Mono (Hom.points p)) :
    ∃ push : SheafClasses U → SheafClasses B, (∀ c, pullbackClass p (push c) = c) ∧
      ∀ {Y Z : Prestack k} (f : Z ⟶ B) {a : Y ⟶ U} {j : Y ⟶ Z}, a ≫ p = j ≫ f →
        IsPullback (Hom.points a) (Hom.points j) (Hom.points p) (Hom.points f) →
          ∃ (R : qcohHo.obj (op Y) ⥤ qcohHo.obj (op Z)) (_ : sheafPullback j ⊣ R), R.Full ∧
            R.Faithful ∧ ∀ c M N,
              sheafClass N = pullbackClass a c * pullbackClass j (sheafClass M) →
                sheafClass (R.obj (hoObj N)).as.as = pullbackClass f (push c) * sheafClass M := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨ΓP, adjP, -⟩ := RankOne.DerivedGeometry.Prestack.exists_affineProjection hq p hp ha
  let push : SheafClasses U → SheafClasses B := fun c => toSkeleton (ΓP.obj (Quotient.out c))
  have hpush (A : sheafColours U) : push (toSkeleton A) = toSkeleton (ΓP.obj A) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      ⟨ΓP.mapIso (CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (Quotient.out_eq _)).some⟩
  have key {Y Z : Prestack k} (f : Z ⟶ B) {a : Y ⟶ U} {j : Y ⟶ Z} (w : a ≫ p = j ≫ f)
      (hsq : IsPullback (Hom.points a) (Hom.points j) (Hom.points p) (Hom.points f)) :
      ∃ (R : qcohHo.obj (op Y) ⥤ qcohHo.obj (op Z)) (_ : sheafPullback j ⊣ R), R.Full ∧
        R.Faithful ∧ ∀ c M N, sheafClass N = pullbackClass a c * pullbackClass j (sheafClass M) →
          sheafClass (R.obj (hoObj N)).as.as = pullbackClass f (push c) * sheafClass M := by
    have hj : leftFibrations (Hom.points j) :=
      MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp
    have := animatedAlgebras.quasicategory k
    have := pointSlice.quasicategory_base B
    have hja : IsAffineMorphism (Hom.points j) :=
      ha.of_isPullback_over hp B.property (by rw [Hom.points_proj f]; exact Z.property) hsq
    obtain ⟨R, adj, hR, hR'⟩ := exists_fullyFaithful_rightAdjoint j hj hja
      (MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1}) hsq
        ((MorphismProperty.monomorphisms.iff _).2 hm))
    obtain ⟨Γ, adjΓ, hΓ⟩ := RankOne.DerivedGeometry.Prestack.exists_affineProjection hq j hj hja
    obtain ⟨e, -, -, he⟩ :=
      RankOne.LanglandsSpectral.RankOne.exists_baseChangeSquare hq p hp ha f w hsq
    refine ⟨R, adj, hR, hR', fun c M N h => ?_⟩
    obtain ⟨C, rfl⟩ : ∃ C : sheafColours U, toSkeleton C = c := Quotient.exists_rep c
    let M' : sheafColours Z := (toSheafColours Z).obj (hoObj M)
    have := hΓ M' ((colourPullback a).obj C)
    have := he adjP adjΓ C
    refine (sheafClass_rightAdjoint adj adjΓ
      (A := (colourPullback j).obj M' ⊗ (colourPullback a).obj C) ?_).trans ?_
    · rw [h, Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback,
        Tori.toSkeleton_colourPullback, mul_comm]
    have i : Γ.obj ((colourPullback j).obj M' ⊗ (colourPullback a).obj C) ≅
        M' ⊗ (colourPullback f).obj (ΓP.obj C) :=
      (asIso (adjΓ.projectionMap M' ((colourPullback a).obj C))).symm ≪≫
        whiskerLeftIso M' (asIso (adjP.exchangeMap adjΓ e.hom C)).symm
    rw [CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩, Skeleton.toSkeleton_tensorObj,
      Tori.toSkeleton_colourPullback, hpush, mul_comm]
  refine ⟨push, fun c => ?_, key⟩
  have hid (c : SheafClasses B) : pullbackClass (𝟙 B) c = c := by
    obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
    rw [pullbackClass_sheafClass, underlyingPullback_id]
    rfl
  obtain ⟨N, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (1 : SheafClasses B)
  obtain ⟨R, adj, hR, hR', h⟩ := key (𝟙 B) (a := 𝟙 U) (j := p)
    ((Category.id_comp p).trans (Category.comp_id p).symm) (IsPullback.id_horiz (Hom.points p))
  have hN := h (sheafClass N) M N (by
    rw [hM, map_one, mul_one, pullbackClass_sheafClass, underlyingPullback_id]
    rfl)
  rw [hM, mul_one, hid] at hN
  have hc : IsIso adj.counit := inferInstance
  exact (congrArg (pullbackClass p) hN.symm).trans ((pullbackClass_sheafClass p _).trans
    (sheafClass_eq_iff.2 ⟨(asIso adj.counit).app (hoObj N)⟩))

end SatakeTheory

end
