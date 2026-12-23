import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RepresentedDerived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Generated

/-!
# Derived functors that are zero on a class of objects

Let the right derived functor of an additive functor be zero on the objects of a class. Then it is
zero on the complexes with cohomology in this class, so it factors through the localisation at these
complexes.

## Main results

* `WebsterWilliamson.isZero_rightDerivedFunctorPlus_singleFunctor`: a criterion for the derived
  functor to be zero on an object.
* `WebsterWilliamson.isInvertedBy_rightDerivedFunctorPlus`: the localisation.
-/

open CategoryTheory Limits DerivedCategory HomologicalComplex Pretriangulated
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

section Truncation

variable {P : ObjectProperty A} [IsClosedUnderExact P] [P.ContainsZero] {K : Plus A}

/-- The lower truncations of a complex with cohomology in `P` have cohomology in `P`. -/
theorem cohomologyProperty_truncLE (h : cohomologyProperty P K) (d : ℤ) :
    cohomologyProperty P ((Plus.TStructure.t.truncLE d).obj K) := fun j ↦ by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  obtain hj | hj := lt_or_ge d j
  · have : Plus.IsLE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsLE _ _)
    exact P.prop_of_isZero (Plus.isZero_homology_of_isLE _ d j hj)
  · have : Plus.IsGE ((t.truncGT d).obj K) (d + 1) := inferInstanceAs (t.IsGE _ _)
    have hT := Plus.ι.map_distinguished _ (t.triangleLEGT_distinguished d K)
    have h₀ (i : ℤ) (hi : i ≤ d) := P.prop_of_isZero
      (Plus.isZero_homology_of_isGE ((t.truncGT d).obj K) (d + 1) i (by lia))
    exact IsClosedUnderExact.prop_of_exact (HomologySequence.exact₃ _ hT (j - 1) j)
      (HomologySequence.exact₁ _ hT (j - 1) j) (HomologySequence.exact₂ _ hT j) (h (j - 1))
        (h₀ _ (by lia)) (h j) (h₀ j hj)

/-- The upper truncations of a complex with cohomology in `P` have cohomology in `P`. -/
theorem cohomologyProperty_truncGT (h : cohomologyProperty P K) (d : ℤ) :
    cohomologyProperty P ((Plus.TStructure.t.truncGT d).obj K) :=
  (cohomologyProperty P).ext_of_isTriangulatedClosed₃ ((Plus.TStructure.t.triangleLEGT d).obj K)
    (Plus.TStructure.t.triangleLEGT_distinguished d K) (cohomologyProperty_truncLE h d) h

/-- The lowest truncation of a complex with cohomology in `P` is a shift of an object in `P`. -/
theorem exists_truncLE_iso (h : cohomologyProperty P K) {d : ℤ} (hd : K.IsGE d) : ∃ W, P W ∧
    Nonempty ((Plus.TStructure.t.truncLE d).obj K ≅ ((Plus.singleFunctor A 0).obj W)⟦-d⟧) := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  have : Plus.IsLE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsLE _ _)
  have : Plus.IsGE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsGE _ _)
  obtain ⟨W, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (Plus.ι.obj ((t.truncLE d).obj K)) d
  exact ⟨W, P.prop_of_iso ((homologyFunctor _ d).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso _ d).app W) (cohomologyProperty_truncLE h d d),
      ⟨Plus.ι.preimageIso (Y := (Plus.singleFunctor _ d).obj W) e ≪≫
        ((Plus.singleFunctors _).shiftIso (-d) d 0 (by lia)).symm.app W⟩⟩

end Truncation

/-- A transformation from an exact functor to the identity that is zero on an object is zero on this
object in the derived category. -/
theorem mapDerivedPlus_app_singleFunctor_eq_zero {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] {τ : T ⟶ 𝟭 A} {W : A} (hW : τ.app W = 0) :
    (NatTrans.mapDerivedPlus τ).app ((Plus.singleFunctor A 0).obj W) = 0 := by
  rw [← cancel_mono ((singlePlusIso (𝟭 A)).hom.app W), mapDerivedPlus_app_comp_singlePlusIso, hW,
    Functor.map_zero, comp_zero, zero_comp]

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] [EnoughInjectives A]
  (G : A ⥤ B) [G.Additive]

/-- A right derived functor preserves complexes in degrees at least `n`. -/
theorem isGE_rightDerivedFunctorPlus {K : Plus A} {n : ℤ} (hK : K.IsGE n) :
    (G.rightDerivedFunctorPlus.obj K).IsGE n := by
  obtain ⟨L, hL, ⟨e⟩⟩ := Plus.exists_injective_nonempty_iso K n
  rw [← Plus.isGE_ι_obj_iff, isGE_iff]
  intro i hi
  let L' := (InjectiveObject.ι A).mapCochainComplexPlus.obj L
  have := isIso_derivedClass_app (G := G) (j := i) (K := L') fun j ↦
    inferInstanceAs (Injective ((InjectiveObject.ι A).obj (L.obj.X j)))
  let e' := asIso ((derivedClass G i).app L') ≪≫
    (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B i).mapIso e
  have h : IsZero (L.obj.X i) := L.obj.isZero_of_isStrictlyGE n i hi
  exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (ShortComplex.exact_of_isZero_X₂
    (((G.mapHomologicalComplex (.up ℤ)).obj L'.obj).sc i)
      (G.map_isZero ((InjectiveObject.ι A).map_isZero h)))) e'.symm

/-- Let `τ` be a transformation from an exact functor to the identity that an additive functor turns
into isomorphisms. The derived functor of this functor is zero on the objects where `τ` is zero. -/
theorem isZero_rightDerivedFunctorPlus_singleFunctor {T : A ⥤ A} [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] {τ : T ⟶ 𝟭 A}
    (hτ : ∀ V, IsIso (G.map (τ.app V))) {W : A} (hW : τ.app W = 0) :
    IsZero (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj W)) := by
  let L := (Plus.modelFunctor A).objPreimage ((Plus.singleFunctor A 0).obj W)
  let I := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj L
  let i : Plus.Qh.obj I ≅ (Plus.singleFunctor A 0).obj W :=
    (Plus.modelFunctor A).objObjPreimageIso _
  let I' := (𝟭 A).mapHomotopyCategoryPlus.obj I
  let t : T.mapHomotopyCategoryPlus.obj I ⟶ I' := (homotopyMap τ).app I
  have h₁ : (NatTrans.mapDerivedPlus τ).app (Plus.Qh.obj I) = 0 := by
    rw [← cancel_mono ((𝟭 A).mapDerivedPlus.map i.hom), ← NatTrans.naturality,
      mapDerivedPlus_app_singleFunctor_eq_zero hW, comp_zero, zero_comp]
  have h₂ : Plus.Qh.map t = 0 := (cancel_epi (T.mapDerivedPlusFactors.hom.app I)).1
    ((mapDerivedPlus_app_Qh τ I).symm.trans (by rw [h₁, zero_comp, comp_zero]))
  have h₃ : IsIso (G.mapHomotopyCategoryPlus.map t) := by
    let u := (G.mapHomologicalComplex (.up ℤ)).map
      ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj.as)
    have (n : ℤ) : IsIso (u.f n) := hτ (I.obj.as.X n)
    have := Hom.isIso_of_components u
    exact (ObjectProperty.isIso_hom_iff _).1
      (inferInstanceAs (IsIso ((HomotopyCategory.quotient B _).map u)))
  have h₄ : IsIso (G.rightDerivedFunctorPlusUnit.app I') :=
    G.isIso_rightDerivedUnit_of_injective fun n ↦ (L.obj.as.X n).property
  have h₅ : G.rightDerivedFunctorPlusUnit.app I' = 0 :=
    (cancel_epi (Plus.Qh.map (G.mapHomotopyCategoryPlus.map t))).1 <|
      (G.rightDerivedFunctorPlusUnit.naturality t).trans <|
        (congr(_ ≫ G.rightDerivedFunctorPlus.map $h₂).trans
          ((congrArg (_ ≫ ·) (Functor.map_zero _ _ _)).trans comp_zero)).trans comp_zero.symm
  exact (IsZero.of_epi_eq_zero _ h₅).of_iso (G.rightDerivedFunctorPlus.mapIso i.symm)

variable {P : ObjectProperty A} [IsClosedUnderExact P] [P.ContainsZero]
  (hP : ∀ W, P W → IsZero (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj W)))

include hP

/-- If the derived functor is zero on the objects in `P`, then it is zero on the complexes with
cohomology in `P`. -/
theorem isZero_rightDerivedFunctorPlus_of_cohomologyProperty {K : Plus A}
    (hK : cohomologyProperty P K) : IsZero (G.rightDerivedFunctorPlus.obj K) := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  let := G.rightDerivedPlusCommShift
  have := G.isTriangulated_rightDerivedFunctorPlus
  have key (n : ℕ) {K : Plus A} (hK : cohomologyProperty P K) {d : ℤ} (hd : K.IsGE d) :
      (G.rightDerivedFunctorPlus.obj K).IsGE (d + n) := by
    induction n generalizing K d with
    | zero => simpa using isGE_rightDerivedFunctorPlus G hd
    | succ n ih =>
      obtain ⟨W, hW, ⟨i⟩⟩ := exists_truncLE_iso hK hd
      have : IsIso (G.rightDerivedFunctorPlus.map ((t.truncGTπ d).app K)) :=
        (Triangle.isZero₁_iff_isIso₂ _ (G.rightDerivedFunctorPlus.map_distinguished _
          (t.triangleLEGT_distinguished d K))).1 (((shiftFunctor _ (-d)).map_isZero
            (hP W hW)).of_iso (G.rightDerivedFunctorPlus.mapIso i ≪≫
              (G.rightDerivedFunctorPlus.commShiftIso (-d)).app _))
      have : Plus.TStructure.t.IsGE (G.rightDerivedFunctorPlus.obj ((t.truncGT d).obj K))
        (d + 1 + n) := ih (cohomologyProperty_truncGT hK d) (t.isGE_truncGT_obj K d (d + 1))
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, ← add_assoc]
      exact Plus.TStructure.t.isGE_of_iso
        (asIso (G.rightDerivedFunctorPlus.map ((t.truncGTπ d).app K))).symm _
  obtain ⟨d, hd⟩ := K.property
  have h (i : ℤ) : IsZero ((Plus.homologyFunctor B i).obj (G.rightDerivedFunctorPlus.obj K)) := by
    have := key (i + 1 - d).toNat hK ((K.isGE_ι_obj_iff d).1 hd)
    exact Plus.isZero_homology_of_isGE _ (d + (i + 1 - d).toNat) i (by lia)
  exact (IsZero.iff_id_eq_zero _).2 (isIsoZeroSelfEquiv _ ((Plus.isIso_iff _).2 fun i ↦
    ⟨0, (h i).eq_of_src _ _, (h i).eq_of_src _ _⟩))

/-- If the derived functor is zero on the objects in `P`, then it factors through the localisation at
the complexes with cohomology in `P`. -/
theorem isInvertedBy_rightDerivedFunctorPlus :
    (cohomologyProperty P).trW.IsInvertedBy G.rightDerivedFunctorPlus := fun _ _ f hf ↦ by
  let := G.rightDerivedPlusCommShift
  have := G.isTriangulated_rightDerivedFunctorPlus
  obtain ⟨_, _, _, hT, hZ⟩ := (ObjectProperty.trW_iff _ f).1 hf
  exact (Triangle.isZero₃_iff_isIso₁ _ (G.rightDerivedFunctorPlus.map_distinguished _ hT)).1
    (isZero_rightDerivedFunctorPlus_of_cohomologyProperty G hP hZ)

end WebsterWilliamson
