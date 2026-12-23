import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumMorphisms

/-!
# Tensor products with sheaves on one stratum

A morphism of sheaves on the spread prestack `B_{X^J}` that splits over the tuples of distinct
points indexed by the classes of an equivalence relation splits after tensoring with a sheaf that is
supported on its diagonal and zero on the smaller ones.

## Main results

* `SatakeTheory.Tori.isSplitMono_whiskerRight_of_stratum`
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicGeometry
  DerivedGeometry InfinityCat InfinityCat.Operators LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

section Conjugates

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D'] {K : C ⥤ C'}
  {F' : C' ⥤ D'} {F : C ⥤ D} {K' : D ⥤ D'} (κ : K ⋙ F' ≅ F ⋙ K') {x y : C} (f : x ⟶ y)

include κ

/-- A functor splits a morphism if a functor that corresponds to it along equivalences does. -/
theorem isSplitMono_of_conj [K'.Full] [K'.Faithful] [IsSplitMono (F'.map (K.map f))] :
    IsSplitMono (F.map f) := by
  refine ⟨⟨K'.preimage (κ.inv.app y ≫ retraction (F'.map (K.map f)) ≫ κ.hom.app x),
    K'.map_injective ?_⟩⟩
  have h := κ.inv.naturality_assoc f (retraction (F'.map (K.map f)) ≫ κ.hom.app x)
  simp only [Functor.comp_map] at h
  simp [h]

/-- A functor that corresponds to `F` along equivalences splits the morphisms that `F` splits. -/
theorem isSplitMono_conj [IsSplitMono (F.map f)] : IsSplitMono (F'.map (K.map f)) := by
  have h : F'.map (K.map f) = κ.hom.app x ≫ K'.map (F.map f) ≫ κ.inv.app y := by
    simpa using κ.hom.naturality_assoc f (κ.inv.app y)
  rw [h]
  infer_instance

end Conjugates

variable {k : Type u} [Field k] [CharZero k]

/-- Tensor products with a zero sheaf are zero. -/
theorem isZero_tensor_sheafColours {Y : Prestack k} (A : sheafColours Y) {V : sheafColours Y}
    (hV : IsZero V) : IsZero (A ⊗ V) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let : Preadditive (sheafColours Y) := RankOne.preadditiveColours hm Y
  have : MonoidalPreadditive (sheafColours Y) := RankOne.monoidalPreadditiveColours hm Y
  exact (MonoidalCategory.tensorLeft A).map_isZero hV

/-- The restriction of a tensor product is zero if that of its second factor is. -/
theorem isZero_sheafPullback_tensor {Y Z : Prestack k} (f : Y ⟶ Z) (A : sheafColours Z)
    {V M : qcohHo.obj (op Z)} (i : (toSheafColours Z).obj M ≅ A ⊗ (toSheafColours Z).obj V)
    (hV : IsZero ((sheafPullback f).obj V)) : IsZero ((sheafPullback f).obj M) := by
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours _
  have h₀ : IsZero ((LanglandsSpectral.colourPullback f).obj A ⊗
      (LanglandsSpectral.colourPullback f).obj ((toSheafColours Z).obj V)) :=
    isZero_tensor_sheafColours _ (isZero_obj_of_isEquivalence (toSheafColours Y) hV)
  have h₁ : IsZero ((LanglandsSpectral.colourPullback f).obj ((toSheafColours Z).obj M)) :=
    h₀.of_iso ((LanglandsSpectral.colourPullback f).mapIso i ≪≫
      (Functor.Monoidal.μIso (LanglandsSpectral.colourPullback f) _ _).symm)
  exact IsZero.of_full_of_faithful_of_isZero (toSheafColours Y) ((sheafPullback f).obj M) h₁

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {B : Prestack k} {J : Type u} [Fintype J] {r : Setoid J}
  {V : qcohHo.obj (op (spreadPrestack X B J))}

/-- **A morphism that splits over a stratum** splits after tensoring with a sheaf that lives on this
stratum. -/
theorem isSplitMono_whiskerRight_of_stratum
    (hV : AcyclicOver (spreadProj X B J ≫ tuplesToPower X J) (avoidingOn X J r) V)
    (hV' : ∀ s : Setoid J, r < s →
      IsZero ((restrictTo (spreadProj X B J ≫ tuplesToPower X J) (cutOut_constantOn s)).obj V))
    {A W : qcohHo.obj (op (spreadPrestack X B J))} (u : A ⟶ W)
    [IsSplitMono ((sheafPullback (distinctSpreadInclusion X B (Quotient r) ≫
      spreadDiagonal X B (Quotient.mk r : J → Quotient r))).map u)] :
    IsSplitMono ((toSheafColours _).map u ▷ (toSheafColours _).obj V) := by
  let K := toSheafColours (spreadPrestack X B J)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  let t := distinctSpreadInclusion X B (Quotient r) ≫
    spreadDiagonal X B (Quotient.mk r : J → Quotient r)
  let M := fun A : qcohHo.obj (op (spreadPrestack X B J)) => K.objPreimage (K.obj A ⊗ K.obj V)
  let i := fun A : qcohHo.obj (op (spreadPrestack X B J)) =>
    K.objObjPreimageIso (K.obj A ⊗ K.obj V)
  let f : M A ⟶ M W := K.preimage ((i A).hom ≫ K.map u ▷ K.obj V ≫ (i W).inv)
  have hf : K.map f = (i A).hom ≫ K.map u ▷ K.obj V ≫ (i W).inv := K.map_preimage _
  have hM : ∀ A, AcyclicOver (spreadProj X B J ≫ tuplesToPower X J) (avoidingOn X J r) (M A) :=
    fun A => (isZero_sheafPullback_subprestackMap_iff (subprestack.preimage_closed
      (cutOut_constantOn r).deRhamSet_open_closed _) (M A)).1
        (isZero_sheafPullback_tensor _ (K.obj A) (i A)
          ((isZero_sheafPullback_subprestackMap_iff _ V).2 hV))
  have : IsSplitMono ((sheafPullback t).map f) := by
    have : (toSheafColours (distinctSpread X B (Quotient r))).IsEquivalence :=
      isEquivalence_underlyingToColours _
    let κ : K ⋙ LanglandsSpectral.colourPullback t ≅ sheafPullback t ⋙ toSheafColours _ :=
      underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback t)
    have := isSplitMono_conj κ u
    have : IsSplitMono ((LanglandsSpectral.colourPullback t).map (K.map u) ▷
        (LanglandsSpectral.colourPullback t).obj (K.obj V)) :=
      inferInstanceAs (IsSplitMono ((MonoidalCategory.tensorRight _).map _))
    have : IsSplitMono ((LanglandsSpectral.colourPullback t).map (K.map f)) := by
      rw [hf, Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerRight]
      infer_instance
    exact isSplitMono_of_conj κ f
  have : IsSplitMono f := isSplitMono_of_stratum
    (fun s hs => isZero_sheafPullback_tensor _ (K.obj A) (i A) (hV' s hs)) (hM W) (hM A) f
  have h : K.map u ▷ K.obj V = (i A).inv ≫ K.map f ≫ (i W).hom := by simp [hf]
  rw [h]
  infer_instance

end SatakeTheory.Tori

end
