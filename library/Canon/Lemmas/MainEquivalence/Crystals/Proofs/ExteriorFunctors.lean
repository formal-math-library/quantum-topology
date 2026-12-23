import Canon.Lemmas.InfinityCat.Proofs.PairAdjunction
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ExteriorCrystals
import Canon.Lemmas.MainEquivalence.Crystals.TwoVariableShifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies

/-!
# Exterior products of sheaves as a functor of two variables

The exterior product of sheaves on two prestacks is the tensor product of their inverse images. It
is triangulated in each variable, linear, preserves coproducts and is compatible with translates,
naturally in the other variable.

## Main definition

* `SatakeTheory.CoarseFunctor.exteriorFunctor`: the functor of two variables.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_exteriorFunctor_iso`: the tensor product.
* `SatakeTheory.CoarseFunctor.exists_isTriangulated_exteriorFunctor`: triangles.
* `SatakeTheory.CoarseFunctor.nonempty_exteriorFunctor_shift_iso`: translates.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne
open LanglandsSpectral (colourPullback sheafColours sheafTensor toSheafColours)

namespace SatakeTheory.CoarseFunctor

/-- Fix the second argument of a functor of pairs that is given by tensor products. -/
def tensorFlipIso {𝒜 ℬ 𝒞 𝒜' ℬ' 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒜']
    [Category* ℬ'] [Category* 𝒟] [MonoidalCategory 𝒟] {F : 𝒜 ⥤ ℬ ⥤ 𝒞} {W : 𝒞 ⥤ 𝒟} {P : 𝒜 ⥤ 𝒜'}
    {Q : ℬ ⥤ ℬ'} {p : 𝒜' ⥤ 𝒟} {q : ℬ' ⥤ 𝒟}
    (j : Functor.uncurry.obj F ⋙ W ≅ P.prod Q ⋙ p.prod q ⋙ tensor 𝒟) (N : ℬ) :
    F.flip.obj N ⋙ W ≅ P ⋙ p ⋙ MonoidalCategory.tensorRight (q.obj (Q.obj N)) :=
  NatIso.ofComponents (fun M => j.app (M, N)) fun {M M'} f => by
    have h := j.hom.naturality ((f, 𝟙 N) : (M, N) ⟶ (M', N))
    simpa using h

variable {k : Type u} [Field k] [CharZero k] {W Y Z : Prestack k} (f : W ⟶ Y) (g : W ⟶ Z)

/-- The tensor product of inverse images, as a functor of infinity-categories. -/
def exteriorMap : (QCoh Y : SSet.{u + 1}) ⊗ QCoh Z ⟶ QCoh W :=
  have := quasicategory_qcoh W
  lift (fst _ _ ≫ underlyingPullback f) (snd _ _ ≫ underlyingPullback g) ≫
    (Operators.exists_tensorProduct (sheafTensor W)).choose

theorem preservesColimitsInEachVariable_exteriorMap :
    PreservesColimitsInEachVariable.{u} (exteriorMap f g) := by
  have := quasicategory_qcoh W
  have := quasicategory_dgAlgebra k
  have h := (preservesColimitsInEachVariable_qcoh_of_field
    (isCoCartesianFamily_moduleFamilyProj k) W
      (Operators.exists_tensorProduct (sheafTensor W)).choose_spec).tensorHom_comp_of_quasicategory
        (preservesSmallColimits_underlyingPullback_field f)
          (preservesSmallColimits_underlyingPullback_field g)
  rw [exteriorMap, lift_fst_comp_snd_comp]
  exact h

/-- **Exterior products of sheaves**, as a functor of two variables. -/
def exteriorFunctor : StableHomotopy (isStableCategory_qcoh Y) ⥤
    StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh W) :=
  StableHomotopy.map₂ _ _ _ (exteriorMap f g)

/-- **Exterior products are the tensor products of the inverse images.** -/
theorem nonempty_exteriorFunctor_iso :
    Nonempty (Functor.uncurry.obj (exteriorFunctor f g) ⋙ toSheafColours W ≅
      (toSheafColours Y).prod (toSheafColours Z) ⋙ externalSheaf f g) := by
  have := quasicategory_qcoh W
  obtain ⟨i⟩ := nonempty_hoPair_tensor_iso
    (Operators.exists_tensorProduct (sheafTensor W)).choose_spec
      (underlyingPullback f) (underlyingPullback g)
  have h : Functor.uncurry.obj (exteriorFunctor f g) = _ := Functor.uncurry_obj_curry_obj _
  rw [h]
  exact ⟨i.symm ≪≫ Functor.isoWhiskerRight (NatIso.prod (toSheafColoursIso f) (toSheafColoursIso g))
    (tensor (sheafColours W))⟩

/-- Exterior products in terms of the monoidal categories of sheaves. -/
theorem nonempty_exteriorFunctor_iso_inv :
    Nonempty (Functor.uncurry.obj (exteriorFunctor f g) ≅
      (toSheafColours Y).prod (toSheafColours Z) ⋙ externalSheaf f g ⋙ (toSheafColours W).inv) := by
  obtain ⟨i⟩ := nonempty_exteriorFunctor_iso f g
  exact ⟨Functor.isoWhiskerLeft (Functor.uncurry.obj (exteriorFunctor f g))
    (toSheafColours W).asEquivalence.unitIso ≪≫ Functor.isoWhiskerRight i (toSheafColours W).inv⟩

variable (M : StableHomotopy (isStableCategory_qcoh Y))
  (N : StableHomotopy (isStableCategory_qcoh Z))

/-- Exterior products are triangulated in the second variable. -/
theorem exists_isTriangulated_exteriorFunctor : ∃ _ : ((exteriorFunctor f g).obj M).CommShift ℤ,
    ((exteriorFunctor f g).obj M).IsTriangulated :=
  StableHomotopy.exists_isTriangulated_map₂_obj.{u, u + 1}
    (preservesColimitsInEachVariable_exteriorMap f g) M

/-- Exterior products are triangulated in the first variable. -/
theorem exists_isTriangulated_exteriorFunctor_flip :
    ∃ _ : ((exteriorFunctor f g).flip.obj N).CommShift ℤ,
      ((exteriorFunctor f g).flip.obj N).IsTriangulated :=
  StableHomotopy.exists_isTriangulated_map₂_flip_obj.{u, u + 1}
    (preservesColimitsInEachVariable_exteriorMap f g) N

/-- Exterior products preserve coproducts in the second variable. -/
instance (J : Type u) : PreservesColimitsOfShape (Discrete J) ((exteriorFunctor f g).obj M) := by
  obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  exact StableHomotopy.map₂_obj (hA := isStableCategory_qcoh Y) (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh W) (exteriorMap f g) a ▸
      FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh Z)
        ((preservesColimitsInEachVariable_exteriorMap f g).2 a) J

/-- **Exterior products with translates** are translates, naturally in the first variable. -/
theorem nonempty_exteriorFunctor_shift_iso (n : ℤ) :
    Nonempty ((exteriorFunctor f g).flip.obj (N⟦n⟧) ≅
      (exteriorFunctor f g).flip.obj N ⋙ shiftFunctor _ n) :=
  StableHomotopy.nonempty_map₂_shift_iso.{u}
    (preservesColimitsInEachVariable_exteriorMap f g).2 N n

instance : ((exteriorFunctor f g).flip.obj N).Additive := by
  obtain ⟨_, _⟩ := exists_isTriangulated_exteriorFunctor_flip f g N
  infer_instance

attribute [local instance] preadditiveColours monoidalPreadditiveColours linearColours
  monoidalLinearColours

/-- **Exterior products are linear** in the first variable. -/
instance : ((exteriorFunctor f g).flip.obj N).Linear k := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have := linear_pullbackColourMap hm f
  obtain ⟨e⟩ := nonempty_exteriorFunctor_iso f g
  exact linear_of_comp_iso (G := toColours hm W) (H := toColours hm Y ⋙ pullbackColourMap hm f ⋙
    MonoidalCategory.tensorRight ((pullbackColourMap hm g).obj ((toColours hm Z).obj N)))
      (tensorFlipIso e N)

end SatakeTheory.CoarseFunctor

end
