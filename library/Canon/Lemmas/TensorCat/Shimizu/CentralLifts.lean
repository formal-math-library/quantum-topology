/-
Functors from a Deligne square into the centre, from their values on pairs of objects.
-/
import Canon.Lemmas.TensorCat.Dual.DeligneSlices
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.Shimizu.CentreExact
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib.CategoryTheory.Whiskering

/-!
# The two lifts of a braided category to its centre

The product of the lift by the braiding and the lift by the reversed braiding is a functor of two
variables to the Drinfeld centre.

* `TensorCat.IsDeligneTensorProduct.exists_postcomp_iso`: right exact bilinear functors factor
  through the Deligne product.
* `TensorCat.isRightExactBilinear_centralLifts`: the product of the two lifts is right exact
  linear in each variable.
* `TensorCat.mugerCenter_of_centralLifts_iso`: if its values at `(X, 𝟙)` and at `(𝟙, X)` are
  isomorphic, then `X` is transparent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

section Universal

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A right exact bilinear functor into an abelian category factors through a Deligne tensor
product by a right exact linear functor. -/
theorem IsDeligneTensorProduct.exists_postcomp_iso {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {F : M ⥤ N ⥤ L}
    (hF : IsRightExactBilinear k F) :
    ∃ G : P ⥤ L, IsRightExactLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight N P L).obj G ≅ F) := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  have := hT.isEquivalence L
  let Φ := postcompBilinear k L T hT.isRightExactBilinear
  exact ⟨(Φ.objPreimage ⟨F, hF⟩).obj, (Φ.objPreimage ⟨F, hF⟩).property,
    ⟨(rightExactBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso ⟨F, hF⟩)⟩⟩

/-- Right exact linear functors out of a Deligne tensor product into an abelian category are
isomorphic when their composites with the universal functor are. -/
theorem IsDeligneTensorProduct.nonempty_iso_of_postcomp_iso {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {G G' : P ⥤ L}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (e : T ⋙ (Functor.whiskeringRight N P L).obj G ≅
      T ⋙ (Functor.whiskeringRight N P L).obj G') : Nonempty (G ≅ G') := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  have := hT.isEquivalence L
  let X : (rightExactLinear k P L).FullSubcategory := ⟨G, hG⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨G', hG'⟩
  let ψ : (postcompBilinear k L T hT.isRightExactBilinear).obj X ≅
      (postcompBilinear k L T hT.isRightExactBilinear).obj X' := ObjectProperty.isoMk _ e
  exact ⟨(rightExactLinear k P L).ι.mapIso
    ((postcompBilinear k L T hT.isRightExactBilinear).preimageIso ψ)⟩

end Universal

section Bilinear

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- A functor into the centre is right exact linear when its composite with the forgetful
functor is. -/
theorem isRightExactLinear_of_comp_forget {D : Type max u v} [Category.{v} D] [Preadditive D]
    [Linear k D] (K : D ⥤ DrinfeldCenter C) [(K ⋙ DrinfeldCenter.forget C).Additive]
    [(K ⋙ DrinfeldCenter.forget C).Linear k]
    [PreservesFiniteColimits (K ⋙ DrinfeldCenter.forget C)] : IsRightExactLinear k K := by
  obtain ⟨⟨a, ha⟩, -, hcol⟩ := DrinfeldCenter.exists_abelian_and_exact_forget C
  have : HasFiniteColimits (DrinfeldCenter C) := Abelian.hasFiniteColimits
  refine ⟨⟨fun {X Y f g} => (DrinfeldCenter.forget C).map_injective ?_⟩,
    ⟨fun {X Y} f r => (DrinfeldCenter.forget C).map_injective ?_⟩, ⟨fun J _ _ => ?_⟩⟩
  · exact (K ⋙ DrinfeldCenter.forget C).map_add
  · exact (K ⋙ DrinfeldCenter.forget C).map_smul r f
  · have : ReflectsColimitsOfShape J (DrinfeldCenter.forget C) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves K (DrinfeldCenter.forget C)

end Bilinear

section Lifts

variable {k : Type w} [Field k] {C : Type (v + 1)} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

/-- The product of the two lifts is right exact linear in each variable. -/
theorem isRightExactBilinear_centralLifts :
    IsRightExactBilinear k (DrinfeldCenter.ofBraided C ⋙ curriedTensor (DrinfeldCenter C) ⋙
      (Functor.whiskeringLeft C (DrinfeldCenter C) (DrinfeldCenter C)).obj
        (DrinfeldCenter.ofReverseBraided C)) := by
  have h := isRightExactBilinear_curriedTensor_of_rigid k C ⟨inferInstance⟩
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · let e : (DrinfeldCenter.ofBraided C ⋙ curriedTensor (DrinfeldCenter C) ⋙
        (Functor.whiskeringLeft C (DrinfeldCenter C) (DrinfeldCenter C)).obj
          (DrinfeldCenter.ofReverseBraided C)).obj X ⋙ DrinfeldCenter.forget C ≅
        (curriedTensor C).obj X :=
      NatIso.ofComponents (fun Y => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
    obtain ⟨_, _, _⟩ := (h.1 X).of_iso e.symm
    exact isRightExactLinear_of_comp_forget _
  · let e : (DrinfeldCenter.ofBraided C ⋙ curriedTensor (DrinfeldCenter C) ⋙
        (Functor.whiskeringLeft C (DrinfeldCenter C) (DrinfeldCenter C)).obj
          (DrinfeldCenter.ofReverseBraided C)).flip.obj Y ⋙ DrinfeldCenter.forget C ≅
        (curriedTensor C).flip.obj Y :=
      NatIso.ofComponents (fun X => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
    obtain ⟨_, _, _⟩ := (h.2 Y).of_iso e.symm
    exact isRightExactLinear_of_comp_forget _

end Lifts

section Transparent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An isomorphism between the products of the lifts at `(X, 𝟙)` and at `(𝟙, X)` is one between
the two lifts of `X`, so `X` is transparent. -/
theorem mugerCenter_of_centralLifts_iso {X : C}
    (z : (DrinfeldCenter.ofBraided C).obj X ⊗ (DrinfeldCenter.ofReverseBraided C).obj (𝟙_ C) ≅
      (DrinfeldCenter.ofBraided C).obj (𝟙_ C) ⊗ (DrinfeldCenter.ofReverseBraided C).obj X) :
    mugerCenter C X := by
  let e : (DrinfeldCenter.ofBraided C).obj X ≅ (DrinfeldCenter.ofReverseBraided C).obj X :=
    (ρ_ _).symm ≪≫
      whiskerLeftIso _ (Functor.Monoidal.εIso (DrinfeldCenter.ofReverseBraided C)) ≪≫ z ≪≫
      whiskerRightIso (Functor.Monoidal.εIso (DrinfeldCenter.ofBraided C)).symm _ ≪≫ λ_ _
  intro U _
  let f : X ≅ X := (DrinfeldCenter.forget C).mapIso e
  have hc : f.hom ▷ U ≫ (β_ U X).inv = (β_ X U).hom ≫ U ◁ f.hom :=
    DrinfeldCenter.halfBraiding_comm e.hom U
  rw [← BraidedCategory.braiding_naturality_left, cancel_epi] at hc
  unfold Centralize
  rw [← hc, Iso.inv_hom_id]

end Transparent

end TensorCat
