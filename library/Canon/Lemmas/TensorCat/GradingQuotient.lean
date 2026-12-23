/-
Gradings of full subcategories and of quotients by tensor ideals.
-/
import Canon.TensorCat.Graded
import Canon.TensorCat.QuotientMonoidal
import Canon.Lemmas.TensorCat.GradedProjection
import Canon.Lemmas.TensorCat.Grading
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Gradings of subcategories and quotients

A grading of a monoidal preadditive category `C` by a group `G` induces gradings of the
categories built from `C` in two ways.

* `TensorCat.Grading.fullSubcategory`: the grading of a full monoidal subcategory that is closed
  under retracts; the homogeneous objects are those that are homogeneous in `C`.
* `TensorCat.Grading.quotient`: the grading of the quotient of `C` by a tensor ideal; an object
  is homogeneous of degree `g` when the projection onto its part of degree `g` becomes the
  identity in the quotient, that is when its parts of the other degrees become zero objects.
-/

namespace TensorCat

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' w v u

section FullSubcategory

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- A morphism of a full subcategory is a finite sum when its underlying morphism is. -/
theorem fullSubcategory_sum_hom {P : ObjectProperty C} {X Y : P.FullSubcategory} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ Y)) : (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum (InducedCategory.homAddEquiv (F := ObjectProperty.FullSubcategory.obj)) f s

/-- The grading induced on a full monoidal subcategory that is closed under retracts: an object
of the subcategory is homogeneous of degree `g` when it is so in the ambient category. The
homogeneous summands of an object of the subcategory are retracts of it, so they belong to the
subcategory. -/
def fullSubcategory (γ : Grading G C) (P : ObjectProperty C) [P.IsMonoidal]
    [P.IsStableUnderRetracts] : Grading G P.FullSubcategory :=
  haveI := γ.monoidalPreadditive
  ofTensorAdditive (fun g X => γ.component g X.obj)
  (tensor_mem := fun hX hY => γ.tensor_mem hX hY)
  (eq_zero_of_ne := fun hgh _ _ hX hY f => by
    ext
    exact γ.eq_zero_of_ne hgh hX hY f.hom)
  (exists_decomposition := fun X => by
    obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X.obj
    have hP : ∀ i, P (Y i) := fun i =>
      P.prop_of_retract ⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩ X.property
    have hpt : P b.pt := P.prop_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ X.property
    let b' : Bicone fun i => (⟨Y i, hP i⟩ : P.FullSubcategory) :=
      { pt := ⟨b.pt, hpt⟩
        π := fun i => ObjectProperty.homMk (b.π i)
        ι := fun i => ObjectProperty.homMk (b.ι i)
        ι_π := fun i j => by
          ext
          by_cases hij : i = j
          · subst hij
            simp
          · simp [hij, bicone_ι_π_ne b hij] }
    refine ⟨n, g, fun i => ⟨Y i, hP i⟩, b', hY, ⟨isBilimitOfTotal b' ?_⟩,
      ⟨P.isoMk e⟩⟩
    ext
    rw [fullSubcategory_sum_hom]
    exact IsBilimit.total hb)
  (biproduct_mem := fun g _ _ b hb hY =>
    γ.biproduct_mem g (P.ι.mapBicone b) (isBilimitOfPreserves P.ι hb) hY)

@[simp]
theorem fullSubcategory_component (γ : Grading G C) (P : ObjectProperty C) [P.IsMonoidal]
    [P.IsStableUnderRetracts] (g : G) (X : P.FullSubcategory) :
    (γ.fullSubcategory P).component g X ↔ γ.component g X.obj :=
  Iff.rfl

end FullSubcategory

section Quotient

variable {k : Type w'} [Field k] {G : Type w} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- In the quotient by a tensor ideal, the images of the projections onto the parts of degree
`g` are natural with respect to all morphisms of the quotient. -/
theorem quotient_proj_naturality (γ : Grading G C) (I : TensorIdeal k C) (g : G) {X Y : C}
    (f : I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y) :
    I.quotientFunctor.map (γ.proj g X) ≫ f = f ≫ I.quotientFunctor.map (γ.proj g Y) := by
  obtain ⟨f', rfl⟩ := I.quotientFunctor_map_surjective X Y f
  rw [← Functor.map_comp, ← Functor.map_comp, proj_naturality]

/-- The grading induced on the quotient by a tensor ideal: an object is homogeneous of degree
`g` when the projection onto its part of degree `g` becomes the identity in the quotient.
The image of a homogeneous object of degree `g` is homogeneous of degree `g`, and so is every
object whose parts of the other degrees become zero in the quotient. -/
def quotient (γ : Grading G C) (I : TensorIdeal k C) : Grading G I.Quotient :=
  haveI : MonoidalPreadditive I.Quotient := TensorIdeal.Quotient.monoidalPreadditiveB I
  ofTensorAdditive (fun g X => I.quotientFunctor.map (γ.proj g X.as) = 𝟙 X)
  (tensor_mem := by
    rintro g h ⟨X⟩ ⟨Y⟩ hX hY
    change I.quotientFunctor.map (γ.proj g X) = 𝟙 (I.quotientFunctor.obj X) at hX
    change I.quotientFunctor.map (γ.proj h Y) = 𝟙 (I.quotientFunctor.obj Y) at hY
    change I.quotientFunctor.map (γ.proj (g * h) (X ⊗ Y)) = 𝟙 (I.quotientFunctor.obj (X ⊗ Y))
    have h1 := congrArg I.quotientFunctor.map (tensorHom_proj_comp_proj γ g h (g * h) X Y)
    rw [if_pos rfl, Functor.map_comp, I.quotientFunctor_map_tensorHom, hX, hY] at h1
    have h2 : 𝟙 (I.quotientFunctor.obj X) ⊗ₘ 𝟙 (I.quotientFunctor.obj Y) =
        𝟙 (I.quotientFunctor.obj (X ⊗ Y)) :=
      id_tensorHom_id (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)
    rw [h2] at h1
    exact (Category.id_comp _).symm.trans h1)
  (eq_zero_of_ne := by
    rintro g h hgh ⟨X⟩ ⟨Y⟩ hX hY f
    change I.quotientFunctor.map (γ.proj g X) = 𝟙 (I.quotientFunctor.obj X) at hX
    change I.quotientFunctor.map (γ.proj h Y) = 𝟙 (I.quotientFunctor.obj Y) at hY
    change (I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y) at f
    change f = 0
    have h1 : f = I.quotientFunctor.map (γ.proj g X) ≫ f ≫
        I.quotientFunctor.map (γ.proj h Y) := by
      rw [hX, hY, Category.id_comp, Category.comp_id]
    rw [h1, ← Category.assoc, quotient_proj_naturality γ I g f, Category.assoc,
      ← Functor.map_comp, proj_comp_proj, if_neg hgh, Functor.map_zero, comp_zero])
  (exists_decomposition := by
    rintro ⟨X⟩
    obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
    refine ⟨n, g, fun i => I.quotientFunctor.obj (Y i), I.quotientFunctor.mapBicone b,
      fun i => ?_, ⟨isBilimitOfPreserves I.quotientFunctor hb⟩, ⟨I.quotientFunctor.mapIso e⟩⟩
    change I.quotientFunctor.map (γ.proj (g i) (Y i)) = 𝟙 (I.quotientFunctor.obj (Y i))
    rw [proj_of_mem γ (hY i), if_pos rfl, CategoryTheory.Functor.map_id])
  (biproduct_mem := by
    intro g n Y b hb hY
    obtain ⟨Y', rfl⟩ : ∃ Y' : Fin n → C, Y = fun i => I.quotientFunctor.obj (Y' i) :=
      ⟨fun i => (Y i).as, rfl⟩
    have hY' : ∀ i, I.quotientFunctor.map (γ.proj g (Y' i)) =
        𝟙 (I.quotientFunctor.obj (Y' i)) := hY
    have key : ∀ (P : C) (π : ∀ i, I.quotientFunctor.obj P ⟶ I.quotientFunctor.obj (Y' i))
        (ι : ∀ i, I.quotientFunctor.obj (Y' i) ⟶ I.quotientFunctor.obj P),
        ∑ i, π i ≫ ι i = 𝟙 (I.quotientFunctor.obj P) →
        I.quotientFunctor.map (γ.proj g P) = 𝟙 (I.quotientFunctor.obj P) := by
      intro P π ι htot
      have h1 : I.quotientFunctor.map (γ.proj g P) =
          I.quotientFunctor.map (γ.proj g P) ≫ ∑ i, π i ≫ ι i := by
        rw [htot, Category.comp_id]
      rw [h1, Preadditive.comp_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) htot
      rw [← Category.assoc, quotient_proj_naturality γ I g (π i), hY' i, Category.comp_id]
    exact key b.pt.as b.π b.ι (IsBilimit.total hb))

/-- The image in the quotient of a homogeneous object of degree `g` is homogeneous of degree
`g`. -/
theorem quotient_component_obj (γ : Grading G C) (I : TensorIdeal k C) {g : G} {X : C}
    (hX : γ.component g X) : (γ.quotient I).component g (I.quotientFunctor.obj X) := by
  change I.quotientFunctor.map (γ.proj g X) = 𝟙 (I.quotientFunctor.obj X)
  rw [proj_of_mem γ hX, if_pos rfl, CategoryTheory.Functor.map_id]

end Quotient

end Grading

end TensorCat
