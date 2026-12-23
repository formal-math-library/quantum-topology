/-
The component of a central summand of the unit object of a finite tensor category is a finite
tensor category.
-/
import Canon.Lemmas.TensorCat.Column.CentralSummand
import Canon.Lemmas.TensorCat.Dual.MonadAlgebra
import Canon.TensorCat.TC.Cells
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Central summands of finite tensor categories

Let `U` be a central direct summand of the unit object of a monoidal category `C`. The projection
of `C` to the diagonal component of `U` is left and right adjoint to the inclusion. So if `C` is a
finite linear abelian category, the component is one too, and if `C` is a finite tensor category,
so is the component.

* `TensorCat.CentralSummand.projectAdjunction`, `TensorCat.CentralSummand.adjunctionProject`: the
  two adjunctions;
* `TensorCat.CentralSummand.isFiniteAbelian_component`: the component is a finite linear abelian
  category;
* `TensorCat.CentralSummand.finTensorCat`: the component as a finite tensor category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace TensorCat.CentralSummand

open ComponentCenter

section Adjunction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} {R : Retract U (𝟙_ C)}
  (hR : IsCentral R)

/-- The idempotent of a summand acts as the identity on the objects of its component. -/
theorem act_obj (Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    act R Y.obj = 𝟙 _ :=
  ((componentSubcategory_iff_unitor _).1 Y.property).2

/-- The action of the idempotent of a summand is natural. -/
theorem act_comp {X Y : C} (f : X ⟶ Y) : act R X ≫ f = f ≫ act R Y :=
  rightUnitor_conj_naturality _ f

/-- The projection to the component of a central summand is left adjoint to the inclusion. -/
def projectAdjunction : project hR ⊣ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => proj R X ≫ f.hom
          invFun := fun g => ObjectProperty.homMk (incl R X ≫ g)
          left_inv := fun f => ObjectProperty.hom_ext _ (incl_proj_assoc R X f.hom)
          right_inv := fun g => by
            change proj R X ≫ incl R X ≫ g = g
            rw [proj_incl_assoc, act_comp]
            exact (congrArg (g ≫ ·) (act_obj Y)).trans (Category.comp_id _) }
      homEquiv_naturality_left_symm := fun f g => ObjectProperty.hom_ext _
        (incl_naturality_assoc R f g).symm
      homEquiv_naturality_right := fun _ _ => (Category.assoc _ _ _).symm }

/-- The projection to the component of a central summand is right adjoint to the inclusion. -/
def adjunctionProject : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).ι ⊣ project hR :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => ObjectProperty.homMk (f ≫ proj R Y)
          invFun := fun g => g.hom ≫ incl R Y
          left_inv := fun f => by
            change (f ≫ proj R Y) ≫ incl R Y = f
            rw [Category.assoc, proj_incl, ← act_comp]
            exact (congrArg (· ≫ f) (act_obj X)).trans (Category.id_comp _)
          right_inv := fun g => ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans
            ((congrArg (g.hom ≫ ·) (incl_proj R Y)).trans (Category.comp_id _))) }
      homEquiv_naturality_left_symm := fun _ _ => Category.assoc _ _ _
      homEquiv_naturality_right := fun f g => ObjectProperty.hom_ext _ (by
        change (f ≫ g) ≫ proj R _ = (f ≫ proj R _) ≫ g ▷ U
        rw [Category.assoc, Category.assoc, proj_naturality]) }

end Adjunction

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {U : C} {R : Retract U (𝟙_ C)} (hR : IsCentral R)

/-- The projection to the component of a central summand is additive. -/
instance project_additive : (project hR).Additive :=
  ⟨fun {_ _ f g} => ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight f g)⟩

/-- The projection to the component of a central summand is linear. -/
instance project_linear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    (project hR).Linear k :=
  ⟨fun f a => ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight a f U)⟩

variable (k : Type w) [Field k] [Linear k C] [h : IsFiniteAbelian k C]

include hR in
/-- The component of a central summand of the unit object of a finite linear abelian category is
a finite linear abelian category. -/
theorem isFiniteAbelian_component :
    IsFiniteAbelian k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := by
  let := IsLocallyFinite.toAbelian k C
  let ι := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).ι
  have : PreservesLimits (project hR) := (adjunctionProject hR).rightAdjoint_preservesLimits
  let := abelianOfAdjunction ι (project hR) (asIso (projectAdjunction hR).counit)
    (projectAdjunction hR)
  have := h.enoughProjectives
  obtain ⟨P, hP, hdet⟩ := exists_projective_detecting_isZero h.hasFiniteLength h.finite_simples
  have : ι.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (adjunctionProject hR)
  have : Projective ((project hR).obj P) := (projectAdjunction hR).map_projective P hP
  refine IsFiniteAbelian.of_projective_detecting k (fun X Y => ?_) ((project hR).obj P)
    fun X hX => SemisimpleAbelian.isZero_fullSubcategory _ (hdet _ fun g => ?_)
  · have : Module.Finite k (ι.obj X ⟶ ι.obj Y) := h.finite_hom X.obj Y.obj
    exact Module.Finite.of_injective (ι.mapLinearMap k) ι.map_injective
  · have h1 := (((projectAdjunction hR).homEquiv P X).apply_symm_apply g).symm
    rw [hX (((projectAdjunction hR).homEquiv P X).symm g), Adjunction.homEquiv_unit] at h1
    simpa using h1

end Linear

/-- The component of a central summand of the unit object of a finite tensor category, as a finite
tensor category. -/
def finTensorCat {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {U : C.carrier}
    {R : Retract U (𝟙_ C.carrier)} (hR : IsCentral R) : FinTensorCat.{w, v, u} k :=
  have hrigid : Nonempty (RigidCategory
      (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :=
    C.rigid.elim fun _ => ⟨componentRigidCategory R⟩
  { carrier := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory
    monoidal := componentMonoidalCategory R
    isFiniteAbelian := isFiniteAbelian_component hR k
    tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k _ hrigid
    rigid := hrigid }

end TensorCat.CentralSummand
