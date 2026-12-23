/-
The two presentations of the modules induced from a category with a group action.
-/
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedMonoidal
import Canon.Published5.InducedModuleTensor
import Canon.Published5.RegularModule

/-!
# Induced modules over the functions on a group

The proof that a category with an action of a finite group is recovered from its
equivariantization uses modules `P.indModule X` over the algebra of functions, built from a system
`P` of idempotents of this algebra.  For the idempotents of the delta functions they are the
induced modules of `Published5.IsRepCentralFunctor.inducedModule`: the underlying objects are the
same, and the identity is an isomorphism of modules, natural in `X` and compatible with the
identification of the regular module and with the tensor products.

## Main results

* `Links5.inducedModuleIso`: the isomorphism of the two functors, the identity in `C`.
* `Links5.regularModuleIso_comp`: it carries one identification of the regular module with the
  module induced from the unit object to the other.
* `Links5.μ_inducedTensorFunctor_comp`: it carries one comparison `Ind X ⊗_A Ind Y ≅ Ind (X ⊗ Y)` to
  the other.
-/

noncomputable section

namespace Links5

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.Gauging
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Published5 (IsRepCentralFunctor inductionShift inductionObj modIsoMk)

universe w v u

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] {T : GroupAction G C}

section Induction

variable [HasFiniteBiproducts C] [∀ g, (T.F g).Additive]

/-- The equivariant structures of the two induced objects are the same. -/
theorem inductionShift_hom (X : C) (g : G) :
    (inductionShift T X g).hom = Equivariant.indHom T X g :=
  Published5.map_biproduct_hom_ext (T.F g) fun g' =>
    (Published5.map_ι_inductionShift T X g g').trans (Equivariant.map_ι_indHom T X g g').symm

/-- The two induced objects of `X` are the same. -/
def inductionObjIso (X : C) : inductionObj T X ≅ Equivariant.ind T X :=
  Equivariant.isoMk (X := inductionObj T X) (Y := Equivariant.ind T X) (Iso.refl _) fun g => by
    change (T.F g).map (𝟙 _) ≫ Equivariant.indHom T X g = (inductionShift T X g).hom ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, inductionShift_hom]

end Induction

variable [Linear k C] {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [DecidableEq G] {P : RegularPoints Φ}
  (hP : ∀ g, P.point g = IsRepCentralFunctor.point e (Pi.single g 1))

include h in
/-- There are idempotents of the algebra of functions at the delta functions. -/
theorem exists_regularPoints :
    ∃ P : RegularPoints Φ, ∀ g, P.point g = IsRepCentralFunctor.point e (Pi.single g 1) :=
  TensorCat.Gauging.exists_regularPoints Φ h.isRepEmbeddingVia

include hP in
/-- The coordinates of the delta functions are the evaluations. -/
theorem copoint_eq_eval (g : G) : P.copoint g = h.eval g := by
  rw [← Category.id_comp (P.copoint g), ← Category.id_comp (h.eval g), ← P.sum_copoint_point]
  simp only [Preadditive.sum_comp, Category.assoc, P.point_copoint]
  refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
  rw [hP, h.point_eval]
  obtain rfl | hg := eq_or_ne x g
  · simp
  · simp [hg]

include h hP in
/-- The half-braidings of the algebra of functions exchange the delta functions with the
objects. -/
theorem isPointFlip : P.IsPointFlip := fun X g => by
  rw [hP]
  exact h.whiskerRight_halfBraiding (Rep.FinDim.regularAlgebraMon k G).X (Pi.single g 1) X

variable [HasFiniteBiproducts C]

include hP in
/-- The functions act in the same way on the two induced objects. -/
theorem smul_eq_indActHom (X : C) : h.smul X = P.indActHom X :=
  biproduct.hom_ext _ _ fun g => by
    rw [h.smul_π, RegularPoints.indActHom, Preadditive.sum_comp, Finset.sum_eq_single g]
    · simp only [Category.assoc, biproduct.ι_π_self, Category.comp_id]
      rw [copoint_eq_eval h hP, MonoidalCategory.tensorHom_def, Category.assoc,
        leftUnitor_naturality]
    · intro x _ hx
      simp only [Category.assoc, biproduct.ι_π_ne _ hx, comp_zero]
    · simp

variable [∀ g, (T.F g).Additive] [MonoidalPreadditive C]

/-- The two functors to the modules over the functions are isomorphic, by the identity of the
underlying objects. -/
def inducedModuleIso : h.inducedModule ≅ P.indModuleFunctor :=
  NatIso.ofComponents
    (fun X => modIsoMk (M := h.inducedModule.obj X) (N := P.indModule X) (inductionObjIso X)
      (Equivariant.hom_ext (by
        change h.smul X ≫ 𝟙 _ = _ ◁ 𝟙 _ ≫ P.indActHom X
        rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          smul_eq_indActHom h hP])))
    fun f => Mod.hom_ext _ _ (Equivariant.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm))

@[simp]
theorem inducedModuleIso_hom_app_val (X : C) :
    ((inducedModuleIso h hP).hom.app X).hom.1 = 𝟙 (⨁ fun g => (T.F g).obj X) :=
  rfl

/-- The two identifications of the regular module with the module induced from the unit object
agree. -/
theorem regularModuleIso_comp :
    h.regularModuleIso ≪≫ (inducedModuleIso h hP).app (𝟙_ C) = P.regularModuleIso :=
  Iso.ext (Mod.hom_ext _ _ (Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    change (h.regularIso.hom ≫ 𝟙 _) ≫ _ = P.unitHom ≫ biproduct.π (Equivariant.indFamily T (𝟙_ C)) g
    rw [Category.comp_id, IsRepCentralFunctor.regularIso, biproduct.lift_π, RegularPoints.unitHom,
      Preadditive.sum_comp, Finset.sum_eq_single g]
    · simp [Equivariant.indPoint, copoint_eq_eval h hP]
    · intro x _ hx
      simp [Equivariant.indPoint, biproduct.ι_π_ne _ hx]
    · simp)))

section Tensor

variable [IsIdempotentComplete (Equivariant T)]

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

/-- The two comparisons of the tensor product over the functions of two induced modules with the
module induced from the tensor product agree. -/
theorem μ_inducedTensorFunctor_comp (X Y : C) :
    Functor.Monoidal.μIso h.inducedTensorFunctor.toFunctor X Y ≪≫
        (inducedModuleIso h hP).app (X ⊗ Y) =
      ((inducedModuleIso h hP).app X ⊗ᵢ (inducedModuleIso h hP).app Y) ≪≫
        RegularPoints.indTensorIso (isPointFlip h hP) Φ.tensorCategory_spec.1 X Y := by
  refine Iso.ext (Mod.hom_ext _ _ (proj_hom_ext Φ.tensorCategory_spec.1 _ _ ?_))
  have h1 : proj Φ (h.inducedModule.obj X) (h.inducedModule.obj Y) ≫
      (μ h.inducedTensorFunctor.toFunctor X Y).hom = Published5.inductionTensor T X Y :=
    h.existsUnique_inducedMonoidal.choose_spec.1 X Y
  have h2 := RegularPoints.proj_indTensorHom (isPointFlip h hP) Φ.tensorCategory_spec.1 X Y
  have h3 := proj_naturality (T := Φ) ((inducedModuleIso h hP).hom.app X)
    ((inducedModuleIso h hP).hom.app Y)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))).symm))
  refine Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => ?_)
  have h4 := (Equivariant.tensorHom_val ((inducedModuleIso h hP).hom.app X).hom
    ((inducedModuleIso h hP).hom.app Y).hom).trans (MonoidalCategory.id_tensorHom_id
      (⨁ Equivariant.indFamily T X) (⨁ Equivariant.indFamily T Y))
  refine ((congrArg (· ≫ _) (Category.comp_id _)).trans
    (Published5.inductionTensor_π T X Y g)).trans (Eq.trans ?_
      (congrArg (· ≫ _) ((congrArg (· ≫ Equivariant.indMulHom T X Y) h4).trans
        (Category.id_comp _))).symm)
  exact (Equivariant.indMulHom_π T X Y g).symm

end Tensor

end Links5

end
