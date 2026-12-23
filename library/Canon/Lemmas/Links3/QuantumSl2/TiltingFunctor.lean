/-
The functor from tilting modules of quantum `sl₂` given by matrices to representations.
-/
import Canon.Lemmas.Links3.QuantumSl2.TiltingAction
import Canon.Tilting.QuantumGroupCategory

/-!
# Tilting modules given by matrices as representations

The tilting modules of quantum `sl₂` given by the matrices of the divided powers,
`QuantumSl2.TiltingCat`, are representations of the restricted quantum group, and their morphisms
are the homomorphisms of representations.  Tensor products agree.

## Main definitions

* `Published3.QuantumSl2.action`: the action of the restricted quantum group on a tilting module.
* `Published3.QuantumSl2.toRep`: the fully faithful monoidal functor to representations.
-/

noncomputable section

namespace Published3.QuantumSl2

open QuantumGroup _root_.QuantumSl2 CategoryTheory MonoidalCategory

open scoped Kronecker TensorProduct

universe u

variable {k : Type u} [Field k] [Algebra ℚ k] {q : kˣ}

/-- The action of the restricted quantum group on a tilting module. -/
def action (X : TiltingCat q) : Restricted q →ₐ[k] Module.End k (X.obj.obj.ι → k) :=
  (exists_isLusztigAction X.property).choose

/-- The divided powers act by their matrices. -/
theorem isLusztigAction_action (X : TiltingCat q) : IsLusztigAction X.obj (action X) :=
  (exists_isLusztigAction X.property).choose_spec.1

/-- The action is of type 1. -/
theorem isTypeOne_action (X : TiltingCat q) : RestrictedUq.IsTypeOne (action X) :=
  (exists_isLusztigAction X.property).choose_spec.2.1

variable (q)

/-- The tilting modules given by matrices as representations of the restricted quantum group. -/
def toRep : TiltingCat q ⥤
    (Tilting.quantumGroupCategory.tilting (CartanDatum.typeA 1) q).FullSubcategory where
  obj X := ⟨column X.obj (action X),
    fun _ _ h => h _ (exists_isLusztigAction X.property).choose_spec.2⟩
  map {X Y} f := ObjectProperty.homMk ⟨f.hom.1.1.toLin',
    (isLusztigAction_action X).isRepHom (isLusztigAction_action Y) f.hom⟩
  map_id _ := ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext Matrix.toLin'_one)
  map_comp _ _ := ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (Matrix.toLin'_mul _ _))

/-- Morphisms are determined by their matrices. -/
instance : (toRep q).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext
    (Matrix.toLin'.injective (congrArg (fun f => f.hom.1) h))))

/-- Every homomorphism of representations is a morphism of tilting modules. -/
instance : (toRep q).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := (isLusztigAction_action X).exists_hom (isLusztigAction_action Y) g.hom.2
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext hf)⟩

/-- Sums of matrices are sums of linear maps. -/
instance : (toRep q).Additive where
  map_add := ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (map_add Matrix.toLin' _ _))

/-- Multiples of matrices are multiples of linear maps. -/
instance : (toRep q).Linear k where
  map_smul _ _ := ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (map_smul Matrix.toLin' _ _))

/-- The unit as a representation. -/
def unitIso : 𝟙_ _ ≅ (toRep q).obj (𝟙_ (TiltingCat q)) :=
  ObjectProperty.isoMk _ (Hopf.FDRep.isoOfLinearEquiv (M := Hopf.FDRep.trivial k (Restricted q))
    (N := column _ (action (𝟙_ (TiltingCat q)))) (LinearEquiv.funUnique Unit k k).symm
      (isLusztigAction_unit.unique (isLusztigAction_action (𝟙_ (TiltingCat q))) ▸
        IsLusztigAction.isRepHom_conj _))

variable {q}

/-- The tensor product of tilting modules as a representation. -/
def tensorIso (X Y : TiltingCat q) : (toRep q).obj X ⊗ (toRep q).obj Y ≅ (toRep q).obj (X ⊗ Y) :=
  ObjectProperty.isoMk _ (Hopf.FDRep.isoOfLinearEquiv
    (M := Hopf.FDRep.tensor (column X.obj (action X)) (column Y.obj (action Y)))
    (N := column _ (action (X ⊗ Y))) (tensorEquivFun X.obj.obj Y.obj.obj)
      (((isLusztigAction_action X).tensor (isLusztigAction_action Y) Y.property.isGenuine
        (X ⊗ Y).property.isGenuine).unique (isLusztigAction_action (X ⊗ Y)) ▸
          IsLusztigAction.isRepHom_conj _))

variable (q)

/-- The tensor products of tilting modules are those of representations. -/
instance : (toRep q).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso q
      μIso := tensorIso
      μIso_hom_natural_left := fun {X Y} f Z => by
        refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext ?_)
        have h := tensorEquivFun_comp_map X.obj.obj Y.obj.obj Z.obj.obj Z.obj.obj f.hom.1.1 1
        rwa [Matrix.toLin'_one] at h
      μIso_hom_natural_right := fun {X Y} Z f => by
        refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext ?_)
        have h := tensorEquivFun_comp_map Z.obj.obj Z.obj.obj X.obj.obj Y.obj.obj 1 f.hom.1.1
        rwa [Matrix.toLin'_one] at h
      associativity := fun X Y Z => by
        refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (TensorProduct.ext_threefold
          fun u v w => ?_))
        have h (t : ((X.obj.obj.ι × Y.obj.obj.ι) × Z.obj.obj.ι) → k) :
            ((1 : Matrix (X.obj.obj.ι × Y.obj.obj.ι × Z.obj.obj.ι) _ k).submatrix id
              (Equiv.prodAssoc X.obj.obj.ι Y.obj.obj.ι Z.obj.obj.ι)).toLin' t =
              t ∘ (Equiv.prodAssoc _ _ _).symm := by
          rw [Matrix.toLin'_apply, Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec]
          rfl
        refine (h _).trans (funext fun p => ?_)
        refine (tensorEquivFun_tmul (X.obj.obj ⊗ Y.obj.obj) Z.obj.obj _ w _).trans (Eq.trans ?_
          (tensorEquivFun_tmul X.obj.obj (Y.obj.obj ⊗ Z.obj.obj) u _ p).symm)
        exact (congrArg (· * w _) (tensorEquivFun_tmul X.obj.obj Y.obj.obj u v _)).trans
          ((mul_assoc _ _ _).trans (congrArg (u _ * ·)
            (tensorEquivFun_tmul Y.obj.obj Z.obj.obj v w _).symm))
      left_unitality := fun X => by
        refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (TensorProduct.ext' fun c v => ?_))
        have h (t : Unit × X.obj.obj.ι → k) : ((1 : Matrix X.obj.obj.ι _ k).submatrix id
            (Equiv.punitProd X.obj.obj.ι)).toLin' t = t ∘ (Equiv.punitProd _).symm := by
          rw [Matrix.toLin'_apply, Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec]
          rfl
        exact Eq.trans (funext fun i : X.obj.obj.ι => (tensorEquivFun_tmul (𝟙_ (WeightModuleB q))
          X.obj.obj (fun _ => c) v ((), i)).symm) (h _).symm
      right_unitality := fun X => by
        refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (TensorProduct.ext' fun v c => ?_))
        have h (t : X.obj.obj.ι × Unit → k) : ((1 : Matrix X.obj.obj.ι _ k).submatrix id
            (Equiv.prodPUnit X.obj.obj.ι)).toLin' t = t ∘ (Equiv.prodPUnit _).symm := by
          rw [Matrix.toLin'_apply, Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec]
          rfl
        exact Eq.trans (funext fun i : X.obj.obj.ι => (mul_comm (c : k) (v i)).trans
          (tensorEquivFun_tmul X.obj.obj (𝟙_ (WeightModuleB q)) v (fun _ => c) (i, ())).symm)
            (h _).symm }

end Published3.QuantumSl2
