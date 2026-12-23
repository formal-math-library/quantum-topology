/-
Restriction of bimodules to another algebra is a lax monoidal functor.
-/
import Canon.Subfactor.BimodCat

/-!
# Restriction of bimodules along a homomorphism of algebras

Along a homomorphism `φ : A → B` of algebras, a `B`-`B`-bimodule becomes an `A`-`A`-bimodule. This
functor is lax monoidal: the class of `x ⊗ y` in the tensor product over `A` goes to the class of
`x ⊗ y` in the tensor product over `B`, and the unit is `φ`.

## Main definitions

* `Links5.restrictBoth φ`: the functor.
-/

namespace Links5

open CategoryTheory MonoidalCategory MulOpposite Subfactor
open scoped TensorProduct ModuleCat.Algebra

universe w u

variable {k : Type w} [CommRing k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  (φ : A →ₐ[k] B)

namespace restrictBoth

/-- The identification of a bimodule with its restriction. -/
def res (X : ModuleCat.{u} (B ⊗[k] Bᵐᵒᵖ)) : X ≃+ (restrictBimod φ φ).obj X :=
  AddEquiv.refl X

variable {φ} {X Y Z : ModuleCat.{u} (B ⊗[k] Bᵐᵒᵖ)}

theorem smul_res (a b : A) (x : X) :
    (a ⊗ₜ[k] op b) • res φ X x = res φ X ((φ a ⊗ₜ[k] op (φ b)) • x) :=
  rfl

theorem map_res (f : X ⟶ Y) (x : X) :
    ((restrictBimod φ φ).map f).hom (res φ X x) = res φ Y (f.hom x) :=
  rfl

theorem left_smul_res (a : A) (x : X) :
    (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • res φ X x = res φ X ((φ a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) := by
  rw [← op_one, smul_res, map_one, op_one]

theorem right_smul_res (b : A) (x : X) :
    ((1 : A) ⊗ₜ[k] op b) • res φ X x = res φ X (((1 : B) ⊗ₜ[k] op (φ b)) • x) := by
  rw [smul_res, map_one]

theorem base_smul_res (r : k) (x : X) : r • res φ X x = res φ X (r • x) := by
  rw [bimodTensor.base_smul_def, bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.algebraMap_apply, left_smul_res, AlgHom.commutes]

variable (φ)

section

variable (X Y)

/-- The biadditive map `(x, y) ↦ x ⊗ y` from the restrictions of two bimodules to the restriction of
their tensor product over `B`. -/
noncomputable def tmulHom : (restrictBimod φ φ).obj X →+ (restrictBimod φ φ).obj Y →+
    (restrictBimod φ φ).obj (bimodTensor X Y) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y =>
      res φ (bimodTensor X Y) (bimodTensor.tmul ((res φ X).symm x) ((res φ Y).symm y)))
        fun y y' => by rw [map_add, bimodTensor.tmul_add, map_add])
    fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, bimodTensor.add_tmul]

theorem tmulHom_apply (x : X) (y : Y) : tmulHom φ X Y (res φ X x) (res φ Y y) =
    res φ (bimodTensor X Y) (bimodTensor.tmul x y) :=
  rfl

/-- The additive map `x ⊗ y ↦ x ⊗ y` from the tensor product over `A` to the tensor product over
`B`. -/
noncomputable def μAdd : bimodTensor ((restrictBimod φ φ).obj X) ((restrictBimod φ φ).obj Y) →+
    (restrictBimod φ φ).obj (bimodTensor X Y) :=
  bimodTensor.liftAddHom (tmulHom φ X Y)
    (fun r x y => by
      obtain ⟨x, rfl⟩ := (res φ X).surjective x
      obtain ⟨y, rfl⟩ := (res φ Y).surjective y
      rw [base_smul_res, base_smul_res, tmulHom_apply, tmulHom_apply, ← bimodTensor.base_smul_tmul,
        bimodTensor.tmul_base_smul])
    fun x b y => by
      obtain ⟨x, rfl⟩ := (res φ X).surjective x
      obtain ⟨y, rfl⟩ := (res φ Y).surjective y
      rw [left_smul_res, right_smul_res, tmulHom_apply, tmulHom_apply, bimodTensor.tmul_balanced]

variable {X Y} in
theorem μAdd_tmul (x : X) (y : Y) : μAdd φ X Y (bimodTensor.tmul (res φ X x) (res φ Y y)) =
    res φ (bimodTensor X Y) (bimodTensor.tmul x y) :=
  bimodTensor.liftAddHom_tmul _ _ _ _ _

theorem μAdd_smul (a b : A) (t : bimodTensor ((restrictBimod φ φ).obj X)
    ((restrictBimod φ φ).obj Y)) : μAdd φ X Y ((a ⊗ₜ[k] op b) • t) =
      (a ⊗ₜ[k] op b) • μAdd φ X Y t := by
  induction t using bimodTensor.induction with
  | h x y =>
    obtain ⟨x, rfl⟩ := (res φ X).surjective x
    obtain ⟨y, rfl⟩ := (res φ Y).surjective y
    rw [bimodTensor.smul_tmul, left_smul_res, right_smul_res, μAdd_tmul, μAdd_tmul, smul_res]
    exact congrArg (res φ (bimodTensor X Y)) (bimodTensor.smul_tmul _ _ x y).symm
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

/-- The map of bimodules `x ⊗ y ↦ x ⊗ y` from the tensor product over `A` to the tensor product over
`B`. -/
noncomputable def μ : bimodTensor ((restrictBimod φ φ).obj X) ((restrictBimod φ φ).obj Y) ⟶
    (restrictBimod φ φ).obj (bimodTensor X Y) :=
  bimodTensor.homOfPure (μAdd φ X Y) fun a b t => μAdd_smul φ X Y a b.unop t

end

theorem μ_tmul (x : X) (y : Y) : (μ φ X Y).hom (bimodTensor.tmul (res φ X x) (res φ Y y)) =
    res φ (bimodTensor X Y) (bimodTensor.tmul x y) :=
  μAdd_tmul φ x y

/-- The homomorphism `φ` as a map of bimodules from `A` to the restriction of `B`. -/
noncomputable def ε : regularBimod k A ⟶ (restrictBimod φ φ).obj (regularBimod k B) :=
  bimodTensor.homOfPure
    (((res φ (regularBimod k B)).toAddMonoidHom.comp (regularBimod.equiv k B).toAddMonoidHom).comp
      ((φ : A →+ B).comp (regularBimod.equiv k A).symm.toAddMonoidHom))
    fun a b x => by
      obtain ⟨x, rfl⟩ := (regularBimod.equiv k A).surjective x
      obtain ⟨b, rfl⟩ := op_surjective b
      rw [regularBimod.smul_equiv]
      change res φ (regularBimod k B) (regularBimod.equiv k B (φ (a * x * b))) =
        (a ⊗ₜ[k] op b) • res φ (regularBimod k B) (regularBimod.equiv k B (φ x))
      rw [smul_res, regularBimod.smul_equiv, map_mul φ, map_mul φ, unop_op]

theorem ε_apply (a : A) : (ε φ).hom (regularBimod.equiv k A a) =
    res φ (regularBimod k B) (regularBimod.equiv k B (φ a)) :=
  rfl

theorem μ_natural_left (f : X ⟶ Y) :
    bimodTensor.map ((restrictBimod φ φ).map f) (𝟙 ((restrictBimod φ φ).obj Z)) ≫ μ φ Y Z =
      μ φ X Z ≫ (restrictBimod φ φ).map (bimodTensor.map f (𝟙 Z)) := by
  refine bimodTensor.hom_ext fun x z => ?_
  obtain ⟨x, rfl⟩ := (res φ X).surjective x
  obtain ⟨z, rfl⟩ := (res φ Z).surjective z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, μ_tmul, map_res]

theorem μ_natural_right (f : X ⟶ Y) :
    bimodTensor.map (𝟙 ((restrictBimod φ φ).obj Z)) ((restrictBimod φ φ).map f) ≫ μ φ Z Y =
      μ φ Z X ≫ (restrictBimod φ φ).map (bimodTensor.map (𝟙 Z) f) := by
  refine bimodTensor.hom_ext fun z x => ?_
  obtain ⟨x, rfl⟩ := (res φ X).surjective x
  obtain ⟨z, rfl⟩ := (res φ Z).surjective z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, μ_tmul, map_res]

variable (X Y Z)

theorem μ_assoc :
    bimodTensor.map (μ φ X Y) (𝟙 ((restrictBimod φ φ).obj Z)) ≫ μ φ (bimodTensor X Y) Z ≫
        (restrictBimod φ φ).map (bimodTensor.assocHom X Y Z) =
      bimodTensor.assocHom _ _ _ ≫ bimodTensor.map (𝟙 _) (μ φ Y Z) ≫ μ φ X (bimodTensor Y Z) := by
  refine bimodTensor.hom_ext₃ _ _ _ fun x y z => ?_
  obtain ⟨x, rfl⟩ := (res φ X).surjective x
  obtain ⟨y, rfl⟩ := (res φ Y).surjective y
  obtain ⟨z, rfl⟩ := (res φ Z).surjective z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, μ_tmul, map_res, bimodTensor.assocHom_tmul]

theorem μ_leftUnitor : bimodTensor.leftUnitorHom ((restrictBimod φ φ).obj X) =
    bimodTensor.map (ε φ) (𝟙 _) ≫ μ φ (regularBimod k B) X ≫
      (restrictBimod φ φ).map (bimodTensor.leftUnitorHom X) := by
  refine bimodTensor.hom_ext fun a x => ?_
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k A).surjective a
  obtain ⟨x, rfl⟩ := (res φ X).surjective x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, μ_tmul, map_res, bimodTensor.leftUnitorHom_tmul, ε_apply,
    AddEquiv.symm_apply_apply, left_smul_res]

theorem μ_rightUnitor : bimodTensor.rightUnitorHom ((restrictBimod φ φ).obj X) =
    bimodTensor.map (𝟙 _) (ε φ) ≫ μ φ X (regularBimod k B) ≫
      (restrictBimod φ φ).map (bimodTensor.rightUnitorHom X) := by
  refine bimodTensor.hom_ext fun x a => ?_
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k A).surjective a
  obtain ⟨x, rfl⟩ := (res φ X).surjective x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, μ_tmul, map_res, bimodTensor.rightUnitorHom_tmul, ε_apply,
    AddEquiv.symm_apply_apply, right_smul_res]

end restrictBoth

/-- Restriction of bimodules over `B` to bimodules over `A` along a homomorphism `φ : A → B`. -/
noncomputable def restrictBoth : BimodCatB k B ⥤ BimodCatB k A :=
  restrictBimod φ φ

open restrictBoth in
/-- Restriction of bimodules is lax monoidal. -/
noncomputable instance : (restrictBoth φ).LaxMonoidal where
  ε := ε φ
  μ X Y := μ φ X Y
  μ_natural_left f _ := μ_natural_left φ f
  μ_natural_right _ f := μ_natural_right φ f
  associativity X Y Z := μ_assoc φ X Y Z
  left_unitality X := μ_leftUnitor φ X
  right_unitality X := μ_rightUnitor φ X

end Links5
