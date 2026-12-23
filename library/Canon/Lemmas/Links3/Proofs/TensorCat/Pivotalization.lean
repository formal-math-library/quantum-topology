import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Other.Proofs.Category.Fusion.Pivotalization.Monoidal
import Canon.TensorCat.Pivotalization

/-!
# The pivotalization of a fusion category: two versions that agree

The objects of the pivotalization of a fusion category are its objects with an isomorphism to the
double dual that is a square root of the canonical isomorphism with the fourth dual; its morphisms
(`Canon.Pivotalization.Hom` in a proof of the library) commute with these isomorphisms. The official
version `TensorCat.pivotalization` singles out the canonical isomorphism with the fourth dual by its
values on simple objects, the version of the proof by an exchange of the left and right traces.

## Main results

* `Published3.Links.Pivotalization.fourthDualIso_eq_canonicalIso`: the canonical isomorphisms with
  the fourth dual are equal.
* `Published3.Links.Pivotalization.homEquiv`: the morphisms are the same.
* `Published3.Links.Pivotalization.equivalence` and `Published3.Links.Pivotalization.coreMonoidal`:
  the two pivotalizations are isomorphic monoidal categories.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace Published3.Links.Pivotalization

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [Canon.IsFusionCategory k C]

/-- The canonical isomorphism of the proof with the fourth dual, as a natural isomorphism compatible
with tensor products in the official sense. -/
def fourthDualIso : TensorCat.pivotalization.FourthDualIso C :=
  ⟨fun X => Canon.fourthDualComponent k X, fun f => Canon.fourthDualComponent_naturality k f,
    fun X Y => Canon.fourthDualComponent_tensor k X Y⟩

variable {C} in
omit [IsAlgClosed k] in
/-- The scalar of an endomorphism of the unit object is the trace of composition with it. -/
theorem trace_rightComp (f : 𝟙_ C ⟶ 𝟙_ C) :
    LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) f) = Canon.endScalar k f := by
  have h : Linear.rightComp k (𝟙_ C) f = Canon.endScalar k f • LinearMap.id :=
    LinearMap.ext fun g => by
      change g ≫ f = Canon.endScalar k f • g
      conv_lhs => rw [← Canon.endScalar_smul_id (k := k) f]
      rw [Linear.comp_smul, Category.comp_id]
  have := Canon.IsMultifusionCategory.finiteDimensional_hom (k := k) (𝟙_ C) (𝟙_ C)
  rw [h, map_smul, LinearMap.trace_id, Canon.IsFusionCategory.finrank_end_unit, Nat.cast_one,
    smul_eq_mul, mul_one]

/-- The canonical isomorphism of the proof with the fourth dual is canonical in the official
sense. -/
theorem isCanonical_fourthDualIso :
    TensorCat.pivotalization.IsCanonical k (fourthDualIso k C) := by
  intro X _ a ha
  rw [trace_rightComp, trace_rightComp, Canon.endScalar_eq_iff, Canon.endScalar_smul_id] at ha
  replace ha : Canon.leftQuantumTrace a.hom = Canon.rightQuantumTrace a.inv :=
    ha.trans (Canon.leftQuantumTrace_rightAdjointMate a.inv)
  let e : X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ := a ≪≫ Canon.rightDualMapIso (Canon.rightDualMapIso a)
  refine congrArg Iso.hom (Canon.fourthDualComponent_unique k e fun h => ?_).symm
  have hh : h = Canon.endScalar k (h ≫ a.inv) • a.hom := by
    rw [← cancel_mono a.inv, Linear.smul_comp, a.hom_inv_id, Canon.endScalar_smul_id]
  rw [hh, Linear.comp_smul, Canon.leftQuantumTrace_smul, Canon.rightQuantumTrace_smul, ha,
    ← Canon.rightQuantumTrace_doubleDual]
  congr 2
  simp [e, Canon.rightDualMapIso]

attribute [local instance] TensorCat.IsFusion.of_otherFusionCategory

/-- The canonical isomorphism of the proof with the fourth dual is the official one. -/
theorem fourthDualIso_eq_canonicalIso :
    fourthDualIso k C = TensorCat.pivotalization.canonicalIso k C :=
  TensorCat.pivotalization.eq_canonicalIso k C (isCanonical_fourthDualIso k C)

/-- The canonical isomorphism of the proof at an object is the official one. -/
theorem canonicalIso_hom (X : C) : ((TensorCat.pivotalization.canonicalIso k C).1 X).hom =
    (Canon.fourthDualComponent k X).hom :=
  congrArg (fun g : TensorCat.pivotalization.FourthDualIso C => (g.1 X).hom)
    (fourthDualIso_eq_canonicalIso k C).symm

/-- The functor from the pivotalization of the proof to the official one. It keeps the underlying
objects and morphisms and the isomorphisms with the double duals. -/
def functor : Canon.Pivotalization k C ⥤ (TensorCat.pivotalization k C).1 where
  obj X := ⟨X.obj, X.iso, X.iso_comp_component.trans (canonicalIso_hom k C X.obj).symm⟩
  map f := ⟨f.hom, f.comm⟩

/-- The morphisms between two objects of the pivotalization are the same in the two versions: the
morphisms of the category that commute with the isomorphisms with the double duals. -/
def homEquiv (X Y : Canon.Pivotalization k C) :
    Canon.Pivotalization.Hom X Y ≃ ((functor k C).obj X ⟶ (functor k C).obj Y) where
  toFun := (functor k C).map
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The functor from the official pivotalization to the one of the proof. It keeps the underlying
objects and morphisms and the isomorphisms with the double duals. -/
def inverse : (TensorCat.pivotalization k C).1 ⥤ Canon.Pivotalization k C where
  obj X := ⟨X.obj, X.iso, X.comp_eq.trans (canonicalIso_hom k C X.obj)⟩
  map f := ⟨f.1, f.2⟩

/-- The two pivotalizations of a fusion category are isomorphic categories: the functors in the two
directions are inverse to each other. -/
def equivalence : Canon.Pivotalization k C ≌ (TensorCat.pivotalization k C).1 where
  functor := functor k C
  inverse := inverse k C
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

/-- The comparison of the tensor products of two objects. -/
def tensorComparison (X Y : Canon.Pivotalization k C) :
    (functor k C).obj X ⊗ (functor k C).obj Y ≅ (functor k C).obj (X ⊗ Y) :=
  TensorCat.pivotalization.Obj.isoMk (Iso.refl (X.obj ⊗ Y.obj)) <| by
    change 𝟙 (X.obj ⊗ Y.obj) ≫ (X.iso.hom ⊗ₘ Y.iso.hom) ≫
        (Canon.doubleDualTensorIso X.obj Y.obj).inv =
      ((X.iso.hom ⊗ₘ Y.iso.hom) ≫ inv (doubleDualTensorHom X.obj Y.obj)) ≫
        ((𝟙 (X.obj ⊗ Y.obj))ᘁ)ᘁ
    rw [rightAdjointMate_id, rightAdjointMate_id, Category.comp_id, Category.id_comp]
    congr 1
    exact IsIso.eq_inv_of_hom_inv_id (Canon.doubleDualTensorIso X.obj Y.obj).hom_inv_id

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] Canon.unitChosenDual

/-- The comparison of the unit objects. -/
def unitComparison : 𝟙_ (TensorCat.pivotalization k C).1 ≅
    (functor k C).obj (𝟙_ (Canon.Pivotalization k C)) :=
  TensorCat.pivotalization.Obj.isoMk (Iso.refl (𝟙_ C)) <| by
    change 𝟙 (𝟙_ C) ≫ Canon.unitDoubleDualIso.inv =
      (TensorCat.doubleDualUnitIso C).inv ≫ ((𝟙 (𝟙_ C))ᘁ)ᘁ
    rw [rightAdjointMate_id, rightAdjointMate_id, Category.comp_id, Category.id_comp]
    rfl

/-- The isomorphism of categories is compatible with the tensor products. -/
def coreMonoidal : (functor k C).CoreMonoidal where
  εIso := unitComparison k C
  μIso := tensorComparison k C
  μIso_hom_natural_left {X Y} f Z := Subtype.ext <| by
    change f.hom ▷ Z.obj ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ Z).hom
    simp
  μIso_hom_natural_right {X Y} Z f := Subtype.ext <| by
    change Z.obj ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ (Z ◁ f).hom
    simp
  associativity X Y Z := Subtype.ext <| by
    change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
      (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
    simp
  left_unitality X := Subtype.ext <| by
    change (λ_ X.obj).hom = 𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom
    simp
  right_unitality X := Subtype.ext <| by
    change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.obj).hom
    simp

end Published3.Links.Pivotalization
