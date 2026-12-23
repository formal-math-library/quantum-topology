/-
The symmetric monoidal category of modules and series of linear maps.
-/
import Canon.Lemmas.FormalHom.Basic
import Canon.Lemmas.FormalHom.Sequence
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Modules and formal series of linear maps

The category of topologically free modules `V⟦ħ⟧` over `k⟦ħ⟧`, each given by the `k`-module `V`,
with morphisms the series of linear maps, is symmetric monoidal with the constraints that are
constant in `ħ`.

## Main definitions

* `FormalHom.SeriesModule`: the category.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u w

namespace FormalHom

variable (k : Type u) [CommRing k]

/-- A `k`-module `V`, standing for the topologically free module `V⟦ħ⟧`. -/
structure SeriesModule : Type (max u w + 1) where
  /-- The underlying module. -/
  carrier : Type (max u w)
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]

namespace SeriesModule

variable {k}

instance (X : SeriesModule.{u, w} k) : AddCommGroup X.carrier :=
  X.addCommGroup

instance (X : SeriesModule.{u, w} k) : Module k X.carrier :=
  X.module

/-- A morphism of topologically free modules is a series of linear maps. -/
@[ext]
structure Hom (X Y : SeriesModule.{u, w} k) : Type (max u w) where
  /-- The coefficients. -/
  series : ℕ → X.carrier →ₗ[k] Y.carrier

instance category : Category (SeriesModule.{u, w} k) where
  Hom := Hom
  id _ := ⟨const LinearMap.id⟩
  comp f g := ⟨comp g.series f.series⟩
  id_comp f := Hom.ext (comp_const_id f.series)
  comp_id f := Hom.ext (const_id_comp f.series)
  assoc f g h := Hom.ext (comp_assoc h.series g.series f.series).symm

/-- Morphisms with the same series are equal. -/
@[ext]
theorem hom_ext {X Y : SeriesModule.{u, w} k} {f g : X ⟶ Y} (h : f.series = g.series) : f = g :=
  Hom.ext h

/-- The identity is the constant series of the identity map. -/
@[simp]
theorem series_id (X : SeriesModule.{u, w} k) : Hom.series (𝟙 X) = const LinearMap.id :=
  rfl

/-- Composition of morphisms is composition of their series. -/
@[simp]
theorem series_comp {X Y Z : SeriesModule.{u, w} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).series = comp g.series f.series :=
  rfl

/-- An isomorphism that is constant in `ħ`. -/
@[simps]
def constIso {X Y : SeriesModule.{u, w} k} (e : X.carrier ≃ₗ[k] Y.carrier) : X ≅ Y where
  hom := ⟨const e.toLinearMap⟩
  inv := ⟨const e.symm.toLinearMap⟩
  hom_inv_id := hom_ext (by simp [const_comp_const])
  inv_hom_id := hom_ext (by simp [const_comp_const])

/-- A series whose constant term is bijective is an isomorphism. -/
theorem isIso_of_bijective {X Y : SeriesModule.{u, w} k} (f : X ⟶ Y)
    (h : Function.Bijective (f.series 0)) : IsIso f := by
  obtain ⟨f', h₁, h₂⟩ := exists_inverse_of_bijective f.series h
  exact ⟨⟨⟨f'⟩, hom_ext h₁, hom_ext h₂⟩⟩

/-- The left unit identification for the unit `ULift k`. -/
noncomputable def lidEquiv (V : Type*) [AddCommGroup V] [Module k V] :
    ULift.{w} k ⊗[k] V ≃ₗ[k] V :=
  TensorProduct.congr ULift.moduleEquiv (LinearEquiv.refl k V) ≪≫ₗ TensorProduct.lid k V

/-- The right unit identification for the unit `ULift k`. -/
noncomputable def ridEquiv (V : Type*) [AddCommGroup V] [Module k V] :
    V ⊗[k] ULift.{w} k ≃ₗ[k] V :=
  TensorProduct.congr (LinearEquiv.refl k V) ULift.moduleEquiv ≪≫ₗ TensorProduct.rid k V

/-- The left unit equivalence sends `c ⊗ v` to `c • v`. -/
@[simp]
theorem lidEquiv_tmul {V : Type*} [AddCommGroup V] [Module k V] (c : ULift.{w} k) (v : V) :
    lidEquiv V (c ⊗ₜ[k] v) = c.down • v := by
  simp [lidEquiv]

/-- The right unit equivalence sends `v ⊗ c` to `c • v`. -/
@[simp]
theorem ridEquiv_tmul {V : Type*} [AddCommGroup V] [Module k V] (v : V) (c : ULift.{w} k) :
    ridEquiv V (v ⊗ₜ[k] c) = c.down • v := by
  simp [ridEquiv]

noncomputable instance monoidalCategoryStruct :
    MonoidalCategoryStruct (SeriesModule.{u, w} k) where
  tensorObj X Y := ⟨X.carrier ⊗[k] Y.carrier⟩
  whiskerLeft X _ _ f := ⟨lTensor X.carrier f.series⟩
  whiskerRight f Y := ⟨rTensor Y.carrier f.series⟩
  tensorUnit := ⟨ULift.{w} k⟩
  associator X Y Z := constIso (TensorProduct.assoc k X.carrier Y.carrier Z.carrier)
  leftUnitor X := constIso (lidEquiv X.carrier)
  rightUnitor X := constIso (ridEquiv X.carrier)

/-- Left whiskering of a morphism is left whiskering of its series. -/
@[simp]
theorem series_whiskerLeft (X : SeriesModule.{u, w} k) {Y Z : SeriesModule.{u, w} k} (f : Y ⟶ Z) :
    (X ◁ f).series = lTensor X.carrier f.series :=
  rfl

/-- Right whiskering of a morphism is right whiskering of its series. -/
@[simp]
theorem series_whiskerRight {Y Z : SeriesModule.{u, w} k} (f : Y ⟶ Z) (X : SeriesModule.{u, w} k) :
    (f ▷ X).series = rTensor X.carrier f.series :=
  rfl

/-- Whiskering the left factor commutes with the left unit identification. -/
theorem lidEquiv_lTensor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : ℕ → V →ₗ[k] W) :
    comp (const (lidEquiv.{u, w} W).toLinearMap) (lTensor (ULift.{w} k) f) =
      comp f (const (lidEquiv V).toLinearMap) := by
  rw [const_comp, comp_const]
  funext n
  ext c v
  simp [lTensor]

/-- Whiskering the right factor commutes with the right unit identification. -/
theorem ridEquiv_rTensor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : ℕ → V →ₗ[k] W) :
    comp (const (ridEquiv.{u, w} W).toLinearMap) (rTensor (ULift.{w} k) f) =
      comp f (const (ridEquiv V).toLinearMap) := by
  rw [const_comp, comp_const]
  funext n
  ext v c
  simp [rTensor]

set_option maxSynthPendingDepth 3 in
noncomputable instance monoidalCategory : MonoidalCategory (SeriesModule.{u, w} k) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := hom_ext <| by
    change comp (lTensor X.carrier (const LinearMap.id)) (rTensor Y.carrier (const LinearMap.id)) =
      const LinearMap.id
    rw [rTensor_const_id, lTensor_const_id, const_id_comp]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := hom_ext <| by
    change comp (comp (lTensor Z₁.carrier g₂.series) (rTensor Y₂.carrier g₁.series))
        (comp (lTensor Y₁.carrier f₂.series) (rTensor X₂.carrier f₁.series)) =
      comp (lTensor Z₁.carrier (comp g₂.series f₂.series))
        (rTensor X₂.carrier (comp g₁.series f₁.series))
    rw [lTensor_comp, rTensor_comp, comp_assoc, ← comp_assoc (rTensor Y₂.carrier g₁.series),
      rTensor_comp_lTensor, comp_assoc, comp_assoc]
  whiskerLeft_id _ _ := hom_ext lTensor_const_id
  id_whiskerRight _ _ := hom_ext rTensor_const_id
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := hom_ext <| by
    change comp (const (TensorProduct.assoc k Y₁.carrier Y₂.carrier Y₃.carrier).toLinearMap)
        (comp (lTensor (Y₁.carrier ⊗[k] Y₂.carrier) f₃.series)
          (rTensor X₃.carrier
            (comp (lTensor Y₁.carrier f₂.series) (rTensor X₂.carrier f₁.series)))) =
      comp
        (comp
          (lTensor Y₁.carrier
            (comp (lTensor Y₂.carrier f₃.series) (rTensor X₃.carrier f₂.series)))
          (rTensor (X₂.carrier ⊗[k] X₃.carrier) f₁.series))
        (const (TensorProduct.assoc k X₁.carrier X₂.carrier X₃.carrier).toLinearMap)
    rw [rTensor_comp, lTensor_comp, ← comp_assoc, assoc_lTensor, comp_assoc,
      ← comp_assoc (const _), assoc_rTensor_lTensor, comp_assoc, assoc_rTensor_rTensor,
      comp_assoc, comp_assoc]
  leftUnitor_naturality f := hom_ext (lidEquiv_lTensor f.series)
  rightUnitor_naturality f := hom_ext (ridEquiv_rTensor f.series)
  pentagon W X Y Z := hom_ext <| by
    change comp
        (comp (lTensor W.carrier
            (const (TensorProduct.assoc k X.carrier Y.carrier Z.carrier).toLinearMap))
          (const (TensorProduct.assoc k W.carrier (X.carrier ⊗[k] Y.carrier) Z.carrier).toLinearMap))
        (rTensor Z.carrier
          (const (TensorProduct.assoc k W.carrier X.carrier Y.carrier).toLinearMap)) =
      comp (const (TensorProduct.assoc k W.carrier X.carrier (Y.carrier ⊗[k] Z.carrier)).toLinearMap)
        (const (TensorProduct.assoc k (W.carrier ⊗[k] X.carrier) Y.carrier Z.carrier).toLinearMap)
    rw [rTensor_const, lTensor_const, const_comp_const, const_comp_const, const_comp_const]
    congr 1
    apply TensorProduct.ext_fourfold
    intro v x y z
    simp
  triangle X Y := hom_ext <| by
    change comp (lTensor X.carrier (const (lidEquiv Y.carrier).toLinearMap))
        (const (TensorProduct.assoc k X.carrier (ULift.{w} k) Y.carrier).toLinearMap) =
      rTensor Y.carrier (const (ridEquiv X.carrier).toLinearMap)
    rw [lTensor_const, rTensor_const, const_comp_const]
    congr 1
    ext x c y
    simp [TensorProduct.smul_tmul]

/-- The symmetry is the exchange of the factors, constant in `ħ`. -/
noncomputable instance braidedCategory : BraidedCategory (SeriesModule.{u, w} k) where
  braiding X Y := constIso (TensorProduct.comm k X.carrier Y.carrier)
  braiding_naturality_right _ {_ _} f := hom_ext (comm_lTensor f.series)
  braiding_naturality_left {_ _} f _ := hom_ext (comm_rTensor f.series)
  hexagon_forward _ _ _ := hom_ext hexagon_forward_const
  hexagon_reverse _ _ _ := hom_ext hexagon_reverse_const

end SeriesModule

end FormalHom
