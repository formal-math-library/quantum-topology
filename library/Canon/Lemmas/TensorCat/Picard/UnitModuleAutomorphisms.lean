/-
Module autoequivalences of a braided fusion category and its invertible objects.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.FreeModule
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GroupoidPresentation
import Canon.TensorCat.InvertibleClasses

/-!
# The automorphisms of the unit of the Picard categorical group

A module endofunctor of `C` over itself is `x ↦ x ⊗ y`, where `y` is its value at the unit, and
composition multiplies these values. So the automorphisms of the unit of the Picard categorical
group of a braided fusion category are the isomorphism classes of invertible objects.

* `Published5.UnitModule.tensorRightModule`: the module endofunctor `x ↦ x ⊗ y`.
* `Published5.UnitModule.nonempty_aut_unit_mulEquiv`: the isomorphism of groups.
-/

noncomputable section

namespace Published5.UnitModule

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory MonoidalCategory

open FurtherTheory FurtherTheory.ModuleGroupoid

open scoped MonoidalLeftAction

universe w

section Semisimple

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- The functor `x ↦ x ⊗ y` as an endofunctor of the module category `C`. -/
def tensorRightModule (y : C.carrier) : (self C).toBimod ⟶ (self C).toBimod :=
  letI : (tensorRight y).LeftLinear C.carrier :=
    leftLinearOfLineator (tensorRight y) (fun c m => α_ c m y)
      (fun f m => by simp) (fun c _ _ f => by simp) (fun c c' m => by simp) (fun m => by simp)
  moduleFunctor (M := self C) (N := self C) (tensorRight y) (C.tensor_bilinear.2 y)

/-- The functor `x ↦ x ⊗ y` is a module functor. -/
theorem isModuleFunctor_tensorRightModule (y : C.carrier) :
    IsModuleFunctor (tensorRightModule y) :=
  fun _ _ => rfl

/-- The value of an endofunctor of the module category `C` at the unit. -/
def unitValue (F : (self C).toBimod ⟶ (self C).toBimod) : C.carrier :=
  F.toFunctor.obj (𝟙_ C.carrier)

/-- Composition multiplies the values at the unit. -/
theorem nonempty_unitValue_comp (F G : (self C).toBimod ⟶ (self C).toBimod) :
    Nonempty (unitValue (F ≫ G) ≅ unitValue F ⊗ unitValue G) := by
  let G' : C.carrier ⥤ (self C).carrier := G.toFunctor
  let : G'.LeftLinear C.carrier := G.leftLinear
  exact ⟨G'.mapIso (ρ_ (unitValue F)).symm ≪≫
    (Functor.LeftLinear.μₗIso G' (unitValue F) (𝟙_ C.carrier)).symm⟩

/-- Isomorphic endofunctors have isomorphic values at the unit. -/
theorem nonempty_unitValue_iso {F G : (self C).toBimod ⟶ (self C).toBimod} (e : F ≅ G) :
    Nonempty (unitValue F ≅ unitValue G) :=
  ⟨(FinBimodCat.toFunctorIso e).app (𝟙_ C.carrier)⟩

end Semisimple

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

variable (k C) in
/-- The class of the value at the unit, for classes of module autoequivalences of `C`. -/
def classHom : End (𝟙_ (PicardGroupoid k C)) →* Skeleton C.carrier where
  toFun f := toSkeleton (unitValue (rep f.hom))
  map_one' := by
    obtain ⟨e⟩ := nonempty_rep_homMk (isModuleEquivalence_id (self C))
    obtain ⟨e'⟩ := nonempty_unitValue_iso e
    rw [Skeleton.one_eq]
    exact _root_.Quotient.sound ⟨e'⟩
  map_mul' f g := by
    obtain ⟨e⟩ := nonempty_rep_comp g.hom f.hom
    obtain ⟨e'⟩ := nonempty_unitValue_iso e
    obtain ⟨e''⟩ := nonempty_unitValue_comp (rep g.hom) (rep f.hom)
    rw [mul_comm, ← Skeleton.toSkeleton_tensorObj]
    exact _root_.Quotient.sound ⟨e' ≪≫ e''⟩

/-- A module endofunctor of `C` is determined by its value at the unit, up to isomorphism. -/
theorem classHom_injective : Function.Injective (classHom k C) := fun f g h => by
  obtain ⟨e⟩ := _root_.Quotient.exact h
  exact ObjectProperty.hom_ext _ (hom_ext (FreeModule.nonempty_iso_of_unit
    (isModuleEquivalence_rep f.hom).1 (isModuleEquivalence_rep g.hom).1 e))

/-- Every invertible object is the value at the unit of a module autoequivalence of `C`. -/
theorem exists_classHom_eq {x : Skeleton C.carrier} (hx : IsUnit x) : ∃ f, classHom k C f = x := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hx
  obtain ⟨a, rfl⟩ : ∃ a, toSkeleton a = x := _root_.Quotient.exists_rep x
  obtain ⟨b, rfl⟩ : ∃ b, toSkeleton b = y := _root_.Quotient.exists_rep y
  have inv : ∀ {a b : C.carrier}, toSkeleton a * toSkeleton b = 1 →
      Nonempty (tensorRightModule a ≫ tensorRightModule b ≅ 𝟙 (self C).toBimod) := by
    intro a b h
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq] at h
    obtain ⟨e⟩ := _root_.Quotient.exact h
    exact FreeModule.nonempty_iso_of_unit
      (isModuleFunctor_comp (isModuleFunctor_tensorRightModule a)
        (isModuleFunctor_tensorRightModule b)) (isModuleFunctor_id _)
      (whiskerRightIso (λ_ a) b ≪≫ e)
  obtain ⟨η⟩ := inv hy
  obtain ⟨ε⟩ := inv ((mul_comm _ _).trans hy)
  have h : IsModuleEquivalence (tensorRightModule a) := ⟨isModuleFunctor_tensorRightModule a,
    Functor.IsEquivalence.mk' (tensorRightModule b).toFunctor
      (FinBimodCat.toFunctorIso η).symm (FinBimodCat.toFunctorIso ε)⟩
  obtain ⟨e⟩ := nonempty_rep_homMk h
  obtain ⟨e'⟩ := nonempty_unitValue_iso e
  exact ⟨ObjectProperty.homMk (homMk h), _root_.Quotient.sound ⟨e' ≪≫ λ_ a⟩⟩

/-- **The automorphisms of the unit of the Picard categorical group are the invertible objects of
`C`.** -/
theorem nonempty_aut_unit_mulEquiv :
    Nonempty (Aut (𝟙_ (PicardGroupoid k C)) ≃* InvertibleClasses C.carrier) := by
  refine ⟨(Aut.unitsEndEquivAut _).symm.trans (MulEquiv.ofBijective (Units.map (classHom k C))
    ⟨Units.map_injective classHom_injective, fun u => ?_⟩)⟩
  obtain ⟨f, hf⟩ := exists_classHom_eq (k := k) u.isUnit
  obtain ⟨g, hg⟩ := exists_classHom_eq (k := k) u⁻¹.isUnit
  exact ⟨⟨f, g, classHom_injective (by rw [map_mul, hf, hg, Units.mul_inv, map_one]),
    classHom_injective (by rw [map_mul, hf, hg, Units.inv_mul, map_one])⟩, Units.ext hf⟩

end Published5.UnitModule

end
