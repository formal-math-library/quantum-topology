import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.DenseGenerator
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.TensorYoneda

/-!
# Cocontinuous functors into opposite modules

A linear cocontinuous functor from a locally presentable category to the opposite of the category
of modules is given by the maps into an object.

## Main results

* `Canon.DiscTuple.mem_essImage_linearYonedaOp`.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace Canon.DiscTuple

universe w v u

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [IsLocallyPresentable.{v} A] (Φ : A ⥤ (ModuleCat.{v} k)ᵒᵖ) [Φ.Additive] [Φ.Linear k]
  [PreservesColimitsOfSize.{v, v} Φ]

/-- Linear cocontinuous functors into opposite modules are given by maps into an object. -/
theorem mem_essImage_linearYonedaOp : (linearYonedaOp k A).essImage Φ := by
  obtain ⟨κ, _, _, ℬ, _, j, _, _, _, -⟩ := exists_dense_generator A
  have : HasColimitsOfSize.{v, v} A := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have : PreservesColimitsOfSize.{v, v} (forget (ModuleCat.{v} k)).op :=
    preservesColimitsOfSize_op _
  have : (Φ ⋙ (forget (ModuleCat.{v} k)).op).IsLeftAdjoint := isLeftAdjoint_of_isDense j _
  let adj := Adjunction.ofIsLeftAdjoint (Φ ⋙ (forget (ModuleCat.{v} k)).op)
  let K := (Φ ⋙ (forget (ModuleCat.{v} k)).op).rightAdjoint.obj (op PUnit.{v + 1})
  let u : (Φ.obj K).unop := (adj.counit.app (op PUnit.{v + 1})).unop PUnit.unit
  let θ : ∀ a, (a ⟶ K) →ₗ[k] (Φ.obj a).unop := fun a =>
    { toFun := fun f => (Φ.map f).unop.hom u
      map_add' := fun f g => by rw [Φ.map_add]; rfl
      map_smul' := fun c f => by rw [Φ.map_smul]; rfl }
  have hθ : ∀ a, Function.Bijective (θ a) := fun a => by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun x => adj.homEquiv a _ (TypeCat.ofHom fun _ : PUnit.{v + 1} => x).op,
        fun f => ?_, fun x => ?_⟩
    · refine (adj.homEquiv a _).symm.injective ?_
      rw [Equiv.symm_apply_apply, adj.homEquiv_counit]
      rfl
    · have h := (adj.homEquiv a (op PUnit.{v + 1})).symm_apply_apply
        (TypeCat.ofHom fun _ : PUnit.{v + 1} => x).op
      rw [adj.homEquiv_counit] at h
      exact congrArg (fun t : (_ : (Type v)ᵒᵖ) ⟶ _ => t.unop PUnit.unit) h
  refine ⟨op K, ⟨(NatIso.ofComponents (F := Φ) (G := (linearYonedaOp k A).obj (op K))
    (fun a => (LinearEquiv.ofBijective (θ a) (hθ a)).toModuleIso.op) fun {a b} f => ?_).symm⟩⟩
  refine Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun g => ?_))
  show (Φ.map f).unop.hom ((Φ.map g).unop.hom u) = (Φ.map (f ≫ g)).unop.hom u
  erw [Φ.map_comp]
  rfl

end Canon.DiscTuple

end
