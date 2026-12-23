import Mathlib.Algebra.Category.CommAlgCat.Monoidal

/-!
# Tensor products over an algebra are pushouts

## Main results

* `CommAlgCat.isPushout_tensorProduct`: `A ⊗_B C` is the pushout of `A` and `C` over `B`.
-/

universe u

open CategoryTheory Limits Algebra.TensorProduct
open scoped TensorProduct

variable (k B A C : Type u) [CommRing k] [CommRing B] [CommRing A] [CommRing C]
  [Algebra k B] [Algebra k A] [Algebra k C] [Algebra B A] [Algebra B C] [IsScalarTower k B A]
  [IsScalarTower k B C]

/-- The tensor product of two algebras over a third is their pushout. -/
theorem CommAlgCat.isPushout_tensorProduct :
    IsPushout (ofHom (IsScalarTower.toAlgHom k B A)) (ofHom (IsScalarTower.toAlgHom k B C))
      (ofHom ((includeLeft : A →ₐ[B] A ⊗[B] C).restrictScalars k))
      (ofHom ((includeRight : C →ₐ[B] A ⊗[B] C).restrictScalars k)) := by
  refine ⟨⟨hom_ext (AlgHom.ext fun b => ?_)⟩, ⟨?_⟩⟩
  · exact (includeLeft : A →ₐ[B] A ⊗[B] C).commutes b |>.trans
      ((includeRight : C →ₐ[B] A ⊗[B] C).commutes b).symm
  refine PushoutCocone.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_
  all_goals
    let _ : Algebra B s.pt := (s.inl.hom.toRingHom.comp (algebraMap B A)).toAlgebra
    have : IsScalarTower k B s.pt := .of_algebraMap_eq fun c => by
      simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    let l : A →ₐ[B] s.pt := { s.inl.hom.toRingHom with commutes' := fun _ => rfl }
    let r : C →ₐ[B] s.pt :=
      { s.inr.hom.toRingHom with
        commutes' := fun b => (congrArg (fun q => q b) (congrArg Hom.hom s.condition)).symm }
  · exact ofHom ((productMap l r).restrictScalars k)
  · exact hom_ext (AlgHom.ext fun a => productMap_left_apply l r a)
  · exact hom_ext (AlgHom.ext fun c => productMap_right_apply l r c)
  · have h : m.hom.toRingHom = (productMap l r).toRingHom := ringHom_ext
      (RingHom.ext fun a => (congrArg (fun q => q a) (congrArg Hom.hom h₁)).trans
        (productMap_left_apply l r a).symm)
      (RingHom.ext fun c => (congrArg (fun q => q c) (congrArg Hom.hom h₂)).trans
        (productMap_right_apply l r c).symm)
    exact hom_ext (AlgHom.ext fun x => RingHom.congr_fun h x)
