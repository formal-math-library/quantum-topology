/-
Restriction of finite-dimensional representations along a group homomorphism.
-/
import Canon.Lemmas.TensorCat.Gauging.RepVectFunctor
import Canon.Lemmas.TensorCat.Gauging.SemisimpleExact
import Mathlib.RepresentationTheory.Rep.Res

/-!
# Restriction of representations as a braided tensor functor

* `TensorCat.Gauging.restriction φ`: restriction of finite-dimensional representations along
  `φ : H →* G`, a braided monoidal functor.
* `TensorCat.Gauging.isTensorFunctor_restriction`: for finite groups of orders invertible in the
  field it is a tensor functor.
* `TensorCat.Gauging.full_restriction`: along a surjective homomorphism it is full.
* `TensorCat.Gauging.signRep`: the sign representation of the group with two elements, which is
  not isomorphic to the trivial one.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G H : Type u} [Group G] [Group H] (φ : H →* G)

/-- Restriction of finite-dimensional representations along a group homomorphism. -/
def restriction : Rep.FinDim k G ⥤ Rep.FinDim k H :=
  ObjectProperty.lift _ ((Rep.finiteDimensional k G).ι ⋙ Rep.resFunctor φ) fun V => V.2

instance : (restriction (k := k) φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _
        (Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl _ _) fun g => by
          change (LinearMap.id : k →ₗ[k] k) ∘ₗ _ = _ ∘ₗ LinearMap.id
          rfl))
      μIso := fun _ _ => ObjectProperty.isoMk _
        (Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl _ _) fun _ => rfl))
      μIso_hom_natural_left := fun _ _ => ObjectProperty.hom_ext _ (Rep.hom_ext
        (Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ => rfl)))
      μIso_hom_natural_right := fun _ _ => ObjectProperty.hom_ext _ (Rep.hom_ext
        (Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ => rfl)))
      associativity := fun _ _ _ => ObjectProperty.hom_ext _ (Rep.hom_ext
        (Representation.IntertwiningMap.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)))
      left_unitality := fun _ => ObjectProperty.hom_ext _ (Rep.hom_ext
        (Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ => rfl)))
      right_unitality := fun _ => ObjectProperty.hom_ext _ (Rep.hom_ext
        (Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ => rfl))) }

instance : (restriction (k := k) φ).Braided where
  braided _ _ := ObjectProperty.hom_ext _ (Rep.hom_ext
    (Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ => rfl)))

/-- Restriction is faithful. -/
theorem faithful_restriction : (restriction (k := k) φ).Faithful where
  map_injective {V W f g} h := ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun x =>
    congrArg (fun t => t.hom.hom x) h))

/-- Restriction along a surjective homomorphism is full. -/
theorem full_restriction (hφ : Function.Surjective φ) : (restriction (k := k) φ).Full where
  map_surjective {V W} f :=
    ⟨ObjectProperty.homMk (Rep.ofHom ⟨f.hom.hom.toLinearMap, fun g => by
      obtain ⟨h, rfl⟩ := hφ g
      exact f.hom.hom.isIntertwining' h⟩), ObjectProperty.hom_ext _ (Rep.hom_ext
        (DFunLike.ext _ _ fun _ => rfl))⟩

/-- For finite groups of orders invertible in the field restriction is a tensor functor. -/
theorem isTensorFunctor_restriction [Finite G] [NeZero (Nat.card G : k)] [Finite H]
    [NeZero (Nat.card H : k)] : IsTensorFunctor k (restriction (k := k) φ) := by
  have := Equivariant.isFusion_repFinDim k G
  have := Equivariant.isFusion_repFinDim k H
  have : (restriction (k := k) φ).Additive := { }
  have : (restriction (k := k) φ).Linear k := { }
  obtain ⟨h₁, h₂⟩ := exact_of_isSemisimple k (restriction (k := k) φ)
  exact ⟨inferInstance, inferInstance, faithful_restriction φ, h₁, h₂⟩

/-- The sign representation of the group with two elements over the rationals. -/
def signRep : Rep.FinDim ℚ ℤˣ :=
  ⟨Rep.of (X := ℚ)
    { toFun := fun u => ((u : ℤ) : ℚ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' := fun u v => by ext; simp [mul_comm] },
    Module.Finite.self ℚ⟩

/-- The sign representation is not the trivial one. -/
theorem isEmpty_signRep_iso_unit : IsEmpty (signRep ≅ 𝟙_ (Rep.FinDim ℚ ℤˣ)) := ⟨fun i => by
  have h := LinearMap.congr_fun (i.hom.hom.hom.isIntertwining' (-1)) (1 : ℚ)
  change i.hom.hom.hom ((((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ)) = i.hom.hom.hom (1 : ℚ) at h
  have h' := congrArg (fun t => i.inv.hom.hom t) h
  have e : ∀ y : ℚ, i.inv.hom.hom (i.hom.hom.hom y) = y := fun y =>
    congrArg (fun f => f.hom.hom y) i.hom_inv_id
  rw [e, e] at h'
  have h'' : (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = (1 : ℚ) := h'
  norm_num at h''⟩

end TensorCat.Gauging

end
