/-
Finite-dimensional representations as equivariant vector spaces.
-/
import Canon.TensorCat.Equivariantization.Monoidal
import Canon.RepresentationTheory.FiniteDimensional.RepSubcategory
import Canon.Lemmas.TensorCat.EquivariantTrivial
import Canon.Lemmas.TensorCat.Functor
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Representations as equivariant vector spaces

A finite-dimensional representation of `G` is a finite-dimensional vector space equivariant for
the trivial action: this functor is monoidal and an equivalence, so for a finite group of order
invertible in the field the representations form a fusion category.
-/

open CategoryTheory MonoidalCategory

universe u

namespace TensorCat.Equivariant

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- A finite-dimensional representation has a finite underlying module. -/
instance finite_toRep (V : Rep.FinDim k G) : Module.Finite k V.obj.V := V.property

/-- A linear automorphism of a finite dimensional representation, as an isomorphism in the
category of finite dimensional spaces. -/
noncomputable def autIso (V : Rep.FinDim k G) (g : G) :
    FGModuleCat.of k V.obj.V ≅ FGModuleCat.of k V.obj.V where
  hom := FGModuleCat.ofHom (V.obj.ρ g)
  inv := FGModuleCat.ofHom (V.obj.ρ g⁻¹)
  hom_inv_id := by
    ext x
    change V.obj.ρ g⁻¹ (V.obj.ρ g x) = x
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  inv_hom_id := by
    ext x
    change V.obj.ρ g (V.obj.ρ g⁻¹ x) = x
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

/-- A representation as an equivariant object of the trivial action on vector spaces: its
space with its action. -/
noncomputable def vectObj (V : Rep.FinDim k G) :
    Equivariant (GroupAction.trivial G (FGModuleCat k)) where
  obj := FGModuleCat.of k V.obj.V
  u g := autIso k G V g
  comm g h := by
    ext x
    change V.obj.ρ g (V.obj.ρ h x) = V.obj.ρ (g * h) x
    rw [map_mul]
    rfl

/-- The functor sending a representation to its space with its action. -/
noncomputable def vectFunctor :
    Rep.FinDim k G ⥤ Equivariant (GroupAction.trivial G (FGModuleCat k)) where
  obj := vectObj k G
  map f := ⟨FGModuleCat.ofHom f.hom.hom.toLinearMap, fun g => by
    ext x
    exact (LinearMap.congr_fun (f.hom.hom.isIntertwining' g) x).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The space of a tensor product of representations is the tensor product of the spaces. -/
noncomputable def tensorSpaceIso (V W : Rep.FinDim k G) :
    (FGModuleCat.of k V.obj.V ⊗ FGModuleCat.of k W.obj.V : FGModuleCat k) ≅
      FGModuleCat.of k (V ⊗ W).obj.V :=
  Iso.refl _

/-- The space of the trivial representation is the field. -/
noncomputable def unitSpaceIso :
    (𝟙_ (FGModuleCat k)) ≅ FGModuleCat.of k (𝟙_ (Rep.FinDim k G)).obj.V :=
  Iso.refl _

/-- The comparison of the units is equivariant. -/
theorem vectUnit_isHom :
    IsHom (𝟙_ (Equivariant (GroupAction.trivial G (FGModuleCat k))))
      (vectObj k G (𝟙_ (Rep.FinDim k G))) (unitSpaceIso k G).hom   := fun _ => by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  rfl

/-- The comparison of tensor products is equivariant. -/
theorem vectTensor_isHom (V W : Rep.FinDim k G) :
    IsHom (vectObj k G V ⊗ vectObj k G W) (vectObj k G (V ⊗ W)) (tensorSpaceIso k G V W).hom :=
  fun _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The functor from representations to the category of vector objects is monoidal. -/
noncomputable instance vectFunctor_monoidal : (vectFunctor k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (unitSpaceIso k G) (vectUnit_isHom k G)
      μIso := fun V W => isoMk (tensorSpaceIso k G V W) (vectTensor_isHom k G V W)
      μIso_hom_natural_left := fun _ _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl))
      μIso_hom_natural_right := fun _ _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl))
      associativity := fun _ _ _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext_threefold fun _ _ _ => rfl))
      left_unitality := fun _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl))
      right_unitality := fun _ => Equivariant.hom_ext (FGModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl)) }

/-- An equivariant vector space for the trivial action, as a representation. -/
noncomputable def repOfEquivariant (Z : Equivariant (GroupAction.trivial G (FGModuleCat k))) :
    Rep.FinDim k G :=
  ⟨Rep.of (X := Z.obj.obj)
    { toFun := fun g => (Z.u g).hom.hom.hom
      map_one' := congrArg (fun f => f.hom.hom) (trivial_u_one Z)
      map_mul' := fun g h =>
        congrArg (fun f => f.hom.hom) (trivial_u_comp Z g h).symm },
    inferInstanceAs (Module.Finite k Z.obj.obj)⟩

/-- A representation is its space with its action: this is an equivalence of categories with
the equivariant vector spaces of the trivial action. -/
theorem vectFunctor_isEquivalence : (vectFunctor k G).IsEquivalence where
  faithful := ⟨fun {V W f f'} h => ObjectProperty.hom_ext _ (Rep.hom_ext (by
    ext x
    exact LinearMap.congr_fun (congrArg (fun t => t.1.hom.hom) h) x))⟩
  full := ⟨fun {V W} f => ⟨ObjectProperty.homMk (Rep.ofHom ⟨f.1.hom.hom, fun g => by
    exact (congrArg (fun t => t.hom.hom) (f.2 g)).symm⟩), hom_ext rfl⟩⟩
  essSurj := ⟨fun Z => ⟨repOfEquivariant k G Z,
    ⟨isoMk (X := (vectFunctor k G).obj (repOfEquivariant k G Z)) (Y := Z)
      (show FGModuleCat.of k Z.obj.obj ≅ Z.obj from Iso.refl _) (fun g => by
        refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        rfl)⟩⟩⟩

/-- The representations of a finite group of order invertible in the field form a fusion
category. -/
theorem isFusion_repFinDim [Finite G] [NeZero (Nat.card G : k)] :
    IsFusion k (Rep.FinDim k G) := by
  have := vectFunctor_isEquivalence k G
  have : (vectFunctor k G).Additive := { }
  have : (vectFunctor k G).Linear k := { }
  have := isFusion_equivariant_trivial_fgModuleCat k G
  exact (show IsTensorEquivalent k (Rep.FinDim k G)
    (Equivariant (GroupAction.trivial G (FGModuleCat k))) from
      ⟨vectFunctor k G, inferInstance, IsTensorFunctor.of_isEquivalence _,
        inferInstance⟩).symm.isFusion

end TensorCat.Equivariant
