/-
The monoidal category of finite-dimensional representations of a quasi-bialgebra over a field.
-/
import Canon.Lemmas.QuasiHopf.Action
import Canon.Hopf.FDRep
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The monoidal category of representations of a quasi-bialgebra

For a quasi-bialgebra `Q` on an algebra `H` over a field `k`, the category
`Hopf.QuasiBialgebra.Rep Q` of finite-dimensional representations of `H` is monoidal: the
tensor product of `M` and `N` is the tensor product of the underlying vector spaces with the
action through the comultiplication, the unit is the ground field with the action through the
counit, the associativity constraint is the action of the associator followed by the
reassociation of vector spaces, and the unit constraints are those of vector spaces. The
tensor product is bilinear on morphisms.

`Hopf.QuasiBialgebra.Rep Q` is the category `Hopf.FDRep k H` under another name, so that the
monoidal structure, which depends on `Q`, can be an instance.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct

namespace QuasiBialgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

/-- The category of finite-dimensional representations of the algebra `H` of a quasi-bialgebra
`Q`: the category `Hopf.FDRep k H` under a name that records `Q`. -/
@[nolint unusedArguments]
def Rep (_Q : QuasiBialgebra k H) : Type (max (u + 1) v) := FDRep k H

namespace Rep

variable (Q : QuasiBialgebra k H)

instance instCategory : Category.{u} (Rep Q) := inferInstanceAs (Category (FDRep k H))

instance instPreadditive : Preadditive (Rep Q) := inferInstanceAs (Preadditive (FDRep k H))

instance instLinear : Linear k (Rep Q) := inferInstanceAs (Linear k (FDRep k H))

variable {Q}

instance instAddCommGroup (M : Rep Q) : AddCommGroup (FDRep.V (k := k) (A := H) M) :=
  FDRep.instAddCommGroup (A := H) M

instance instModule (M : Rep Q) : Module k (FDRep.V (k := k) (A := H) M) :=
  FDRep.instModule (A := H) M

instance instFinite (M : Rep Q) : Module.Finite k (FDRep.V (k := k) (A := H) M) :=
  FDRep.instFinite (A := H) M

/-- A linear map that commutes with the actions, as a morphism of the category. -/
def homMk {M N : Rep Q} (f : M.V →ₗ[k] N.V) (hf : IsRepHom M.ρ N.ρ f) : M ⟶ N :=
  (⟨f, hf⟩ : FDRep.intertwiners (A := H) M N)

/-- The linear map under `homMk`. -/
@[simp]
theorem homMk_val {M N : Rep Q} (f : M.V →ₗ[k] N.V) (hf : IsRepHom M.ρ N.ρ f) :
    (homMk f hf).1 = f := rfl

/-- Two morphisms with the same underlying linear map are equal. -/
theorem hom_ext {M N : Rep Q} {f g : M ⟶ N} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- The tensor product of two finite-dimensional representations of a quasi-bialgebra: the
tensor product of the underlying spaces with the action through the comultiplication. -/
noncomputable def tensor (M N : Rep Q) : Rep Q :=
  ({ V := M.V ⊗[k] N.V, ρ := Q.tensorRep M.ρ N.ρ } : FDRep k H)

variable (Q) in
/-- The trivial representation of a quasi-bialgebra as an object of the category: the ground
field, with the action through the counit. -/
noncomputable def trivial : Rep Q :=
  ({ V := k, ρ := Q.trivialRep } : FDRep k H)

/-- The tensor product of two morphisms of representations. -/
noncomputable def tensorHom {M N M' N' : Rep Q} (f : M ⟶ M') (g : N ⟶ N') :
    tensor M N ⟶ tensor M' N' :=
  homMk (M := tensor M N) (N := tensor M' N') (TensorProduct.map f.1 g.1)
    (Q.isRepHom_map f.2 g.2)

/-- The associativity isomorphism of the tensor product of representations: the action of the
associator followed by the reassociation. -/
noncomputable def associator (M N P : Rep Q) :
    tensor (tensor M N) P ≅ tensor M (tensor N P) :=
  FDRep.isoOfLinearEquiv (M := (tensor (tensor M N) P : Rep Q)) (N := (tensor M (tensor N P) : Rep Q))
    (Q.assocEquiv M.ρ N.ρ P.ρ) (Q.isRepHom_assocEquiv M.ρ N.ρ P.ρ)

/-- The trivial representation is a left unit for the tensor product. -/
noncomputable def lidIso (M : Rep Q) : tensor (trivial Q) M ≅ M :=
  FDRep.isoOfLinearEquiv (M := (tensor (trivial Q) M : Rep Q)) (N := M)
    (TensorProduct.lid k M.V) (Q.isRepHom_lid M.ρ)

/-- The trivial representation is a right unit for the tensor product. -/
noncomputable def ridIso (M : Rep Q) : tensor M (trivial Q) ≅ M :=
  FDRep.isoOfLinearEquiv (M := (tensor M (trivial Q) : Rep Q)) (N := M)
    (TensorProduct.rid k M.V) (Q.isRepHom_rid M.ρ)

noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct (Rep Q) :=
  ⟨tensor, fun M _ _ f => tensorHom (𝟙 M) f, fun f N => tensorHom f (𝟙 N), tensorHom,
    trivial Q, associator, lidIso, ridIso⟩

/-- The monoidal category of finite-dimensional representations of a quasi-bialgebra `Q` on
`H` over `k`. The tensor product of `M` and `N` is the tensor product of vector spaces, on
which `h` acts as the image of `Δ h`; the unit object is `k`, on which `h` acts as the scalar
`ε h`; the associativity isomorphism is the action of the associator `Φ` followed by the
reassociation of vector spaces; the tensor product of morphisms and the two unit isomorphisms
are those of vector spaces. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (Rep Q) :=
  MonoidalCategory.ofTensorHom
    -- the tensor product of identities is the identity
    (fun _ _ => hom_ext (TensorProduct.ext rfl))
    -- the whiskerings are tensor products with identities
    (fun _ {_ _} _ => rfl) (fun _ _ => rfl)
    -- the tensor product of morphisms is compatible with composition
    (fun _ _ _ _ => hom_ext (TensorProduct.ext rfl))
    -- naturality of the associator and of the two unitors
    (fun f₁ f₂ f₃ => hom_ext (Q.assocMap_naturality f₁.2 f₂.2 f₃.2).symm)
    (fun f => hom_ext (TensorProduct.ext' fun c m => (f.1.map_smul c m).symm))
    (fun f => hom_ext (TensorProduct.ext' fun m c => (f.1.map_smul c m).symm))
    -- the pentagon and triangle identities
    (fun M N P R => hom_ext (Q.assocMap_pentagon M.ρ N.ρ P.ρ R.ρ))
    (fun M N => hom_ext (Q.assocMap_triangle M.ρ N.ρ))

instance instMonoidalPreadditive : MonoidalPreadditive (Rep Q) where
  whiskerLeft_zero := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_zero _ _)
  zero_whiskerRight := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.zero_tmul _ _)
  whiskerLeft_add _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_add _ _ _)
  add_whiskerRight _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.add_tmul _ _ _)

instance instMonoidalLinear : MonoidalLinear k (Rep Q) where
  whiskerLeft_smul _ _ _ _ _ :=
    hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ :=
    hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.smul_tmul' _ _ _)

open MonoidalCategory

/-- The space under a tensor product of objects. -/
theorem tensorObj_V (M N : Rep Q) : (M ⊗ N).V = (M.V ⊗[k] N.V) := rfl

/-- The action on a tensor product of objects. -/
theorem tensorObj_ρ (M N : Rep Q) : (M ⊗ N).ρ = Q.tensorRep M.ρ N.ρ := rfl

/-- The action on the unit object. -/
theorem tensorUnit_ρ : (𝟙_ (Rep Q)).ρ = Q.trivialRep := rfl

/-- The linear map under a tensor product of morphisms. -/
theorem tensorHom_val {M N M' N' : Rep Q} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g).1 = TensorProduct.map f.1 g.1 := rfl

/-- The linear map under a morphism tensored with an object on the right. -/
theorem whiskerRight_val {M M' : Rep Q} (f : M ⟶ M') (N : Rep Q) :
    (f ▷ N).1 = TensorProduct.map f.1 LinearMap.id := rfl

/-- The linear map under a morphism tensored with an object on the left. -/
theorem whiskerLeft_val (M : Rep Q) {N N' : Rep Q} (g : N ⟶ N') :
    (M ◁ g).1 = TensorProduct.map LinearMap.id g.1 := rfl

/-- The linear map under the associator. -/
theorem associator_hom_val (M N P : Rep Q) :
    (α_ M N P).hom.1 = Q.assocMap M.ρ N.ρ P.ρ := rfl

/-- The linear map under the inverse associator. -/
theorem associator_inv_val (M N P : Rep Q) :
    (α_ M N P).inv.1 = Q.assocInv M.ρ N.ρ P.ρ := rfl

/-- The linear map under the left unitor. -/
theorem leftUnitor_hom_val (M : Rep Q) :
    (λ_ M).hom.1 = (TensorProduct.lid k M.V).toLinearMap := rfl

/-- The linear map under the inverse left unitor. -/
theorem leftUnitor_inv_val (M : Rep Q) :
    (λ_ M).inv.1 = (TensorProduct.lid k M.V).symm.toLinearMap := rfl

/-- The linear map under the right unitor. -/
theorem rightUnitor_hom_val (M : Rep Q) :
    (ρ_ M).hom.1 = (TensorProduct.rid k M.V).toLinearMap := rfl

/-- The linear map under the inverse right unitor. -/
theorem rightUnitor_inv_val (M : Rep Q) :
    (ρ_ M).inv.1 = (TensorProduct.rid k M.V).symm.toLinearMap := rfl

/-- The linear map under a composite is the composite of the linear maps. -/
theorem comp_val {M N P : Rep Q} (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).1 = g.1 ∘ₗ f.1 := rfl

/-- The linear map under the identity morphism is the identity. -/
theorem id_val (M : Rep Q) : (𝟙 M : M ⟶ M).1 = LinearMap.id := rfl

/-- The linear map under a sum of morphisms is the sum of the linear maps. -/
theorem add_val {M N : Rep Q} (f g : M ⟶ N) : (f + g).1 = f.1 + g.1 := rfl

/-- The linear map under a scalar multiple of a morphism. -/
theorem smul_val {M N : Rep Q} (c : k) (f : M ⟶ N) : (c • f).1 = c • f.1 := rfl

/-- The linear map under the zero morphism is zero. -/
theorem zero_val (M N : Rep Q) : (0 : M ⟶ N).1 = 0 := rfl

/-- A morphism commutes with the actions. -/
theorem hom_comm {M N : Rep Q} (f : M ⟶ N) (h : H) (x : M.V) :
    f.1 (M.ρ h x) = N.ρ h (f.1 x) :=
  LinearMap.congr_fun (f.2 h) x

/-- The scalar by which an endomorphism of the unit object acts: its value at `1`. -/
noncomputable def unitScalar (f : 𝟙_ (Rep Q) ⟶ 𝟙_ (Rep Q)) : k := f.1 (1 : k)

/-- An endomorphism of the unit object is multiplication by its value at `1`. -/
theorem unit_end_val (f : 𝟙_ (Rep Q) ⟶ 𝟙_ (Rep Q)) : f = unitScalar f • 𝟙 (𝟙_ (Rep Q)) :=
  hom_ext (LinearMap.ext_ring (mul_one (unitScalar f)).symm)

/-- The scalar of a scalar multiple of the identity of the unit object. -/
theorem unitScalar_algebraMap (c : k) : unitScalar (algebraMap k (End (𝟙_ (Rep Q))) c) = c :=
  mul_one c

/-- The endomorphisms of the unit object are the scalars. -/
theorem bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap k (End (𝟙_ (Rep Q)))) := by
  refine ⟨fun a b hab => ?_, fun f => ⟨unitScalar f, (unit_end_val f).symm⟩⟩
  rw [← unitScalar_algebraMap (Q := Q) a, ← unitScalar_algebraMap (Q := Q) b, hab]

end Rep

end QuasiBialgebra

end Hopf
