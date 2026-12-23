import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Finite-dimensional comodules

For a coalgebra `H` over a field `k`, the category `Canon.FDComodule k H` of finite-dimensional
right `H`-comodules and its `k`-linear structure. That it is abelian is shown in
`Canon.HopfAlgebra.Comodule.Abelian`; the tensor product for a bialgebra is in
`Canon.HopfAlgebra.Comodule.Monoidal`.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Canon

universe v u

variable (k : Type u) [Field k] (H : Type v) [AddCommGroup H] [Module k H] [Coalgebra k H]

/-- A finite-dimensional right comodule over a coalgebra `H`: a finite-dimensional vector space
`V` with a coaction `V → V ⊗ H` which is coassociative and counital.


-/
structure FDComodule where
  /-- The underlying vector space. -/
  carrier : FGModuleCat.{u} k
  /-- The coaction. -/
  coact : carrier →ₗ[k] carrier ⊗[k] H
  /-- Coassociativity. -/
  coassoc : (TensorProduct.assoc k carrier H H).toLinearMap ∘ₗ coact.rTensor H ∘ₗ coact =
    (Coalgebra.comul (R := k) (A := H)).lTensor carrier ∘ₗ coact
  /-- The counit law. -/
  counit : (TensorProduct.rid k carrier).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := H)).lTensor carrier ∘ₗ coact = LinearMap.id

namespace FDComodule

variable {k H}

instance : CoeSort (FDComodule k H) (Type u) :=
  ⟨fun V => V.carrier⟩

/-- The linear map `f` commutes with the coactions. -/
abbrev IsComoduleMap (V W : FDComodule k H) (f : V →ₗ[k] W) : Prop :=
  W.coact ∘ₗ f = f.rTensor H ∘ₗ V.coact

namespace IsComoduleMap

variable {U V W : FDComodule k H}

theorem id (V : FDComodule k H) : IsComoduleMap V V LinearMap.id := by
  simp [IsComoduleMap]

theorem comp {f : U →ₗ[k] V} {g : V →ₗ[k] W} (hg : IsComoduleMap V W g)
    (hf : IsComoduleMap U V f) : IsComoduleMap U W (g ∘ₗ f) := by
  rw [IsComoduleMap, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
    LinearMap.rTensor_comp]

theorem symm {e : V ≃ₗ[k] W} (h : IsComoduleMap V W e.toLinearMap) :
    IsComoduleMap W V e.symm.toLinearMap := LinearMap.ext fun x => by
  have hx := LinearMap.congr_fun h (e.symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hx
  simp [hx, ← LinearMap.rTensor_comp_apply]

theorem zero : IsComoduleMap V W 0 := by
  simp [IsComoduleMap]

theorem add {f g : V →ₗ[k] W} (hf : IsComoduleMap V W f) (hg : IsComoduleMap V W g) :
    IsComoduleMap V W (f + g) := by
  rw [IsComoduleMap, LinearMap.comp_add, hf, hg, LinearMap.rTensor_add, LinearMap.add_comp]

theorem smul {f : V →ₗ[k] W} (r : k) (hf : IsComoduleMap V W f) : IsComoduleMap V W (r • f) := by
  rw [IsComoduleMap, LinearMap.comp_smul, hf, LinearMap.rTensor_smul, LinearMap.smul_comp]

end IsComoduleMap

/-- A map of comodules: a linear map which commutes with the coactions. -/
@[ext]
structure Hom (V W : FDComodule k H) where
  /-- The linear map. -/
  hom : V →ₗ[k] W
  /-- It commutes with the coactions. -/
  comm : IsComoduleMap V W hom

/-- Finite-dimensional comodules and their maps form a category. -/
instance : Category (FDComodule k H) where
  Hom := Hom
  id V := ⟨LinearMap.id, .id V⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, g.comm.comp f.comm⟩

@[ext]
theorem hom_ext {V W : FDComodule k H} {f g : V ⟶ W} (h : ∀ x : V, f.hom x = g.hom x) : f = g :=
  Hom.ext (LinearMap.ext h)

@[simp] theorem id_hom (V : FDComodule k H) : Hom.hom (𝟙 V) = LinearMap.id := rfl

@[simp] theorem comp_hom {U V W : FDComodule k H} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom = g.hom ∘ₗ f.hom := rfl

theorem comm_apply {V W : FDComodule k H} (f : V ⟶ W) (x : V) :
    W.coact (f.hom x) = f.hom.rTensor H (V.coact x) :=
  LinearMap.congr_fun f.comm x

/-- A linear isomorphism which commutes with the coactions is an isomorphism of comodules. -/
def isoMk {V W : FDComodule k H} (e : V ≃ₗ[k] W)
    (h : IsComoduleMap V W e.toLinearMap) : V ≅ W where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, h.symm⟩
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

section Preadditive

variable {V W : FDComodule k H}

instance : Zero (V ⟶ W) :=
  ⟨⟨0, .zero⟩⟩

instance : Add (V ⟶ W) :=
  ⟨fun f g => ⟨f.hom + g.hom, f.comm.add g.comm⟩⟩

instance : SMul k (V ⟶ W) :=
  ⟨fun r f => ⟨r • f.hom, f.comm.smul r⟩⟩

instance : Neg (V ⟶ W) :=
  ⟨fun f => (-1 : k) • f⟩

theorem zero_hom : (0 : V ⟶ W).hom = 0 := rfl

theorem add_hom (f g : V ⟶ W) : (f + g).hom = f.hom + g.hom := rfl

theorem smul_hom (r : k) (f : V ⟶ W) : (r • f).hom = r • f.hom := rfl

theorem neg_hom (f : V ⟶ W) : (-f).hom = -f.hom :=
  neg_one_smul k f.hom

instance : AddCommGroup (V ⟶ W) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := Hom.ext (add_assoc _ _ _)
  zero_add f := Hom.ext (zero_add _)
  add_zero f := Hom.ext (add_zero _)
  neg_add_cancel f := Hom.ext (by rw [add_hom, neg_hom, neg_add_cancel, zero_hom])
  add_comm f g := Hom.ext (add_comm _ _)

instance : Module k (V ⟶ W) where
  one_smul f := Hom.ext (one_smul _ _)
  mul_smul r s f := Hom.ext (mul_smul _ _ _)
  smul_zero r := Hom.ext (smul_zero _)
  smul_add r f g := Hom.ext (smul_add _ _ _)
  add_smul r s f := Hom.ext (add_smul _ _ _)
  zero_smul f := Hom.ext (zero_smul _ _)

/-- Forgetting the coaction is linear on maps. -/
def homLinearMap (V W : FDComodule k H) : (V ⟶ W) →ₗ[k] V →ₗ[k] W where
  toFun f := f.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Finite k (V ⟶ W) :=
  FiniteDimensional.of_injective (homLinearMap V W) fun _ _ h => Hom.ext h

end Preadditive

instance : Preadditive (FDComodule k H) where
  add_comp U V W f f' g := Hom.ext (by simp [add_hom, LinearMap.comp_add])
  comp_add U V W f g g' := Hom.ext (by simp [add_hom, LinearMap.add_comp])

instance : Linear k (FDComodule k H) where
  smul_comp U V W r f g := Hom.ext (by simp [smul_hom, LinearMap.comp_smul])
  comp_smul U V W f r g := Hom.ext (by simp [smul_hom, LinearMap.smul_comp])

end FDComodule

end Canon
