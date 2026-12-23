/-
The category of bimodules between two algebras.
-/
import Mathlib.CategoryTheory.Iso
import Canon.Morita.Bimodule

/-!
# The category of `(A, B)`-bimodules

Let `k` be a commutative ring and `A`, `B` two `k`-algebras.

## Main definitions

* `Morita.BimoduleCat k A B`: the `(A, B)`-bimodules, bundled with their underlying
  `k`-modules. They form a category, whose morphisms `Morita.BimoduleCat.Hom M N` are the maps
  of bimodules (intertwiners): the `k`-linear maps commuting with both actions.
* `Morita.BimoduleCat.isoMk`: an isomorphism of bimodules from a `k`-linear equivalence that is
  a map of bimodules.
-/

universe u

open CategoryTheory

namespace Morita

/-- An `(A, B)`-bimodule over a commutative ring `k`, bundled: a `k`-module `carrier` with the
structure `str` of an `(A, B)`-bimodule. The category of `(A, B)`-bimodules, whose morphisms
are the maps of bimodules, is an instance on this type.

Convention: the bimodule is bundled with its underlying `k`-module, which lies in the universe of the two algebras; the base ring `k` and the two actions are as in `Morita.Bimodule`.

See more: webb-finite-group-rep-theory p.66 -/
structure BimoduleCat (k : Type u) [CommRing k] (A B : Type u) [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] where
  /-- The underlying `k`-module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  /-- The structure of an `(A, B)`-bimodule on the underlying `k`-module. -/
  str : Bimodule k A B carrier

namespace BimoduleCat

variable {k : Type u} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

instance instAddCommGroup (M : BimoduleCat k A B) : AddCommGroup M.carrier :=
  M.addCommGroup

instance instModule (M : BimoduleCat k A B) : Module k M.carrier :=
  M.module

/-- The bundled bimodule on a `k`-module `X` with a bimodule structure `s`. -/
abbrev of {X : Type u} [AddCommGroup X] [Module k X] (s : Bimodule k A B X) : BimoduleCat k A B :=
  ⟨X, s⟩

/-- A map of `(A, B)`-bimodules (an intertwiner): a `k`-linear map commuting with the left
actions of `A` and with the right actions of `B`. -/
def Hom (M N : BimoduleCat k A B) : Type u :=
  {f : M.carrier →ₗ[k] N.carrier // Bimodule.IsHom M.str N.str f}

/-- The category of `(A, B)`-bimodules and their intertwiners. -/
instance category : Category (BimoduleCat k A B) where
  Hom := Hom
  id M := ⟨LinearMap.id, Bimodule.IsHom.id M.str⟩
  comp f g := ⟨g.1 ∘ₗ f.1, f.2.comp g.2⟩

instance instFunLike (M N : BimoduleCat k A B) : FunLike (M ⟶ N) M.carrier N.carrier where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance instLinearMapClass (M N : BimoduleCat k A B) :
    LinearMapClass (M ⟶ N) k M.carrier N.carrier where
  map_add f := f.1.map_add
  map_smulₛₗ f := f.1.map_smulₛₗ

variable {M N P : BimoduleCat k A B}

/-- The `k`-linear map underlying a map of bimodules. -/
def Hom.toLinearMap (f : M ⟶ N) : M.carrier →ₗ[k] N.carrier :=
  f.1

/-- The map of bimodules given by a `k`-linear map that commutes with the two actions. -/
def Hom.mk' (f : M.carrier →ₗ[k] N.carrier) (hf : Bimodule.IsHom M.str N.str f) : M ⟶ N :=
  ⟨f, hf⟩

@[simp]
theorem Hom.toLinearMap_apply (f : M ⟶ N) (x : M.carrier) : f.toLinearMap x = f x :=
  rfl

@[simp]
theorem Hom.mk'_apply (f : M.carrier →ₗ[k] N.carrier) (hf : Bimodule.IsHom M.str N.str f)
    (x : M.carrier) : Hom.mk' f hf x = f x :=
  rfl

@[simp]
theorem id_apply (x : M.carrier) : (𝟙 M : M ⟶ M) x = x :=
  rfl

@[simp]
theorem comp_apply (f : M ⟶ N) (g : N ⟶ P) (x : M.carrier) : (f ≫ g) x = g (f x) :=
  rfl

/-- A map of bimodules commutes with the left actions. -/
@[simp]
theorem Hom.map_lsmul (f : M ⟶ N) (a : A) (x : M.carrier) :
    f (M.str.lsmul a x) = N.str.lsmul a (f x) :=
  f.2.1 a x

/-- A map of bimodules commutes with the right actions. -/
@[simp]
theorem Hom.map_rsmul (f : M ⟶ N) (b : Bᵐᵒᵖ) (x : M.carrier) :
    f (M.str.rsmul b x) = N.str.rsmul b (f x) :=
  f.2.2 b x

/-- Two maps of bimodules with the same underlying `k`-linear map are equal. -/
@[ext]
theorem Hom.ext {f g : M ⟶ N} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Subtype.ext h

@[simp]
theorem hom_inv_apply (e : M ≅ N) (x : M.carrier) : e.inv (e.hom x) = x :=
  DFunLike.congr_fun e.hom_inv_id x

@[simp]
theorem inv_hom_apply (e : M ≅ N) (x : N.carrier) : e.hom (e.inv x) = x :=
  DFunLike.congr_fun e.inv_hom_id x

/-- An isomorphism of bimodules from a `k`-linear equivalence that commutes with the two
actions. -/
def isoMk (e : M.carrier ≃ₗ[k] N.carrier) (he : Bimodule.IsHom M.str N.str e.toLinearMap) :
    M ≅ N where
  hom := Hom.mk' e.toLinearMap he
  inv := Hom.mk' e.symm.toLinearMap he.symm
  hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply)

@[simp]
theorem isoMk_hom_apply (e : M.carrier ≃ₗ[k] N.carrier)
    (he : Bimodule.IsHom M.str N.str e.toLinearMap) (x : M.carrier) : (isoMk e he).hom x = e x :=
  rfl

@[simp]
theorem isoMk_inv_apply (e : M.carrier ≃ₗ[k] N.carrier)
    (he : Bimodule.IsHom M.str N.str e.toLinearMap) (x : N.carrier) :
    (isoMk e he).inv x = e.symm x :=
  rfl

end BimoduleCat

end Morita
