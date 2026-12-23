/-
The relative tensor product of bimodules.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Canon.Morita.Bimodule

/-!
# The relative tensor product of bimodules

Let `k` be a commutative ring, `A`, `B`, `C` three `k`-algebras, `X` an `(A, B)`-bimodule with
structure `s` and `Y` a `(B, C)`-bimodule with structure `t`.

## Main definitions

* `Morita.Bimodule.Tensor s t`: the `k`-module `X ⊗_B Y`, the quotient of `X ⊗[k] Y` by the
  relations `(x · b) ⊗ y = x ⊗ (b · y)`.
* `Morita.Bimodule.tmul s t`: the `k`-bilinear map `(x, y) ↦ x ⊗ y` into `X ⊗_B Y`, and
  `Morita.Bimodule.Tensor.lift`: the map out of `X ⊗_B Y` given by a balanced bilinear map.
* `Morita.Bimodule.tensor s t`: the structure of an `(A, C)`-bimodule on `X ⊗_B Y`.
* `Morita.Bimodule.Tensor.map`: the map `f ⊗ g` of two equivariant linear maps.
-/

universe u

open scoped TensorProduct
open MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B C D : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] [Ring D] [Algebra k D]
  {X Y Z X' Y' P : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
  [AddCommGroup P] [Module k P]

/-- The `k`-submodule of `X ⊗[k] Y` spanned by the differences
`(x · b) ⊗ y - x ⊗ (b · y)`. -/
def balancing (s : Bimodule k A B X) (t : Bimodule k B C Y) : Submodule k (X ⊗[k] Y) :=
  Submodule.span k (Set.range fun p : X × B × Y =>
    s.rsmul (op p.2.1) p.1 ⊗ₜ[k] p.2.2 - p.1 ⊗ₜ[k] t.lsmul p.2.1 p.2.2)

/-- The `k`-module `X ⊗_B Y` underlying the relative tensor product of an `(A, B)`-bimodule `X`
and a `(B, C)`-bimodule `Y`: the quotient of `X ⊗[k] Y` by the relations
`(x · b) ⊗ y = x ⊗ (b · y)`. -/
def Tensor (s : Bimodule k A B X) (t : Bimodule k B C Y) : Type _ :=
  (X ⊗[k] Y) ⧸ balancing s t

instance Tensor.addCommGroup (s : Bimodule k A B X) (t : Bimodule k B C Y) :
    AddCommGroup (Tensor s t) :=
  Submodule.Quotient.addCommGroup _

instance Tensor.module (s : Bimodule k A B X) (t : Bimodule k B C Y) : Module k (Tensor s t) :=
  Submodule.Quotient.module _

/-- The class of the pure tensor `x ⊗ y` in `X ⊗_B Y`, a `k`-bilinear map. -/
def tmul (s : Bimodule k A B X) (t : Bimodule k B C Y) : X →ₗ[k] Y →ₗ[k] Tensor s t :=
  (TensorProduct.mk k X Y).compr₂ (Submodule.mkQ (balancing s t))

section

variable {s : Bimodule k A B X} {t : Bimodule k B C Y}

/-- The defining relation of the relative tensor product: `(x · b) ⊗ y = x ⊗ (b · y)`. -/
theorem tmul_rsmul (b : B) (x : X) (y : Y) :
    tmul s t (s.rsmul (op b) x) y = tmul s t x (t.lsmul b y) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(x, b, y), rfl⟩)

/-- Every element of `X ⊗_B Y` is a sum of pure tensors. -/
theorem Tensor.induction_on {motive : Tensor s t → Prop} (z : Tensor s t) (zero : motive 0)
    (tmul : ∀ x y, motive (tmul s t x y)) (add : ∀ z w, motive z → motive w → motive (z + w)) :
    motive z := by
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    induction z using TensorProduct.induction_on with
    | zero => exact zero
    | tmul x y => exact tmul x y
    | add z₁ z₂ h₁ h₂ => exact add _ _ h₁ h₂

/-- Two `k`-linear maps out of `X ⊗_B Y` that agree on the pure tensors are equal. -/
@[ext high]
theorem Tensor.ext {Q : Type*} [AddCommMonoid Q] [Module k Q] {f g : Tensor s t →ₗ[k] Q}
    (h : (tmul s t).compr₂ f = (tmul s t).compr₂ g) : f = g := by
  refine LinearMap.ext fun z => ?_
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => exact LinearMap.congr_fun₂ h x y
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The `k`-linear map out of `X ⊗_B Y` given by a `k`-bilinear map `f` that is balanced over
`B`: `f (x · b) y = f x (b · y)`. -/
def Tensor.lift (f : X →ₗ[k] Y →ₗ[k] P) (hf : ∀ b x y, f (s.rsmul (op b) x) y = f x (t.lsmul b y)) :
    Tensor s t →ₗ[k] P :=
  Submodule.liftQ _ (TensorProduct.lift f) <| by
    rw [balancing, Submodule.span_le]
    rintro _ ⟨⟨x, b, y⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul, hf, sub_self]

@[simp]
theorem Tensor.lift_tmul (f : X →ₗ[k] Y →ₗ[k] P)
    (hf : ∀ b x y, f (s.rsmul (op b) x) y = f x (t.lsmul b y)) (x : X) (y : Y) :
    Tensor.lift f hf (tmul s t x y) = f x y :=
  rfl

end

/-- The map `f ⊗ g : X ⊗_B Y → X' ⊗_B Y'` induced by `k`-linear maps `f : X → X'` commuting with
the right actions of `B` and `g : Y → Y'` commuting with the left actions of `B`. -/
def Tensor.map {A' C' : Type*} [Ring A'] [Algebra k A'] [Ring C'] [Algebra k C']
    {s : Bimodule k A B X} {t : Bimodule k B C Y} {s' : Bimodule k A' B X'}
    {t' : Bimodule k B C' Y'} (f : X →ₗ[k] X') (g : Y →ₗ[k] Y')
    (hf : ∀ b x, f (s.rsmul b x) = s'.rsmul b (f x))
    (hg : ∀ b y, g (t.lsmul b y) = t'.lsmul b (g y)) : Tensor s t →ₗ[k] Tensor s' t' :=
  Tensor.lift ((tmul s' t').compl₁₂ f g) fun b x y => by
    simp only [LinearMap.compl₁₂_apply, hf, hg, tmul_rsmul]

@[simp]
theorem Tensor.map_tmul {A' C' : Type*} [Ring A'] [Algebra k A'] [Ring C'] [Algebra k C']
    {s : Bimodule k A B X} {t : Bimodule k B C Y} {s' : Bimodule k A' B X'}
    {t' : Bimodule k B C' Y'} (f : X →ₗ[k] X') (g : Y →ₗ[k] Y')
    (hf : ∀ b x, f (s.rsmul b x) = s'.rsmul b (f x))
    (hg : ∀ b y, g (t.lsmul b y) = t'.lsmul b (g y)) (x : X) (y : Y) :
    Tensor.map f g hf hg (tmul s t x y) = tmul s' t' (f x) (g y) :=
  rfl

/-- The relative tensor product `X ⊗_B Y` of an `(A, B)`-bimodule `X` and a `(B, C)`-bimodule
`Y`, as an `(A, C)`-bimodule: `A` acts on the left factor and `C` on the right factor of the
quotient of `X ⊗[k] Y` by the relations `(x · b) ⊗ y = x ⊗ (b · y)`.

See more: bdsv-modular-categories-bordism p.57
See more: schommer-pries-thesis-2d-extended-tqft p.264 -/
def tensor (s : Bimodule k A B X) (t : Bimodule k B C Y) : Bimodule k A C (Tensor s t) where
  lsmul := AlgHom.ofLinearMap
    { toFun := fun a => Tensor.map (s.lsmul a) LinearMap.id (fun b x => s.lsmul_rsmul a b x)
        fun _ _ => rfl
      map_add' := fun a a' => by
        ext x y
        simp only [LinearMap.compr₂_apply, Tensor.map_tmul, map_add, LinearMap.add_apply,
          LinearMap.id_apply]
      map_smul' := fun r a => by
        ext x y
        simp only [LinearMap.compr₂_apply, Tensor.map_tmul, map_smul, LinearMap.smul_apply,
          LinearMap.id_apply, RingHom.id_apply] }
    (by
      ext x y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compr₂_apply, Tensor.map_tmul,
        map_one, Module.End.one_apply, LinearMap.id_apply])
    (fun a a' => by
      ext x y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compr₂_apply, Tensor.map_tmul,
        map_mul, Module.End.mul_apply, LinearMap.id_apply])
  rsmul := AlgHom.ofLinearMap
    { toFun := fun c => Tensor.map LinearMap.id (t.rsmul c) (fun _ _ => rfl)
        fun b y => (t.lsmul_rsmul b c y).symm
      map_add' := fun c c' => by
        ext x y
        simp only [LinearMap.compr₂_apply, Tensor.map_tmul, map_add, LinearMap.add_apply,
          LinearMap.id_apply]
      map_smul' := fun r c => by
        ext x y
        simp only [LinearMap.compr₂_apply, Tensor.map_tmul, map_smul, LinearMap.smul_apply,
          LinearMap.id_apply, RingHom.id_apply] }
    (by
      ext x y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compr₂_apply, Tensor.map_tmul,
        map_one, Module.End.one_apply, LinearMap.id_apply])
    (fun c c' => by
      ext x y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compr₂_apply, Tensor.map_tmul,
        map_mul, Module.End.mul_apply, LinearMap.id_apply])
  lsmul_rsmul a c z := by
    induction z using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rfl
    | add z w hz hw => simp only [map_add, hz, hw]

@[simp]
theorem tensor_lsmul_tmul (s : Bimodule k A B X) (t : Bimodule k B C Y) (a : A) (x : X) (y : Y) :
    (s.tensor t).lsmul a (tmul s t x y) = tmul s t (s.lsmul a x) y :=
  rfl

@[simp]
theorem tensor_rsmul_tmul (s : Bimodule k A B X) (t : Bimodule k B C Y) (c : Cᵐᵒᵖ) (x : X)
    (y : Y) : (s.tensor t).rsmul c (tmul s t x y) = tmul s t x (t.rsmul c y) :=
  rfl

end Bimodule

end Morita
