/-
The interchange isomorphism between the relative tensor product and the tensor product over the
ground ring.
-/
import Canon.Morita.ExternalTensor
import Canon.Morita.TensorAssoc

/-!
# Interchange of the two tensor products of bimodules

Let `k` be a commutative ring, `X`, `Y` bimodules composable over `B` and `X'`, `Y'` bimodules
composable over `B'`. This file constructs the `k`-linear isomorphism

`Morita.Bimodule.Tensor.tensorComm s s' t t' :
  (X ⊗[k] X') ⊗_{B ⊗ B'} (Y ⊗[k] Y') ≃ (X ⊗_B Y) ⊗[k] (X' ⊗_{B'} Y')`,

`(x ⊗ x') ⊗ (y ⊗ y') ↦ (x ⊗ y) ⊗ (x' ⊗ y')`, and shows that it is a map of bimodules. It also
records that the tensor product over `k` of two maps of bimodules is a map of bimodules and that
the tensor product over `k` of two regular bimodules is the regular bimodule.
-/

universe u

open scoped TensorProduct
open MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B C A' B' C' : Type*} [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [Ring C] [Algebra k C] [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']
  [Ring C'] [Algebra k C']
  {X Y X' Y' Z W : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y'] [AddCommGroup Z] [Module k Z]
  [AddCommGroup W] [Module k W]

/-- A `k`-linear map between two bimodules over tensor product algebras is a map of bimodules
as soon as it commutes with the actions of the pure tensors. -/
theorem isHom_of_tmul {u : Bimodule k (A ⊗[k] A') (B ⊗[k] B') Z}
    {v : Bimodule k (A ⊗[k] A') (B ⊗[k] B') W} {f : Z →ₗ[k] W}
    (hl : ∀ a a', f ∘ₗ u.lsmul (a ⊗ₜ[k] a') = v.lsmul (a ⊗ₜ[k] a') ∘ₗ f)
    (hr : ∀ b b', f ∘ₗ u.rsmul (op (b ⊗ₜ[k] b')) = v.rsmul (op (b ⊗ₜ[k] b')) ∘ₗ f) :
    IsHom u v f := by
  refine ⟨fun a z => ?_, fun b z => ?_⟩
  · induction a using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul a a' => exact LinearMap.congr_fun (hl a a') z
    | add a₁ a₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  · obtain ⟨b, rfl⟩ := op_surjective b
    induction b using TensorProduct.induction_on with
    | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
    | tmul b b' => exact LinearMap.congr_fun (hr b b') z
    | add b₁ b₂ h₁ h₂ => simp only [op_add, map_add, LinearMap.add_apply, h₁, h₂]

/-- The tensor product over `k` of two maps of bimodules is a map of bimodules. -/
theorem extTensor_map_isHom {s : Bimodule k A B X} {s' : Bimodule k A' B' X'}
    {t : Bimodule k A B Y} {t' : Bimodule k A' B' Y'} {f : X →ₗ[k] Y} {f' : X' →ₗ[k] Y'}
    (hf : IsHom s t f) (hf' : IsHom s' t' f') :
    IsHom (s.extTensor s') (t.extTensor t') (TensorProduct.map f f') :=
  isHom_of_tmul
    (fun a a' => by
      ext x x'
      simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
        TensorProduct.curry_apply, LinearMap.comp_apply, extTensor_lsmul_tmul,
        TensorProduct.map_tmul, hf.1, hf'.1])
    fun b b' => by
      ext x x'
      simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
        TensorProduct.curry_apply, LinearMap.comp_apply, extTensor_rsmul_tmul,
        TensorProduct.map_tmul, hf.2, hf'.2]

/-- The tensor product over `k` of the regular bimodules of `A` and `A'` is the regular
bimodule of `A ⊗[k] A'`. -/
theorem extTensor_regular_isHom :
    IsHom ((regular k A).extTensor (regular k A')) (regular k (A ⊗[k] A')) LinearMap.id :=
  isHom_of_tmul
    (fun a a' => by
      ext x x'
      simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
        TensorProduct.curry_apply, LinearMap.comp_apply, extTensor_lsmul_tmul,
        regular_lsmul_apply, LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul])
    fun b b' => by
      ext x x'
      simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
        TensorProduct.curry_apply, LinearMap.comp_apply, extTensor_rsmul_tmul,
        regular_rsmul_apply, unop_op, LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul]

section Interchange

variable (s : Bimodule k A B X) (s' : Bimodule k A' B' X') (t : Bimodule k B C Y)
  (t' : Bimodule k B' C' Y')

/-- The `k`-bilinear map `(x ⊗ x', y ⊗ y') ↦ (x ⊗ y) ⊗ (x' ⊗ y')`. -/
def Tensor.tensorCommHomAux :
    X ⊗[k] X' →ₗ[k] Y ⊗[k] Y' →ₗ[k] Tensor s t ⊗[k] Tensor s' t' :=
  (TensorProduct.mk k (X ⊗[k] X') (Y ⊗[k] Y')).compr₂
    (TensorProduct.map (TensorProduct.lift (tmul s t)) (TensorProduct.lift (tmul s' t')) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k X X' Y Y').toLinearMap)

@[simp]
theorem Tensor.tensorCommHomAux_tmul (x : X) (x' : X') (y : Y) (y' : Y') :
    Tensor.tensorCommHomAux s s' t t' (x ⊗ₜ[k] x') (y ⊗ₜ[k] y') =
      tmul s t x y ⊗ₜ[k] tmul s' t' x' y' :=
  rfl

theorem Tensor.tensorCommHomAux_balanced (b : B ⊗[k] B') (z : X ⊗[k] X') (w : Y ⊗[k] Y') :
    Tensor.tensorCommHomAux s s' t t' ((s.extTensor s').rsmul (op b) z) w =
      Tensor.tensorCommHomAux s s' t t' z ((t.extTensor t').lsmul b w) := by
  induction b using TensorProduct.induction_on with
  | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
  | add b₁ b₂ h₁ h₂ => simp only [op_add, map_add, LinearMap.add_apply, h₁, h₂]
  | tmul b b' =>
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul x x' =>
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul y y' =>
        simp only [extTensor_rsmul_tmul, extTensor_lsmul_tmul, Tensor.tensorCommHomAux_tmul,
          tmul_rsmul]

/-- The `k`-linear map `(X ⊗[k] X') ⊗_{B ⊗ B'} (Y ⊗[k] Y') → (X ⊗_B Y) ⊗[k] (X' ⊗_{B'} Y')`,
`(x ⊗ x') ⊗ (y ⊗ y') ↦ (x ⊗ y) ⊗ (x' ⊗ y')`. -/
def Tensor.tensorCommHom :
    Tensor (s.extTensor s') (t.extTensor t') →ₗ[k] Tensor s t ⊗[k] Tensor s' t' :=
  Tensor.lift (Tensor.tensorCommHomAux s s' t t') (Tensor.tensorCommHomAux_balanced s s' t t')

@[simp]
theorem Tensor.tensorCommHom_tmul (x : X) (x' : X') (y : Y) (y' : Y') :
    Tensor.tensorCommHom s s' t t'
        (tmul (s.extTensor s') (t.extTensor t') (x ⊗ₜ[k] x') (y ⊗ₜ[k] y')) =
      tmul s t x y ⊗ₜ[k] tmul s' t' x' y' :=
  rfl

/-- For fixed `x` and `y`, the `k`-bilinear map `(x', y') ↦ (x ⊗ x') ⊗ (y ⊗ y')`. -/
def Tensor.tensorCommInvAux₂ (x : X) (y : Y) :
    X' →ₗ[k] Y' →ₗ[k] Tensor (s.extTensor s') (t.extTensor t') :=
  (tmul (s.extTensor s') (t.extTensor t')).compl₁₂ (TensorProduct.mk k X X' x)
    (TensorProduct.mk k Y Y' y)

@[simp]
theorem Tensor.tensorCommInvAux₂_apply (x : X) (y : Y) (x' : X') (y' : Y') :
    Tensor.tensorCommInvAux₂ s s' t t' x y x' y' =
      tmul (s.extTensor s') (t.extTensor t') (x ⊗ₜ[k] x') (y ⊗ₜ[k] y') :=
  rfl

theorem Tensor.tensorCommInvAux₂_balanced (x : X) (y : Y) (b' : B') (x' : X') (y' : Y') :
    Tensor.tensorCommInvAux₂ s s' t t' x y (s'.rsmul (op b') x') y' =
      Tensor.tensorCommInvAux₂ s s' t t' x y x' (t'.lsmul b' y') := by
  have h := tmul_rsmul (s := s.extTensor s') (t := t.extTensor t') (1 ⊗ₜ[k] b') (x ⊗ₜ[k] x')
    (y ⊗ₜ[k] y')
  simpa only [Tensor.tensorCommInvAux₂_apply, extTensor_rsmul_tmul, extTensor_lsmul_tmul, op_one,
    map_one, Module.End.one_apply] using h

/-- The `k`-bilinear map sending `(x, y)` to the map `x' ⊗ y' ↦ (x ⊗ x') ⊗ (y ⊗ y')`. -/
def Tensor.tensorCommInvAux₁ :
    X →ₗ[k] Y →ₗ[k] Tensor s' t' →ₗ[k] Tensor (s.extTensor s') (t.extTensor t') :=
  LinearMap.mk₂ k
    (fun x y => Tensor.lift (Tensor.tensorCommInvAux₂ s s' t t' x y)
      (Tensor.tensorCommInvAux₂_balanced s s' t t' x y))
    (fun x₁ x₂ y => by
      ext x' y'
      simp only [LinearMap.compr₂_apply, Tensor.lift_tmul, Tensor.tensorCommInvAux₂_apply,
        TensorProduct.add_tmul, map_add, LinearMap.add_apply])
    (fun r x y => by
      ext x' y'
      simp only [LinearMap.compr₂_apply, Tensor.lift_tmul, Tensor.tensorCommInvAux₂_apply,
        ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply])
    (fun x y₁ y₂ => by
      ext x' y'
      simp only [LinearMap.compr₂_apply, Tensor.lift_tmul, Tensor.tensorCommInvAux₂_apply,
        TensorProduct.add_tmul, map_add, LinearMap.add_apply])
    (fun r x y => by
      ext x' y'
      simp only [LinearMap.compr₂_apply, Tensor.lift_tmul, Tensor.tensorCommInvAux₂_apply,
        ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply])

@[simp]
theorem Tensor.tensorCommInvAux₁_apply (x : X) (y : Y) (x' : X') (y' : Y') :
    Tensor.tensorCommInvAux₁ s s' t t' x y (tmul s' t' x' y') =
      tmul (s.extTensor s') (t.extTensor t') (x ⊗ₜ[k] x') (y ⊗ₜ[k] y') :=
  rfl

theorem Tensor.tensorCommInvAux₁_balanced (b : B) (x : X) (y : Y) :
    Tensor.tensorCommInvAux₁ s s' t t' (s.rsmul (op b) x) y =
      Tensor.tensorCommInvAux₁ s s' t t' x (t.lsmul b y) := by
  ext x' y'
  have h := tmul_rsmul (s := s.extTensor s') (t := t.extTensor t') (b ⊗ₜ[k] 1) (x ⊗ₜ[k] x')
    (y ⊗ₜ[k] y')
  simpa only [LinearMap.compr₂_apply, Tensor.tensorCommInvAux₁_apply, extTensor_rsmul_tmul,
    extTensor_lsmul_tmul, op_one, map_one, Module.End.one_apply] using h

/-- The `k`-linear map `(X ⊗_B Y) ⊗[k] (X' ⊗_{B'} Y') → (X ⊗[k] X') ⊗_{B ⊗ B'} (Y ⊗[k] Y')`,
`(x ⊗ y) ⊗ (x' ⊗ y') ↦ (x ⊗ x') ⊗ (y ⊗ y')`. -/
def Tensor.tensorCommInv :
    Tensor s t ⊗[k] Tensor s' t' →ₗ[k] Tensor (s.extTensor s') (t.extTensor t') :=
  TensorProduct.lift
    (Tensor.lift (Tensor.tensorCommInvAux₁ s s' t t') (Tensor.tensorCommInvAux₁_balanced s s' t t'))

@[simp]
theorem Tensor.tensorCommInv_tmul (x : X) (x' : X') (y : Y) (y' : Y') :
    Tensor.tensorCommInv s s' t t' (tmul s t x y ⊗ₜ[k] tmul s' t' x' y') =
      tmul (s.extTensor s') (t.extTensor t') (x ⊗ₜ[k] x') (y ⊗ₜ[k] y') :=
  rfl

/-- The interchange isomorphism
`(X ⊗[k] X') ⊗_{B ⊗ B'} (Y ⊗[k] Y') ≃ (X ⊗_B Y) ⊗[k] (X' ⊗_{B'} Y')`,
`(x ⊗ x') ⊗ (y ⊗ y') ↦ (x ⊗ y) ⊗ (x' ⊗ y')`. -/
def Tensor.tensorComm :
    Tensor (s.extTensor s') (t.extTensor t') ≃ₗ[k] Tensor s t ⊗[k] Tensor s' t' :=
  LinearEquiv.ofLinearMap (Tensor.tensorCommHom s s' t t') (Tensor.tensorCommInv s s' t t')
    (by ext x y x' y'; rfl) (by ext x x' y y'; rfl)

@[simp]
theorem Tensor.tensorComm_tmul (x : X) (x' : X') (y : Y) (y' : Y') :
    Tensor.tensorComm s s' t t'
        (tmul (s.extTensor s') (t.extTensor t') (x ⊗ₜ[k] x') (y ⊗ₜ[k] y')) =
      tmul s t x y ⊗ₜ[k] tmul s' t' x' y' :=
  rfl

@[simp]
theorem Tensor.tensorComm_symm_tmul (x : X) (x' : X') (y : Y) (y' : Y') :
    (Tensor.tensorComm s s' t t').symm (tmul s t x y ⊗ₜ[k] tmul s' t' x' y') =
      tmul (s.extTensor s') (t.extTensor t') (x ⊗ₜ[k] x') (y ⊗ₜ[k] y') :=
  rfl

/-- The interchange isomorphism is a map of bimodules. -/
theorem Tensor.tensorComm_isHom :
    IsHom ((s.extTensor s').tensor (t.extTensor t')) ((s.tensor t).extTensor (s'.tensor t'))
      (Tensor.tensorComm s s' t t').toLinearMap :=
  isHom_of_tmul
    (fun a a' => by ext x x' y y'; rfl)
    fun c c' => by ext x x' y y'; rfl

end Interchange

end Bimodule

end Morita
