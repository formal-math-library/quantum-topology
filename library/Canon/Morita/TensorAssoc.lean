/-
Associativity and unit isomorphisms of the relative tensor product of bimodules.
-/
import Canon.Morita.RelativeTensor

/-!
# Associativity and units of the relative tensor product

Let `k` be a commutative ring. For bimodules `X`, `Y`, `Z` over `k`-algebras, with structures
`s`, `t`, `u`, this file constructs the `k`-linear isomorphisms

* `Morita.Bimodule.Tensor.assoc s t u : (X ⊗_B Y) ⊗_C Z ≃ X ⊗_B (Y ⊗_C Z)`,
* `Morita.Bimodule.Tensor.lid s : A ⊗_A X ≃ X`, `a ⊗ x ↦ a · x`,
* `Morita.Bimodule.Tensor.rid s : X ⊗_B B ≃ X`, `x ⊗ b ↦ x · b`,

and shows that they are maps of bimodules, as is the tensor product `f ⊗ g` of two maps of
bimodules.
-/

universe u

open scoped TensorProduct
open MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B C D : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] [Ring D] [Algebra k D]
  {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

/-- The map `f ⊗ g` of two maps of bimodules is a map of bimodules. -/
theorem Tensor.map_isHom {X' Y' : Type*} [AddCommGroup X'] [Module k X'] [AddCommGroup Y']
    [Module k Y'] {s : Bimodule k A B X} {t : Bimodule k B C Y} {s' : Bimodule k A B X'}
    {t' : Bimodule k B C Y'} {f : X →ₗ[k] X'} {g : Y →ₗ[k] Y'} (hf : IsHom s s' f)
    (hg : IsHom t t' g) : IsHom (s.tensor t) (s'.tensor t') (Tensor.map f g hf.2 hg.1) := by
  refine ⟨fun a w => ?_, fun c w => ?_⟩
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => simp only [tensor_lsmul_tmul, Tensor.map_tmul, hf.1]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => simp only [tensor_rsmul_tmul, Tensor.map_tmul, hg.2]
    | add w w' hw hw' => simp only [map_add, hw, hw']

section Associator

variable (s : Bimodule k A B X) (t : Bimodule k B C Y) (u : Bimodule k C D Z)

/-- The `k`-trilinear map `(x, y, z) ↦ x ⊗ (y ⊗ z)`. -/
def Tensor.assocHomAux : X →ₗ[k] Y →ₗ[k] Z →ₗ[k] Tensor s (t.tensor u) :=
  LinearMap.mk₂ k (fun x y => tmul s (t.tensor u) x ∘ₗ tmul t u y)
    (fun x x' y => by ext z; simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply])
    (fun r x y => by
      ext z; simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply])
    (fun x y y' => by ext z; simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply])
    (fun r x y => by
      ext z; simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply])

/-- The `k`-linear map `(X ⊗_B Y) ⊗_C Z → X ⊗_B (Y ⊗_C Z)`, `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
def Tensor.assocHom : Tensor (s.tensor t) u →ₗ[k] Tensor s (t.tensor u) :=
  Tensor.lift
    (Tensor.lift (Tensor.assocHomAux s t u) fun b x y => by
      ext z
      simp only [Tensor.assocHomAux, LinearMap.mk₂_apply, LinearMap.comp_apply, tmul_rsmul,
        tensor_lsmul_tmul])
    fun c w z => by
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul x y =>
        simp only [tensor_rsmul_tmul, Tensor.lift_tmul, Tensor.assocHomAux, LinearMap.mk₂_apply,
          LinearMap.comp_apply, tmul_rsmul]
      | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']

/-- The `k`-trilinear map `(y, z, x) ↦ (x ⊗ y) ⊗ z`. -/
def Tensor.assocInvAux : Y →ₗ[k] Z →ₗ[k] X →ₗ[k] Tensor (s.tensor t) u :=
  LinearMap.mk₂ k (fun y z => (tmul (s.tensor t) u).flip z ∘ₗ (tmul s t).flip y)
    (fun y y' z => by
      ext x; simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply])
    (fun r y z => by
      ext x
      simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply])
    (fun y z z' => by
      ext x; simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply])
    (fun r y z => by
      ext x
      simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply])

/-- The `k`-linear map `X ⊗_B (Y ⊗_C Z) → (X ⊗_B Y) ⊗_C Z`, `x ⊗ (y ⊗ z) ↦ (x ⊗ y) ⊗ z`. -/
def Tensor.assocInv : Tensor s (t.tensor u) →ₗ[k] Tensor (s.tensor t) u :=
  Tensor.lift
    (Tensor.lift (Tensor.assocInvAux s t u) fun c y z => by
      ext x
      simp only [Tensor.assocInvAux, LinearMap.mk₂_apply, LinearMap.comp_apply,
        LinearMap.flip_apply, ← tensor_rsmul_tmul, tmul_rsmul]).flip
    fun b x w => by
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero]
      | tmul y z =>
        simp only [tensor_lsmul_tmul, LinearMap.flip_apply, Tensor.lift_tmul, Tensor.assocInvAux,
          LinearMap.mk₂_apply, LinearMap.comp_apply, tmul_rsmul]
      | add w w' hw hw' => simp only [map_add, hw, hw']

/-- The associativity isomorphism `(X ⊗_B Y) ⊗_C Z ≃ X ⊗_B (Y ⊗_C Z)`,
`(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
def Tensor.assoc : Tensor (s.tensor t) u ≃ₗ[k] Tensor s (t.tensor u) :=
  LinearEquiv.ofLinearMap (Tensor.assocHom s t u) (Tensor.assocInv s t u)
    (by ext x y z; rfl) (by ext x y z; rfl)

@[simp]
theorem Tensor.assoc_tmul (x : X) (y : Y) (z : Z) :
    Tensor.assoc s t u (tmul (s.tensor t) u (tmul s t x y) z) =
      tmul s (t.tensor u) x (tmul t u y z) :=
  rfl

@[simp]
theorem Tensor.assoc_symm_tmul (x : X) (y : Y) (z : Z) :
    (Tensor.assoc s t u).symm (tmul s (t.tensor u) x (tmul t u y z)) =
      tmul (s.tensor t) u (tmul s t x y) z :=
  rfl

/-- The associativity isomorphism is a map of bimodules. -/
theorem Tensor.assoc_isHom :
    IsHom ((s.tensor t).tensor u) (s.tensor (t.tensor u)) (Tensor.assoc s t u).toLinearMap := by
  refine ⟨fun a w => ?_, fun d w => ?_⟩
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul w z =>
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul x y => rfl
      | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']
    | add w w' hw hw' => simp only [map_add, hw, hw']
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul w z =>
      induction w using Tensor.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul x y => rfl
      | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']
    | add w w' hw hw' => simp only [map_add, hw, hw']

end Associator

section Unitors

variable (s : Bimodule k A B X)

/-- The `k`-bilinear map `(a, x) ↦ a · x`. -/
def lsmulBilinear : A →ₗ[k] X →ₗ[k] X :=
  s.lsmul.toLinearMap.flip.flip

@[simp]
theorem lsmulBilinear_apply (a : A) (x : X) : s.lsmulBilinear a x = s.lsmul a x :=
  rfl

/-- The `k`-bilinear map `(x, b) ↦ x · b`. -/
def rsmulBilinear : X →ₗ[k] B →ₗ[k] X :=
  (s.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap).flip

@[simp]
theorem rsmulBilinear_apply (x : X) (b : B) : s.rsmulBilinear x b = s.rsmul (op b) x :=
  rfl

/-- The `k`-linear map `A ⊗_A X → X`, `a ⊗ x ↦ a · x`. -/
def Tensor.lidHom : Tensor (regular k A) s →ₗ[k] X :=
  Tensor.lift s.lsmulBilinear fun b a x => by
    simp only [lsmulBilinear_apply, regular_rsmul_apply, unop_op, map_mul, Module.End.mul_apply]

@[simp]
theorem Tensor.lidHom_tmul (a : A) (x : X) :
    Tensor.lidHom s (tmul (regular k A) s a x) = s.lsmul a x :=
  rfl

/-- The isomorphism `A ⊗_A X ≃ X`, `a ⊗ x ↦ a · x`. -/
def Tensor.lid : Tensor (regular k A) s ≃ₗ[k] X :=
  LinearEquiv.ofLinearMap (Tensor.lidHom s) (tmul (regular k A) s 1)
    (by
      ext x
      simp only [LinearMap.comp_apply, Tensor.lidHom_tmul, map_one, Module.End.one_apply,
        LinearMap.id_apply])
    (by
      ext a x
      have h := tmul_rsmul (s := regular k A) (t := s) a 1 x
      simp only [regular_rsmul_apply, unop_op, one_mul] at h
      simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, Tensor.lidHom_tmul,
        LinearMap.id_apply]
      exact h.symm)

@[simp]
theorem Tensor.lid_tmul (a : A) (x : X) : Tensor.lid s (tmul (regular k A) s a x) = s.lsmul a x :=
  rfl

@[simp]
theorem Tensor.lid_symm_apply (x : X) : (Tensor.lid s).symm x = tmul (regular k A) s 1 x :=
  rfl

/-- The isomorphism `A ⊗_A X ≃ X` is a map of bimodules. -/
theorem Tensor.lid_isHom : IsHom ((regular k A).tensor s) s (Tensor.lid s).toLinearMap := by
  refine ⟨fun a w => ?_, fun b w => ?_⟩
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul a' x =>
      simp only [tensor_lsmul_tmul, LinearEquiv.coe_coe, Tensor.lid_tmul, regular_lsmul_apply,
        map_mul, Module.End.mul_apply]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul a' x =>
      simp only [tensor_rsmul_tmul, LinearEquiv.coe_coe, Tensor.lid_tmul, s.lsmul_rsmul]
    | add w w' hw hw' => simp only [map_add, hw, hw']

/-- The `k`-linear map `X ⊗_B B → X`, `x ⊗ b ↦ x · b`. -/
def Tensor.ridHom : Tensor s (regular k B) →ₗ[k] X :=
  Tensor.lift s.rsmulBilinear fun b x b' => by
    simp only [rsmulBilinear_apply, regular_lsmul_apply, op_mul, map_mul, Module.End.mul_apply]

@[simp]
theorem Tensor.ridHom_tmul (x : X) (b : B) :
    Tensor.ridHom s (tmul s (regular k B) x b) = s.rsmul (op b) x :=
  rfl

/-- The isomorphism `X ⊗_B B ≃ X`, `x ⊗ b ↦ x · b`. -/
def Tensor.rid : Tensor s (regular k B) ≃ₗ[k] X :=
  LinearEquiv.ofLinearMap (Tensor.ridHom s) ((tmul s (regular k B)).flip 1)
    (by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, Tensor.ridHom_tmul, op_one, map_one,
        Module.End.one_apply, LinearMap.id_apply])
    (by
      ext x b
      have h := tmul_rsmul (s := s) (t := regular k B) b x 1
      simp only [regular_lsmul_apply, mul_one] at h
      simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        Tensor.ridHom_tmul, LinearMap.id_apply]
      exact h)

@[simp]
theorem Tensor.rid_tmul (x : X) (b : B) :
    Tensor.rid s (tmul s (regular k B) x b) = s.rsmul (op b) x :=
  rfl

@[simp]
theorem Tensor.rid_symm_apply (x : X) : (Tensor.rid s).symm x = tmul s (regular k B) x 1 :=
  rfl

/-- The isomorphism `X ⊗_B B ≃ X` is a map of bimodules. -/
theorem Tensor.rid_isHom : IsHom (s.tensor (regular k B)) s (Tensor.rid s).toLinearMap := by
  refine ⟨fun a w => ?_, fun b w => ?_⟩
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x b' =>
      simp only [tensor_lsmul_tmul, LinearEquiv.coe_coe, Tensor.rid_tmul, s.lsmul_rsmul]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x b' =>
      simp only [tensor_rsmul_tmul, LinearEquiv.coe_coe, Tensor.rid_tmul, regular_rsmul_apply,
        op_mul, op_unop, map_mul, Module.End.mul_apply]
    | add w w' hw hw' => simp only [map_add, hw, hw']

end Unitors

end Bimodule

end Morita
