/-
Matrices intertwined by a linear map.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.FusionFamily

/-!
# Intertwined matrices

* `Hopf.Intertwines`: naturality of matrices, closed under products and inverses.
* `Hopf.RibbonCompletion.scalarUnit`: a scalar matrix on a tensor product as a unit.
* `Hopf.RibbonCompletion.rMatrix_mul_of_intertwines`: matrices on `V ⊗ W` and `W ⊗ V` that the
  braiding intertwines.
-/

universe u v w

open TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hopf

section Intertwines

variable {k : Type u} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {X : Type*} [Ring X] [Algebra k X]

/-- `f` intertwines the matrices `Y` and `Z` over `X`: `(f ⊗ 1) Y = Z (f ⊗ 1)`. -/
def Intertwines (f : V →ₗ[k] W) (Y : Module.End k V ⊗[k] X) (Z : Module.End k W ⊗[k] X) : Prop :=
  (LinearMap.llcomp k V V W f).rTensor X Y = (LinearMap.lcomp k W f).rTensor X Z

variable (k V W X) in
/-- Left multiplication of `Hom(V, W) ⊗ X` by matrices on `W`. -/
private def leftMatrix :
    Module.End k W ⊗[k] X →ₗ[k] ((V →ₗ[k] W) ⊗[k] X →ₗ[k] (V →ₗ[k] W) ⊗[k] X) :=
  TensorProduct.homTensorHomMap (RingHom.id k) (V →ₗ[k] W) X (V →ₗ[k] W) X ∘ₗ
    TensorProduct.map (LinearMap.llcomp k V W W) (LinearMap.mul k X)

variable (k V W X) in
/-- Right multiplication of `Hom(V, W) ⊗ X` by matrices on `V`. -/
private def rightMatrix :
    Module.End k V ⊗[k] X →ₗ[k] ((V →ₗ[k] W) ⊗[k] X →ₗ[k] (V →ₗ[k] W) ⊗[k] X) :=
  TensorProduct.homTensorHomMap (RingHom.id k) (V →ₗ[k] W) X (V →ₗ[k] W) X ∘ₗ
    TensorProduct.map (LinearMap.llcomp k V V W).flip (LinearMap.mul k X).flip

/-- A matrix on `V` multiplies the matrix of `f` after `Y` from the right. -/
private theorem rightMatrix_llcomp (f : V →ₗ[k] W) (Y Z : Module.End k V ⊗[k] X) :
    rightMatrix k V W X Z ((LinearMap.llcomp k V V W f).rTensor X Y) =
      (LinearMap.llcomp k V V W f).rTensor X (Y * Z) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | tmul g x =>
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, mul_add, hp, hq]
    | tmul h z => simp [rightMatrix, Module.End.mul_eq_comp]; rfl

/-- A matrix on `W` multiplies the matrix of `Z` after `f` from the left. -/
private theorem leftMatrix_lcomp (f : V →ₗ[k] W) (Y Z : Module.End k W ⊗[k] X) :
    leftMatrix k V W X Y ((LinearMap.lcomp k W f).rTensor X Z) =
      (LinearMap.lcomp k W f).rTensor X (Y * Z) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | tmul g x =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_mul, hp, hq]
    | tmul h z => simp [leftMatrix, Module.End.mul_eq_comp]; rfl

/-- The left and right actions on the matrix of `f` agree. -/
private theorem leftMatrix_llcomp (f : V →ₗ[k] W) (Y : Module.End k W ⊗[k] X)
    (Z : Module.End k V ⊗[k] X) :
    leftMatrix k V W X Y ((LinearMap.llcomp k V V W f).rTensor X Z) =
      rightMatrix k V W X Z ((LinearMap.lcomp k W f).rTensor X Y) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul g x =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | tmul h z => simp [leftMatrix, rightMatrix]; rfl

/-- Two right actions compose to the action of the product. -/
private theorem rightMatrix_mul (Y Z : Module.End k V ⊗[k] X) (t : (V →ₗ[k] W) ⊗[k] X) :
    rightMatrix k V W X Z (rightMatrix k V W X Y t) = rightMatrix k V W X (Y * Z) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul g x =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_mul, hp, hq]
    | tmul a y =>
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, mul_add, hp, hq]
      | tmul b z => simp [rightMatrix, Module.End.mul_eq_comp, mul_assoc]; rfl

/-- The identity matrix acts trivially from the right. -/
private theorem rightMatrix_one (t : (V →ₗ[k] W) ⊗[k] X) : rightMatrix k V W X 1 t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul g x =>
    rw [Algebra.TensorProduct.one_def]
    simp [rightMatrix, Module.End.one_eq_id]; rfl

/-- Matrices over `k` intertwined by `f` give matrices over `X` intertwined by it. -/
theorem Intertwines.of_comp {f : V →ₗ[k] W} {g : Module.End k V} {h : Module.End k W}
    (e : f ∘ₗ g = h ∘ₗ f) : Intertwines f (g ⊗ₜ[k] (1 : X)) (h ⊗ₜ[k] 1) :=
  congrArg (· ⊗ₜ[k] (1 : X)) e

/-- Intertwined matrices stay so under products. -/
theorem Intertwines.mul {f : V →ₗ[k] W} {Y Y' : Module.End k V ⊗[k] X}
    {Z Z' : Module.End k W ⊗[k] X} (h : Intertwines f Y Z) (h' : Intertwines f Y' Z') :
    Intertwines f (Y * Y') (Z * Z') := by
  rw [Intertwines, ← rightMatrix_llcomp, h, ← leftMatrix_llcomp, h', leftMatrix_lcomp]

/-- Intertwined invertible matrices have intertwined inverses. -/
theorem Intertwines.inv {f : V →ₗ[k] W} {Y : (Module.End k V ⊗[k] X)ˣ}
    {Z : (Module.End k W ⊗[k] X)ˣ} (h : Intertwines f (Y : Module.End k V ⊗[k] X) Z) :
    Intertwines f (↑Y⁻¹ : Module.End k V ⊗[k] X) ↑Z⁻¹ := by
  have h1 : (LinearMap.lcomp k W f).rTensor X (1 : Module.End k W ⊗[k] X) =
      rightMatrix k V W X ↑Y ((LinearMap.lcomp k W f).rTensor X ↑Z⁻¹) := by
    rw [← leftMatrix_llcomp, h, leftMatrix_lcomp, Units.inv_mul]
  have h2 : (LinearMap.llcomp k V V W f).rTensor X (1 : Module.End k V ⊗[k] X) =
      (LinearMap.lcomp k W f).rTensor X (1 : Module.End k W ⊗[k] X) := by
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul]
    rfl
  show (LinearMap.llcomp k V V W f).rTensor X (↑Y⁻¹ : Module.End k V ⊗[k] X) =
    (LinearMap.lcomp k W f).rTensor X ↑Z⁻¹
  calc (LinearMap.llcomp k V V W f).rTensor X (↑Y⁻¹ : Module.End k V ⊗[k] X)
      = rightMatrix k V W X ↑Y⁻¹
          ((LinearMap.llcomp k V V W f).rTensor X (1 : Module.End k V ⊗[k] X)) := by
        rw [rightMatrix_llcomp, one_mul]
    _ = _ := by rw [h2, h1, rightMatrix_mul, Units.mul_inv, rightMatrix_one]

end Intertwines

namespace RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X : Type w} [Ring X] [Algebra k X]

variable (X) in
/-- A scalar matrix on `V ⊗ W` as a unit over `X`. -/
abbrev scalarUnit {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : (Module.End k (V ⊗[k] W))ˣ) : (Module.End k (V ⊗[k] W) ⊗[k] X)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft :
    Module.End k (V ⊗[k] W) →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] X).toMonoidHom f

/-- `R` takes a matrix on `V ⊗ W` to the flip of the matrix on `W ⊗ V` that the braiding intertwines
with it. -/
theorem rMatrix_mul_of_intertwines (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    {s : Module.End k (V.V ⊗[k] W.V) ⊗[k] X} {t : Module.End k (W.V ⊗[k] V.V) ⊗[k] X}
    (h : Intertwines (𝓡.braidingEquiv V W hV hW).toLinearMap s t) :
    (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * s =
      conjLeg X (TensorProduct.comm k W.V V.V) t * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
  set r := 𝓡.rMatrix V W hV hW
  rw [← conjLeg_of_natural _ h]
  have hr : ((r⁻¹).val ⊗ₜ[k] (1 : X)) * (r.val ⊗ₜ[k] 1) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul]; rfl
  have e : ∀ s : Module.End k (V.V ⊗[k] W.V) ⊗[k] X,
      conjLeg X (TensorProduct.comm k W.V V.V) (conjLeg X (𝓡.braidingEquiv V W hV hW) s) =
        r.val ⊗ₜ[k] 1 * s * (r⁻¹).val ⊗ₜ[k] 1 := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul f x =>
      rw [conjLeg_tmul, conjLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => by
        simp [braidingEquiv, LinearEquiv.conj_apply]; rfl)
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  rw [e, mul_assoc, hr, mul_one]

end RibbonCompletion

end Hopf
