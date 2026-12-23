import Canon.MatrixFactorization.Equivariant.Cochain
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Basic

/-!
# Tensor products of equivariant modules

Let a group act on two modules over a commutative algebra, both compatible with one action on the
algebra.  Then it acts on their tensor product over the algebra, by regular functions if it does so
on the two modules.
-/

noncomputable section

open MatrixFactorization
open scoped TensorProduct

namespace EquivariantTensor

variable {H A X N : Type*} [Group H] [CommRing A] [Algebra ℂ A]
  [AddCommGroup X] [Module ℂ X] [Module A X] [IsScalarTower ℂ A X]
  [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]
  {ρ : Representation ℂ H X} {τ : Representation ℂ H N} {α : H → A → A}
  (hρ : ∀ h a x, ρ h (a • x) = α h a • ρ h x) (hτ : ∀ h a m, τ h (a • m) = α h a • τ h m)

omit [Algebra ℂ A] [IsScalarTower ℂ A X] [IsScalarTower ℂ A N] in
/-- The action of a group element on the tensor product over the algebra. -/
def act (h : H) : X ⊗[A] N →+ X ⊗[A] N :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun m => ρ h x ⊗ₜ[A] τ h m) fun m m' => by
        rw [map_add, TensorProduct.tmul_add]) fun x x' => AddMonoidHom.ext fun m => by
        simp [TensorProduct.add_tmul])
    fun a x m => by simp [hρ, hτ, TensorProduct.smul_tmul]

omit [Algebra ℂ A] [IsScalarTower ℂ A X] [IsScalarTower ℂ A N] in
theorem act_tmul (h : H) (x : X) (m : N) : act hρ hτ h (x ⊗ₜ m) = ρ h x ⊗ₜ τ h m :=
  rfl

/-- The action on the tensor product over the algebra. -/
def rep : Representation ℂ H (X ⊗[A] N) where
  toFun h :=
    { act hρ hτ h with
      map_smul' := fun c z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x m => simp [TensorProduct.smul_tmul', act_tmul]
        | add z z' hz hz' => simp_all }
  map_one' := LinearMap.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x m => simp [act_tmul]
    | add z z' hz hz' => simp_all
  map_mul' g h := LinearMap.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x m => simp [act_tmul]
    | add z z' hz hz' => simp_all

omit [IsScalarTower ℂ A N] in
theorem rep_tmul (h : H) (x : X) (m : N) : rep hρ hτ h (x ⊗ₜ m) = ρ h x ⊗ₜ τ h m :=
  rfl

omit [IsScalarTower ℂ A N] in
/-- The action on the tensor product is compatible with a ring that acts on the first factor. -/
theorem rep_smul {R : Type*} [CommRing R] [Module R X] [SMulCommClass A R X] {β : H → R → R}
    (hβ : ∀ h r x, ρ h (r • x) = β h r • ρ h x) (h : H) (r : R) (z : X ⊗[A] N) :
    rep hρ hτ h (r • z) = β h r • rep hρ hτ h z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => simp [TensorProduct.smul_tmul', rep_tmul, hβ]
  | add z z' hz hz' => simp_all

omit [IsScalarTower ℂ A N] in
/-- An equivariant map of the second factors induces an equivariant map. -/
theorem lTensor_rep {N' : Type*} [AddCommGroup N'] [Module ℂ N'] [Module A N']
    [IsScalarTower ℂ A N'] {τ' : Representation ℂ H N'}
    (hτ' : ∀ h a m, τ' h (a • m) = α h a • τ' h m) {f : N →ₗ[A] N'} {h : H} {c : ℂ}
    (hf : ∀ m, f (τ h m) = c • τ' h (f m)) (z : X ⊗[A] N) :
    f.lTensor X (rep hρ hτ h z) = c • rep hρ hτ' h (f.lTensor X z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => simp [rep_tmul, hf, TensorProduct.tmul_smul]
  | add z z' hz hz' => simp_all

/-- The action on the tensor product is by regular functions if that on the factors is. -/
theorem rep_mem_regularMaps {E : Subalgebra ℂ (H → ℂ)}
    (hX : ∀ x, (fun h => ρ h x) ∈ regularMaps E X) (hN : ∀ m, (fun h => τ h m) ∈ regularMaps E N)
    (z : X ⊗[A] N) :
    (fun h => rep hρ hτ h z) ∈ regularMaps E (X ⊗[A] N) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | tmul x m =>
    exact bilinear_mem_regularMaps (LinearMap.mk₂ ℂ (fun (x : X) (m : N) => x ⊗ₜ[A] m)
      (fun _ _ _ => TensorProduct.add_tmul _ _ _) (fun _ _ _ => rfl)
      (fun _ _ _ => TensorProduct.tmul_add _ _ _) fun _ _ _ => TensorProduct.tmul_smul _ _ _)
      (hX x) (hN m)
  | add z z' hz hz' => simpa [Pi.add_def] using add_mem hz hz'

end EquivariantTensor
