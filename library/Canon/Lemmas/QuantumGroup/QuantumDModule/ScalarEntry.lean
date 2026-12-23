/-
Matrices over an algebra at one-dimensional modules.
-/
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients

/-!
# Entries at one-dimensional modules

An element of `End k ⊗ X` has one entry, and taking it is a homomorphism onto `X`,
`Hopf.RibbonCompletion.scalarEntry`; `scalarEntryTwo` does the same on `End (k ⊗ k) ⊗ X`. Both
sides of a cross relation `S b₁ R a₂ = a₂ S b₁ T` become multiples of products of two entries
(`scalarEntryTwo_cross`).
-/

noncomputable section

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k : Type*} [Field k] {X : Type*} [Ring X] [Algebra k X]

/-- The scalar of an endomorphism of the ground field. -/
def endScalar : Module.End k k →ₐ[k] k :=
  AlgHom.ofLinearMap (LinearMap.applyₗ (1 : k)) rfl fun f g => by
    show f (g 1) = f 1 * g 1
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- The scalar of an endomorphism of `k ⊗ k`. -/
def endScalarTwo : Module.End k (k ⊗[k] k) →ₐ[k] k :=
  endScalar.comp ((TensorProduct.lid k k).conjAlgEquiv k).toAlgHom

theorem endScalarTwo_map (f g : Module.End k k) :
    endScalarTwo (TensorProduct.map f g) = endScalar f * endScalar g := by
  show TensorProduct.lid k k (TensorProduct.map f g ((TensorProduct.lid k k).symm 1)) = f 1 * g 1
  simp

variable (X) in
/-- The entry of a matrix at a one-dimensional module. -/
def scalarEntry : Module.End k k ⊗[k] X →ₐ[k] X :=
  Algebra.TensorProduct.lift ((Algebra.ofId k X).comp endScalar) (AlgHom.id k X)
    fun _ _ => Algebra.commutes _ _

variable (X) in
/-- The entry of a matrix at a product of two one-dimensional modules. -/
def scalarEntryTwo : Module.End k (k ⊗[k] k) ⊗[k] X →ₐ[k] X :=
  Algebra.TensorProduct.lift ((Algebra.ofId k X).comp endScalarTwo) (AlgHom.id k X)
    fun _ _ => Algebra.commutes _ _

theorem entry_endScalar (t : Module.End k k ⊗[k] X) :
    entry X endScalar.toLinearMap t = scalarEntry X t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul f x => exact Algebra.smul_def _ _

theorem entry_endScalarTwo (t : Module.End k (k ⊗[k] k) ⊗[k] X) :
    entry X endScalarTwo.toLinearMap t = scalarEntryTwo X t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul f x => exact Algebra.smul_def _ _

theorem scalarEntryTwo_tmul_one (f : Module.End k (k ⊗[k] k)) :
    scalarEntryTwo X (f ⊗ₜ[k] 1) = algebraMap k X (endScalarTwo f) :=
  mul_one (algebraMap k X (endScalarTwo f))

theorem scalarEntryTwo_firstLeg (t : Module.End k k ⊗[k] X) :
    scalarEntryTwo X (firstLeg k k k X t) = scalarEntry X t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul f x =>
    show algebraMap k X (endScalarTwo (TensorProduct.map f (1 : Module.End k k))) * x =
      algebraMap k X (endScalar f) * x
    rw [endScalarTwo_map, map_one, mul_one]

theorem scalarEntryTwo_secondLeg (t : Module.End k k ⊗[k] X) :
    scalarEntryTwo X (secondLeg k k k X t) = scalarEntry X t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul f x =>
    show algebraMap k X (endScalarTwo (TensorProduct.map (1 : Module.End k k) f)) * x =
      algebraMap k X (endScalar f) * x
    rw [endScalarTwo_map, map_one, one_mul]

/-- The two sides of a cross relation at one-dimensional modules, where `S R` is a scalar. -/
theorem scalarEntryTwo_cross {S R : Module.End k (k ⊗[k] k)} {m : k} (hm : S * R = m • 1)
    (a b : Module.End k k ⊗[k] X) :
    scalarEntryTwo X (S ⊗ₜ[k] 1 * firstLeg k k k X b * R ⊗ₜ[k] 1 * secondLeg k k k X a) =
        m • (scalarEntry X b * scalarEntry X a) ∧
      scalarEntryTwo X (secondLeg k k k X a * S ⊗ₜ[k] 1 * firstLeg k k k X b * R ⊗ₜ[k] 1) =
        m • (scalarEntry X a * scalarEntry X b) := by
  have h : endScalarTwo S * endScalarTwo R = m := by
    rw [← map_mul, hm, map_smul, map_one, smul_eq_mul, mul_one]
  simp only [map_mul, scalarEntryTwo_tmul_one, scalarEntryTwo_firstLeg, scalarEntryTwo_secondLeg,
    ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul, h, and_self]

end Hopf.RibbonCompletion

end
