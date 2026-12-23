import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
import Canon.Other.Proofs.Lemmas.Category.Modular.TensorTorsion
import Canon.Other.Proofs.Lemmas.Category.Modular.VafaCancellation
import Canon.Other.Proofs.Lemmas.Category.Modular.VafaEquation
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Vafa's theorem: the twists are roots of unity

In a pre-modular category over an algebraically closed field of characteristic zero each twist of
a simple object is a root of unity, of order dividing the squared dimension of the category times
the dimension of the object.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)]

/-- Vafa's theorem: a twist is a root of unity of order dividing `D² d`. -/
theorem hasOrderDvd_twistScalar (m : SimpleClass C) :
    HasOrderDvd (twistScalar k m.rep) (sphericalDim k C ^ 2 * qdim k m.rep) := by
  classical
  have hD : sphericalDim k C = ∑ s : SimpleClass C, qdim k s.rep ^ 2 := by
    rw [sphericalDim]
  let R := integralClosure ℤ k
  let d : SimpleClass C → R := fun s => ⟨qdim k s.rep, isIntegral_qdim s⟩
  let θ : SimpleClass C → kˣ := fun s =>
    Units.mk0 (twistScalar k s.rep) (twistScalar_ne_zero s.rep)
  let t : SimpleClass C → R ⊗[ℤ] Additive kˣ := fun s => (1 : R) ⊗ₜ Additive.ofMul (θ s)
  let N : SimpleClass C → SimpleClass C → SimpleClass C → ℕ := fun a b c =>
    multiplicity k (a.rep ⊗ b.rep) c
  have heq : ∀ a b c r, (∑ p, (N a b p : R) * N p c r) • (t a + t b + t c + t r) =
      ∑ p, ((N a b p : R) * N p c r + N a c p * N p b r + N b c p * N p a r) • t p := by
    intro a b c r
    have hθ : (θ a * θ b * θ c * θ r) ^ (∑ p, N a b p * N p c r) =
        ∏ p, θ p ^ (N a b p * N p c r + N a c p * N p b r + N b c p * N p a r) :=
      Units.ext (by simpa [θ, N] using vafa_equation a b c r)
    have h := congrArg (fun x => (1 : R) ⊗ₜ[ℤ] Additive.ofMul x) hθ
    simp only [ofMul_pow, ofMul_mul, ofMul_prod, tmul_sum, tmul_smul, tmul_add] at h
    have hs : ∀ (n : ℕ) (x : R ⊗[ℤ] Additive kˣ), n • x = (n : R) • x := fun n x =>
      (Nat.cast_smul_eq_nsmul R n x).symm
    simpa only [t, hs, Nat.cast_sum, Nat.cast_mul, Nat.cast_add] using h
  have hd : ∀ a b, ∑ r, (N a b r : R) * d r = d a * d b := fun a b =>
    Subtype.ext (by simpa [N, d] using (qdim_mul_eq_sum (k := k) a b).symm)
  have hdual : ∀ j p, ∑ i, d i * (N i j p : R) = d p * d j := fun j p =>
    Subtype.ext (by simpa [N, d] using sum_qdim_mul_multiplicity (k := k) j.rep p)
  have h := sq_sum_mul_mul_smul_eq_zero N d d t hd hdual heq m
  simp only [t, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← sq] at h
  have hval : (((∑ i, d i ^ 2) ^ 2 * d m : R) : k) = sphericalDim k C ^ 2 * qdim k m.rep := by
    simp [hD, d]
  have hne : (∑ i, d i ^ 2) ^ 2 * d m ≠ 0 := by
    intro h0
    have : sphericalDim k C ^ 2 * qdim k m.rep = 0 := by rw [← hval, h0]; rfl
    exact mul_ne_zero (pow_ne_zero 2 sphericalDim_ne_zero) (qdim_simple_ne_zero m.rep) this
  have := hasOrderDvd_of_tmul_eq_zero hne h
  rw [hval] at this
  simpa [θ] using this

/-- The twist of a simple class is a root of unity. -/
theorem isOfFinOrder_twistScalar (m : SimpleClass C) : IsOfFinOrder (twistScalar k m.rep) :=
  (hasOrderDvd_twistScalar m).1

end Canon
