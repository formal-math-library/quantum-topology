import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extending derivations and connections to localisations

A derivation of `B` extends to every localisation `S` of `B`, through the ring of dual numbers,
and a connection on a `B`-algebra `A` then extends to `S ⊗[B] A`.
-/

open scoped TensorProduct

namespace Canon

variable {B : Type*} [CommRing B]

/-- Every derivation of a ring extends to a derivation of each of its localisations. -/
theorem exists_derivation_localization (M : Submonoid B) (S : Type*) [CommRing S] [Algebra B S]
    [IsLocalization M S] (δ : Derivation ℤ B B) :
    ∃ δ' : Derivation ℤ S S, ∀ b, δ' (algebraMap B S b) = algebraMap B S (δ b) := by
  let ψ : B →+* TrivSqZeroExt S S :=
    { toFun := fun b => TrivSqZeroExt.inl (algebraMap B S b) +
        TrivSqZeroExt.inr (algebraMap B S (δ b))
      map_one' := by ext <;> simp
      map_mul' := fun a b => by ext <;> simp [mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp }
  have hu : ∀ m : M, IsUnit (ψ m) := fun m => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 <| by
    simpa [ψ] using IsLocalization.map_units S m
  let L : S →+* TrivSqZeroExt S S := IsLocalization.lift hu
  have hL : ∀ b, L (algebraMap B S b) = ψ b := IsLocalization.lift_eq hu
  have hfst : ∀ s, (L s).fst = s := fun s => by
    have h : ((TrivSqZeroExt.fstHom S S S).toRingHom.comp L) = RingHom.id S :=
      IsLocalization.ringHom_ext M <| RingHom.ext fun b => by simp [hL, ψ]
    exact RingHom.congr_fun h s
  let d : S →ₗ[ℤ] S :=
    (AddMonoidHom.mk' (fun s => (L s).snd) fun a b => by simp).toIntLinearMap
  refine ⟨Derivation.mk' d fun a b => ?_, fun b => ?_⟩
  · simp [d, hfst, mul_comm b]
  · simp [d, hL, ψ]

variable {A : Type*} [Ring A] [Algebra B A]

/-- An additive derivation of `A` over a derivation `δ` of `B` extends to the base change of `A`
along any algebra with a derivation extending `δ`. -/
theorem exists_connection_baseChange {S : Type*} [CommRing S] [Algebra B S]
    (δ : Derivation ℤ B B) (δ' : Derivation ℤ S S)
    (hδ : ∀ b, δ' (algebraMap B S b) = algebraMap B S (δ b)) (D : A →+ A)
    (hsmul : ∀ (b : B) (a : A), D (b • a) = δ b • a + b • D a)
    (hmul : ∀ a a', D (a * a') = D a * a' + a * D a') :
    ∃ D' : S ⊗[B] A →+ S ⊗[B] A,
      (∀ (s : S) y, D' (s • y) = δ' s • y + s • D' y) ∧
        ∀ y y', D' (y * y') = D' y * y' + y * D' y' := by
  let f : S →+ A →+ S ⊗[B] A := AddMonoidHom.mk'
    (fun s => AddMonoidHom.mk' (fun a => δ' s ⊗ₜ[B] a + s ⊗ₜ[B] D a) fun a a' => by
      simp only [map_add, TensorProduct.tmul_add]; abel)
    fun s s' => AddMonoidHom.ext fun a => by simp [TensorProduct.add_tmul]; abel
  have hf : ∀ (b : B) (s : S) (a : A), f (b • s) a = f s (b • a) := fun b s a => by
    show δ' (b • s) ⊗ₜ[B] a + (b • s) ⊗ₜ[B] D a = δ' s ⊗ₜ[B] (b • a) + s ⊗ₜ[B] D (b • a)
    rw [Algebra.smul_def b s, Derivation.leibniz, hδ, hsmul, smul_eq_mul, smul_eq_mul, mul_comm s,
      ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.add_tmul, TensorProduct.tmul_add]
    simp only [← Algebra.smul_def]
    rw [← TensorProduct.smul_tmul (δ b) s a, ← TensorProduct.smul_tmul b (δ' s) a,
      ← TensorProduct.smul_tmul b s (D a)]
    abel
  refine ⟨TensorProduct.liftAddHom f hf, fun s y => ?_, fun y y' => ?_⟩
  · induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t a =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.liftAddHom_tmul]
      show δ' (s * t) ⊗ₜ[B] a + (s * t) ⊗ₜ[B] D a = _
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, TensorProduct.add_tmul, mul_comm t]
      show _ = (δ' s * t) ⊗ₜ[B] a + s • (δ' t ⊗ₜ[B] a + t ⊗ₜ[B] D a)
      rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
      abel
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]; abel
  · induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t a =>
      induction y' using TensorProduct.induction_on with
      | zero => simp
      | tmul t' a' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.liftAddHom_tmul]
        show δ' (t * t') ⊗ₜ[B] (a * a') + (t * t') ⊗ₜ[B] D (a * a') =
          (δ' t ⊗ₜ[B] a + t ⊗ₜ[B] D a) * (t' ⊗ₜ[B] a') +
            (t ⊗ₜ[B] a) * (δ' t' ⊗ₜ[B] a' + t' ⊗ₜ[B] D a')
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hmul, TensorProduct.add_tmul,
          TensorProduct.tmul_add, mul_comm t' (δ' t)]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul]
        abel
      | add y z hy hz => simp only [mul_add, map_add, hy, hz]; abel
    | add y z hy hz => simp only [add_mul, map_add, hy, hz]; abel

end Canon
