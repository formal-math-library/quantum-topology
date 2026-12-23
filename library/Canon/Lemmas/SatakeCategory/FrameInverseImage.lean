/-
Inverse images of modules along a map of frames.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ModuleBaseChange

/-!
# Inverse image along a map of frames

Let `Φ` be a frame of `D` over `R` and `Ψ` one of `E` over an `R`-algebra `B` whose derivations
restrict to `R` by the rule `∂'ᵢ r = ∑ c i l · ∂ₗ r` with `∂'ᵢ c j l = ∂'ⱼ c i l`, as the Jacobian
of a map does. Then `B ⊗ M` is a module over `E` for every `D`-module `M`, with `∂'ᵢ` acting by
`b ⊗ m ↦ ∂'ᵢ b ⊗ m + ∑ b c i l ⊗ ∂ₗ m`: the inverse image. It generalises
`DifferentialFrame.IsFrameLocalization.baseChangeAction`, where `c` is the identity.

## Main definitions

* `DifferentialFrame.inverseImageAction`.
-/

noncomputable section

open scoped TensorProduct
open TensorProduct

universe u v u' v' w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {B : Type u'} {E : Type v'} [CommRing B] [Ring E] [Algebra R B] {m : ℕ}
  {Ψ : DifferentialFrame B E m} {c : Fin m → Fin n → B}
  (hchain : ∀ i r, Ψ.der i (algebraMap R B r) = ∑ l, c i l * algebraMap R B (Φ.der l r))
  (hsym : ∀ i j l, Ψ.der i (c j l) = Ψ.der j (c i l))
  {M : Type w} [AddCommGroup M] [Module D M] [Module R M]
  (hsmul : ∀ (r : R) (x : M), r • x = Φ.coeff r • x)

/-- The derivations of `Ψ` acting on the inverse image. -/
def inverseImageOp (i : Fin m) : AddMonoid.End (B ⊗[R] M) :=
  liftAddHom
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
        (fun x => Ψ.der i b ⊗ₜ[R] x + ∑ l, (b * c i l) ⊗ₜ[R] (Φ.op l • x))
        fun x y => by
          simp only [tmul_add, smul_add, Finset.sum_add_distrib]
          abel)
      fun b b' => AddMonoidHom.ext fun x => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_mul, add_tmul,
          Finset.sum_add_distrib]
        abel)
    fun r b x => by
      simp only [AddMonoidHom.mk'_apply]
      have h1 : ∀ (a : R) (p : B) (y : M), p ⊗ₜ[R] (Φ.coeff a • y) = (p * algebraMap R B a) ⊗ₜ y :=
        fun a p y => by rw [← hsmul, ← smul_tmul, Algebra.smul_def, mul_comm]
      have h2 : ∀ (l : Fin n), (b * c i l) ⊗ₜ[R] (Φ.op l • Φ.coeff r • x) =
          (r • b * c i l) ⊗ₜ[R] (Φ.op l • x) + (b * (c i l * algebraMap R B (Φ.der l r))) ⊗ₜ x :=
        fun l => by
          rw [← mul_smul, Φ.op_coeff, add_smul, mul_smul, tmul_add, h1, h1, Algebra.smul_def]
          congr 1 <;> congr 1 <;> ring
      rw [hsmul r x, h1, Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_add_distrib, ← sum_tmul,
        ← Finset.mul_sum, ← hchain]
      simp only [Algebra.smul_def r, Derivation.leibniz, smul_eq_mul, add_tmul,
        mul_comm (Ψ.der i b)]
      abel

theorem inverseImageOp_tmul (i : Fin m) (b : B) (x : M) :
    inverseImageOp hchain hsmul i (b ⊗ₜ[R] x) =
      Ψ.der i b ⊗ₜ[R] x + ∑ l, (b * c i l) ⊗ₜ[R] (Φ.op l • x) :=
  rfl

include hsym in
theorem inverseImageOp_commute (i j : Fin m) :
    Commute (inverseImageOp hchain hsmul i) (inverseImageOp hchain hsmul j) := by
  refine AddMonoidHom.ext fun z => ?_
  show inverseImageOp hchain hsmul i (inverseImageOp hchain hsmul j z) =
    inverseImageOp hchain hsmul j (inverseImageOp hchain hsmul i z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    have key : ∀ p q : Fin m,
        inverseImageOp hchain hsmul p (inverseImageOp hchain hsmul q (b ⊗ₜ[R] x)) =
          (Ψ.der p (Ψ.der q b) ⊗ₜ[R] x +
            (∑ l, (Ψ.der q b * c p l) ⊗ₜ[R] (Φ.op l • x) +
              ∑ l, (Ψ.der p b * c q l) ⊗ₜ[R] (Φ.op l • x))) +
            (∑ l, (b * Ψ.der p (c q l)) ⊗ₜ[R] (Φ.op l • x) +
              ∑ l, ∑ l', (b * c q l * c p l') ⊗ₜ[R] (Φ.op l' • Φ.op l • x)) := fun p q => by
      simp only [inverseImageOp_tmul, map_add, map_sum, Derivation.leibniz, smul_eq_mul, add_tmul,
        Finset.sum_add_distrib, mul_comm (c q _) (Ψ.der p b)]
      abel
    rw [key, key, Ψ.der_comm i j, add_comm (∑ l, (Ψ.der j b * c i l) ⊗ₜ[R] (Φ.op l • x)),
      Finset.sum_comm (γ := Fin n)]
    simp only [hsym i j, ← mul_smul, (Φ.op_commute _ _).eq, mul_right_comm b]

theorem inverseImageOp_rule (i : Fin m) (a : B) :
    inverseImageOp hchain hsmul i * Module.toAddMonoidEnd B (B ⊗[R] M) a =
      Module.toAddMonoidEnd B (B ⊗[R] M) a * inverseImageOp hchain hsmul i +
        Module.toAddMonoidEnd B (B ⊗[R] M) (Ψ.der i a) :=
  AddMonoidHom.ext fun z => by
    show inverseImageOp hchain hsmul i (a • z) =
      a • inverseImageOp hchain hsmul i z + Ψ.der i a • z
    induction z using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero, add_zero]
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]
      abel
    | tmul b x =>
      simp only [smul_tmul', smul_eq_mul, inverseImageOp_tmul, smul_add, Finset.smul_sum,
        Derivation.leibniz, add_tmul, mul_assoc, mul_comm b (Ψ.der i a)]
      abel

/-- The action of `E` on the inverse image. -/
def inverseImageAction : E →+* AddMonoid.End (B ⊗[R] M) :=
  Ψ.lift (Module.toAddMonoidEnd B (B ⊗[R] M)) (inverseImageOp hchain hsmul)
    (inverseImageOp_commute hchain hsym hsmul) (inverseImageOp_rule hchain hsmul)

theorem inverseImageAction_coeff (a : B) (z : B ⊗[R] M) :
    inverseImageAction hchain hsym hsmul (Ψ.coeff a) z = a • z := by
  rw [inverseImageAction, lift_coeff]
  rfl

theorem inverseImageAction_op (i : Fin m) (z : B ⊗[R] M) :
    inverseImageAction hchain hsym hsmul (Ψ.op i) z = inverseImageOp hchain hsmul i z := by
  rw [inverseImageAction, lift_op]

end DifferentialFrame
