/-
The strict y-ification and the tautological operators are determined by their values on `M`.
-/
import Canon.Soergel.Yification

/-!
# What determines the strict y-ification and the tautological operators

* `Soergel.TwistedAction.eq_yification_iff`: the strict y-ification is the only y-ification whose
  differential takes `1 ⊗ m` to `1 ⊗ d m + ∑ i, y i ⊗ ξ i m`.
* `Soergel.TwistedAction.eq_tautological_iff`: the tautological operator `F l` is the only operator
  with the commutators `[F l, y i] = h_{l-1}(x i, x' (σ i))` that takes `1 ⊗ m` to `1 ⊗ u l m`.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

section Operators

variable {k : Type} [CommRing k] {ι : Type} {V : Type} [AddCommGroup V] [Module k V]

/-- An operator on `k[y] ⊗ V` is determined by its commutators with the variables and its values
on `V`. -/
theorem eq_of_mul_coeffMulX {F G : Module.End k (MvPolynomial ι k ⊗[k] V)}
    {c : ι → Module.End k (MvPolynomial ι k ⊗[k] V)}
    (hF : ∀ i, F * coeffMulX V i = coeffMulX V i * F + c i)
    (hG : ∀ i, G * coeffMulX V i = coeffMulX V i * G + c i)
    (h1 : ∀ v, F (1 ⊗ₜ v) = G (1 ⊗ₜ v)) : F = G := by
  refine TensorProduct.ext' fun p v => ?_
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, h1]
  | add p q hp hq => rw [TensorProduct.add_tmul, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    have e : (p * X i) ⊗ₜ[k] v = coeffMulX V i (p ⊗ₜ v) := by
      rw [coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, mul_comm]
    have hF' := LinearMap.congr_fun (hF i) (p ⊗ₜ v)
    have hG' := LinearMap.congr_fun (hG i) (p ⊗ₜ v)
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply] at hF' hG'
    rw [e, hF', hG', hp]

/-- The commutator of `∑ i, g i ∂/∂y i + u` with a variable. -/
theorem extensionClass_mul_coeffMulX [Fintype ι] (g : ι → Module.End k V) (u : Module.End k V)
    (i : ι) : extensionClass id g u * coeffMulX V i =
      coeffMulX V i * extensionClass id g u + scalarEnd ι (g i) := by
  classical
  have hc (f : Module.End k V) : scalarEnd ι f * coeffMulX V i = coeffMulX V i * scalarEnd ι f :=
    (commute_coeffEnd_scalarEnd _ f).eq.symm
  have hj (j : ι) : coeffDeriv V j * scalarEnd ι (g j) * coeffMulX V i =
      coeffMulX V i * (coeffDeriv V j * scalarEnd ι (g j)) +
        if j = i then scalarEnd ι (g j) else 0 := by
    rw [mul_assoc, hc, ← mul_assoc, coeffDeriv_mul_coeffMulX, add_mul, mul_assoc]
    congr 1
    split_ifs <;> simp
  simp only [extensionClass, id_eq, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, hj, hc,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  abel

end Operators

namespace TwistedAction

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  {N : ℕ∞} (T : TwistedAction M σ N)

/-- **The strict y-ification** is the only y-ification whose differential is `d + ∑ i, y i ξ i` on
`M`. -/
theorem eq_yification_iff {Y : Yification M σ} :
    Y = T.yification ↔
      ∀ m : M.carrier, Y.D (1 ⊗ₜ m) = 1 ⊗ₜ M.d m + ∑ i, X i ⊗ₜ T.ξ i m := by
  have hT (m : M.carrier) : T.yification.D (1 ⊗ₜ m) = 1 ⊗ₜ M.d m + ∑ i, X i ⊗ₜ T.ξ i m := by
    simp [yification, extensionDifferential, scalarEnd_tmul, coeffMulX, coeffEnd_tmul]
  refine ⟨fun h => h ▸ hT, fun h => ?_⟩
  have hD : Y.D = T.yification.D :=
    eq_of_mul_coeffMulX (c := 0) (fun i => (Y.commute_y i).eq.symm.trans (add_zero _).symm)
      (fun i => (T.yification.commute_y i).eq.symm.trans (add_zero _).symm)
      fun m => (h m).trans (hT m).symm
  generalize T.yification = Z at hD
  cases Y
  cases Z
  congr

/-- **The tautological operator** is the only operator with the commutators of the source with the
variables `y i` and the value `u l` on `M`. -/
theorem eq_tautological_iff {l : ℕ} {F : Module.End k (MvPolynomial (Fin n) k ⊗[k] M.carrier)} :
    F = T.tautological l ↔
      (∀ i, F * coeffMulX M.carrier i = coeffMulX M.carrier i * F +
        scalarEnd (Fin n) (hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i)))) ∧
      ∀ m : M.carrier, F (1 ⊗ₜ m) = 1 ⊗ₜ T.u l m := by
  have h1 := extensionClass_mul_coeffMulX
    (fun i => hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i))) (T.u l)
  have h2 (m : M.carrier) : T.tautological l (1 ⊗ₜ m) = 1 ⊗ₜ T.u l m := by
    simp [tautological, extensionClass, scalarEnd_tmul, coeffDeriv, coeffEnd_tmul]
  exact ⟨fun h => h ▸ ⟨h1, h2⟩,
    fun h => eq_of_mul_coeffMulX h.1 h1 fun m => (h.2 m).trans (h2 m).symm⟩

end TwistedAction

end Soergel

end
