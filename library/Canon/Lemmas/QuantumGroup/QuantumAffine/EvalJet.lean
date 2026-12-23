/-
The first-order deformation of the evaluation module of quantum affine sl(2).
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Data.Matrix.Block

/-!
# The self-extension of an evaluation module

The matrices of the evaluation module are differentiable functions of its parameter. The pair of
a matrix and its derivative gives a four-dimensional self-extension of the evaluation module, on
which the Cartan–Drinfeld elements are not semisimple.
-/

namespace QuantumGroup

namespace QuantumAffine

open Matrix Filter Topology

variable {C : CartanDatum (Fin 1)} {q : ℂˣ} (a : ℂˣ)
  (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0)

/-- An entry of the matrix of an element, as a function of the parameter. -/
noncomputable def evalEntry (z : QuantumAffine C q) (i j : Fin 2) (b : ℂ) : ℂ :=
  if hb : b = 0 then 0 else evalRep C q (Units.mk0 b hb) hv z i j

/-- At the parameter itself the entry is that of the evaluation module. -/
@[simp]
theorem evalEntry_coe (z : QuantumAffine C q) (i j : Fin 2) :
    evalEntry hv z i j a = evalRep C q a hv z i j := by
  simp [evalEntry]

/-- Near a nonzero parameter an entry is computed by any formula valid at nonzero parameters. -/
theorem evalEntry_eventuallyEq (z : QuantumAffine C q) (i j : Fin 2) {f : ℂ → ℂ}
    (h : ∀ b : ℂˣ, evalRep C q b hv z i j = f b) :
    evalEntry hv z i j =ᶠ[𝓝 (a : ℂ)] f := by
  filter_upwards [isOpen_ne.mem_nhds a.ne_zero] with b hb
  rw [evalEntry, dif_neg hb]
  exact h (Units.mk0 b hb)

/-- The entry of a product. -/
theorem evalEntry_mul (z w : QuantumAffine C q) (i j : Fin 2) :
    evalEntry hv (z * w) i j = fun b => ∑ k, evalEntry hv z i k b * evalEntry hv w k j b := by
  funext b
  by_cases hb : b = 0 <;> simp [evalEntry, hb, Matrix.mul_apply]

/-- The entry of a sum. -/
theorem evalEntry_add (z w : QuantumAffine C q) (i j : Fin 2) :
    evalEntry hv (z + w) i j = fun b => evalEntry hv z i j b + evalEntry hv w i j b := by
  funext b
  by_cases hb : b = 0 <;> simp [evalEntry, hb]

/-- The matrix entries are differentiable functions of the parameter. -/
theorem differentiableAt_evalEntry (z : QuantumAffine C q) (i j : Fin 2) :
    DifferentiableAt ℂ (evalEntry hv z i j) a := by
  obtain ⟨u, rfl⟩ := mk_surjective z
  induction u using FreeAlgebra.induction generalizing i j with
  | grade0 r =>
    refine (differentiableAt_const (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) r i j)).congr_of_eventuallyEq
      (evalEntry_eventuallyEq a hv _ i j fun b => ?_)
    rw [AlgHom.commutes, AlgHom.commutes]
  | grade1 g =>
    have hz : ∀ r : ℤ, DifferentiableAt ℂ (fun b : ℂ => b ^ r) (a : ℂ) := fun r =>
      differentiableAt_zpow.2 (Or.inl a.ne_zero)
    rcases g with ⟨s, l, r⟩ | ⟨l, r⟩ | ⟨s, l⟩ | t
    · refine ((hz r).mul_const ((if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0] :
          Matrix (Fin 2) (Fin 2) ℂ) i j)).congr_of_eventuallyEq
        (evalEntry_eventuallyEq a hv _ i j fun b => ?_)
      simp [evalRep, evalGen]
    · refine (((hz r).const_mul (((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q 0) r)).mul_const
          (Matrix.diagonal ![((qPow C q 0 ^ (-(r : ℤ)) : ℂˣ) : ℂ),
            -((qPow C q 0 ^ (r : ℤ) : ℂˣ) : ℂ)] i j)).congr_of_eventuallyEq
        (evalEntry_eventuallyEq a hv _ i j fun b => ?_)
      simp [evalRep, evalGen]
    · refine (differentiableAt_const (evalGen C q a (.inr (.inr (.inl (s, l)))) i j)).congr_of_eventuallyEq
        (evalEntry_eventuallyEq a hv _ i j fun b => ?_)
      simp [evalRep, evalGen]
    · refine (differentiableAt_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).congr_of_eventuallyEq
        (evalEntry_eventuallyEq a hv _ i j fun b => ?_)
      simp [evalRep, evalGen]
  | mul u w hu hw =>
    rw [map_mul, evalEntry_mul]
    exact DifferentiableAt.fun_sum fun k _ => (hu i k).mul (hw k j)
  | add u w hu hw =>
    rw [map_add, evalEntry_add]
    exact (hu i j).add (hw i j)

/-- The derivative of the matrix of an element in the parameter. -/
noncomputable def evalDeriv (z : QuantumAffine C q) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => deriv (evalEntry hv z i j) a

/-- The derivative obeys the Leibniz rule. -/
theorem evalDeriv_mul (z w : QuantumAffine C q) :
    evalDeriv a hv (z * w) =
      evalDeriv a hv z * evalRep C q a hv w + evalRep C q a hv z * evalDeriv a hv w := by
  ext i j
  have hz := fun k => differentiableAt_evalEntry a hv z i k
  have hw := fun k => differentiableAt_evalEntry a hv w k j
  simp only [Matrix.add_apply, Matrix.mul_apply, evalDeriv, Matrix.of_apply, evalEntry_mul,
    ← Finset.sum_add_distrib]
  rw [(HasDerivAt.fun_sum fun k _ => (hz k).hasDerivAt.fun_mul (hw k).hasDerivAt).deriv]
  simp

/-- The derivative of a scalar vanishes. -/
theorem evalDeriv_algebraMap (r : ℂ) :
    evalDeriv a hv (algebraMap ℂ (QuantumAffine C q) r) = 0 := by
  ext i j
  rw [evalDeriv, Matrix.of_apply,
    (evalEntry_eventuallyEq a hv _ i j (f := fun _ => algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) r i j)
      fun b => by rw [AlgHom.commutes]).deriv_eq]
  simp

variable (C q) in
/-- The self-extension of the evaluation module by its derivative in the parameter. -/
noncomputable def evalJet : QuantumAffine C q →ₐ[ℂ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ where
  toFun z := fromBlocks (evalRep C q a hv z) (evalDeriv a hv z) 0 (evalRep C q a hv z)
  map_one' := by
    have h := evalDeriv_algebraMap a hv 1
    rw [map_one] at h
    simp [h, fromBlocks_one]
  map_mul' z w := by
    simp [fromBlocks_multiply, evalDeriv_mul, add_comm]
  map_zero' := by
    have h := evalDeriv_algebraMap a hv 0
    rw [map_zero] at h
    simp [h]
  map_add' z w := by
    have h : evalDeriv a hv (z + w) = evalDeriv a hv z + evalDeriv a hv w := by
      ext i j
      rw [evalDeriv, Matrix.of_apply, evalEntry_add,
        deriv_fun_add (differentiableAt_evalEntry a hv z i j) (differentiableAt_evalEntry a hv w i j)]
      rfl
    simp [fromBlocks_add, h]
  commutes' r := by
    rw [evalDeriv_algebraMap]
    simp [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul]

variable (C q) in
/-- The self-extension on `Fin 2 ⊕ Fin 2 → ℂ`. -/
noncomputable def evalJetEnd : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (Fin 2 ⊕ Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2 ⊕ Fin 2)).toAlgHom.comp (evalJet C q a hv)

/-- The matrix of `φ^s_{0,sn}` on the evaluation module is diagonal. -/
theorem evalRep_phi_offDiag (s : ℤˣ) (n : ℕ) (i j : Fin 2) (h : i ≠ j) (b : ℂˣ) :
    evalRep C q b hv (phi C q s 0 ((s : ℤ) * n)) i j = 0 := by
  rw [evalRep, phi, lift_mk, eval_freePhi]
  split_ifs <;> simp [evalGen, Matrix.diagonal_apply_ne _ h]

/-- The derivative of `φ^s_{0,sn}` is diagonal. -/
theorem evalDeriv_phi_offDiag (s : ℤˣ) (n : ℕ) (i j : Fin 2) (h : i ≠ j) :
    evalDeriv a hv (phi C q s 0 ((s : ℤ) * n)) i j = 0 := by
  rw [evalDeriv, Matrix.of_apply,
    (evalEntry_eventuallyEq a hv _ i j (f := fun _ => 0) fun b =>
      evalRep_phi_offDiag hv s n i j h b).deriv_eq, deriv_const]

/-- The derivative of `φ^+_{0,1}` at the first basis vector. -/
theorem evalDeriv_phi_one :
    evalDeriv a hv (phi C q 1 0 1) 0 0 = (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) := by
  rw [evalDeriv, Matrix.of_apply,
    (evalEntry_eventuallyEq a hv _ 0 0
      (f := fun b => ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * b) fun b => by
        rw [evalRep, phi, lift_mk, eval_freePhi]
        simp).deriv_eq]
  simp

end QuantumAffine

end QuantumGroup
