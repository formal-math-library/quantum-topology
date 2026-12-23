/-
The traces of the symmetries of finite order do not vanish.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.TorusCharacter
import Canon.Lemmas.StatementNotions.SmallHopf.TorusHom
import Canon.Lemmas.StatementNotions.TwistedTrace.FiniteOrder
import Canon.Lemmas.StatementNotions.TwistedTrace.SymmetryTrace

/-!
# The traces of the symmetries of finite order

The torus acts on the algebra `C` of a loop over a point through conjugation.  The trace of an
element of finite order prime to that of `q` is not zero: on the small quantum group it divides a
power of the order of `q` in the algebraic integers.

## Main results

* `StatementNotions.TwistedTrace.IsFibre.trace_ne_zero`
-/

open TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C}

omit hq in
/-- The powers of a symmetry are the symmetries of the powers. -/
theorem map_pow_eq_torusScale {c : Multiplicative Λ →* ℂˣ} {Θ : C →ₐ[ℂ] C}
    {V : FreeLusztigRep G ℂ q} {x : Module.End ℂ V.obj.V ⊗[ℂ] C}
    (hΘ : Algebra.TensorProduct.map (AlgHom.id ℂ _) Θ x =
      (torusScale c V ⊗ₜ[ℂ] 1) * x * (torusScale c⁻¹ V ⊗ₜ[ℂ] 1)) (k : ℕ) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) (Θ ^ k) x =
      (torusScale (c ^ k) V ⊗ₜ[ℂ] 1) * x * (torusScale (c ^ k)⁻¹ V ⊗ₜ[ℂ] 1) := by
  induction k with
  | zero =>
    have h : c ^ 0 = 1 := pow_zero c
    have h' : (1 : Multiplicative Λ →* ℂˣ)⁻¹ = 1 := inv_one (G := Multiplicative Λ →* ℂˣ)
    rw [h, h', torusScale_one, ← Algebra.TensorProduct.one_def, one_mul, mul_one, pow_zero]
    exact AlgHom.congr_fun Algebra.TensorProduct.map_id x
  | succ k ih =>
    have h : c ^ (k + 1) = c ^ k * c := pow_succ c k
    have h' : (c ^ k * c)⁻¹ = c⁻¹ * (c ^ k)⁻¹ := mul_inv_rev (c ^ k) c
    rw [h, h', pow_succ']
    refine (AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp Θ (Θ ^ k)) x).trans ?_
    have h1 (u v : Module.End ℂ V.obj.V) : (u * v) ⊗ₜ[ℂ] (1 : C) = (u ⊗ₜ 1) * (v ⊗ₜ 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp only [AlgHom.comp_apply, ih, map_mul, hΘ, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one, torusScale_mul, h1, mul_assoc]

/-- **The traces of the symmetries of finite order** prime to that of `q` do not vanish. -/
theorem IsFibre.trace_ne_zero (hX : IsFibre D π X) [FiniteDimensional ℂ C] [Nontrivial C]
    {c : Multiplicative Λ →* ℂˣ} {m : ℕ} (hm : 0 < m) (hmq : m.Coprime (orderOf q))
    (hcm : c ^ m = 1) {Θ : C →ₐ[ℂ] C}
    (hΘ : ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) Θ (X V) =
      (torusScale c V ⊗ₜ[ℂ] 1) * X V * (torusScale c⁻¹ V ⊗ₜ[ℂ] 1)) :
    LinearMap.trace ℂ C Θ.toLinearMap ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_torusHom (G := G) (q := q) c
  obtain ⟨n, hn⟩ := exists_trace_mul_eq G q
  have hφ' (k : ℕ) (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q) :
      rep V ((φ ^ k) h) * torusScale (c ^ k) V = torusScale (c ^ k) V * rep V h := by
    induction k generalizing h with
    | zero =>
      have h0 : c ^ 0 = 1 := pow_zero c
      rw [h0, torusScale_one, one_mul, mul_one]
      rfl
    | succ k ih =>
      have h0 : c ^ (k + 1) = c ^ k * c := pow_succ c k
      rw [h0, pow_succ, AlgHom.mul_apply, torusScale_mul, ← mul_assoc, ih, mul_assoc, mul_assoc]
      exact congrArg _ (hφ V h)
  have hf : Θ.toLinearMap ^ m = 1 := (map_pow AlgHom.toEnd Θ m).symm.trans
    (hX.linearMap_ext fun V => (map_pow_eq_torusScale (hΘ V) m).trans (by
      have h : (1 : Multiplicative Λ →* ℂˣ)⁻¹ = 1 := inv_one (G := Multiplicative Λ →* ℂˣ)
      rw [hcm, h, torusScale_one, ← Algebra.TensorProduct.one_def, one_mul, mul_one]
      exact (LinearMap.lTensor_id_apply _ _ _).symm))
  have key := trace_pow_ne_zero (n := n) hm hmq (p := φ.toLinearMap) hf (fun k => ?_)
    (fun k => ?_) 1
  · rwa [pow_one] at key
  · have h1 : Θ.toLinearMap ^ k = (Θ ^ k).toLinearMap := (map_pow AlgHom.toEnd Θ k).symm
    have h2 : φ.toLinearMap ^ k = (φ ^ k).toLinearMap := (map_pow AlgHom.toEnd φ k).symm
    rw [h1, h2]
    exact hX.trace_sq_eq (fun V => map_pow_eq_torusScale (hΘ V) k) (hφ' k)
  · have h2 : φ.toLinearMap ^ k = (φ ^ k).toLinearMap := (map_pow AlgHom.toEnd φ k).symm
    rw [h2]
    exact hn (c ^ k) m hm hmq ((pow_right_comm c k m).trans ((congrArg (· ^ k) hcm).trans
      (one_pow (M := Multiplicative Λ →* ℂˣ) k))) (φ ^ k) (hφ' k)

end StatementNotions.TwistedTrace

end
