/-
Values of the quantum invariants of the unknot over the rational functions, as Laurent
polynomials.
-/
import Canon.Lemmas.QHolonomic.RatFuncScalars
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.QuantumInvariant.LinkValueLimit
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.Sl2AdjointBraiding
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Laurent polynomial values of the quantum invariant of the unknot

The quantum invariants of a coloured framed link over the field `ℚ(X)`, with the variable `X` for
the unit `s`, are values at `X` of Laurent polynomials with integer coefficients.  This file
proves that the substitution `ℤ[T;T⁻¹] → ℚ(X)`, `T ↦ X`, is injective, and gives the Laurent
polynomials of the unknot with any framing for the modules of quantum `sl₂`:
`T ^ (f k (k + 2)) (T ^ (-2 k) + T ^ (-2 k + 4) + ⋯ + T ^ (2 k))` for the framing `f` and the
module `V_k` of dimension `k + 1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup CartanDatum LaurentPolynomial

/-- The substitution of the variable `X` of `ℚ(X)` for `T` in Laurent polynomials with integer
coefficients is injective. -/
theorem eval₂_ratFuncX_injective :
    Function.Injective (eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)) := by
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)).toAlgebra
  exact QHolonomic.algebraMap_injective_of_T (N := 1) one_ne_zero
    (by rw [RingHom.algebraMap_toAlgebra, eval₂_T, zpow_one, Units.val_mk0, pow_one])

/-- The scalar `D (λ, λ + 2ρ)` of the module `V_k` of quantum `sl₂` is `k (k + 2)`. -/
theorem scaledCasimir_typeA_one (k : ℤ) :
    IsKnotValue.scaledCasimir (typeA 1) (fun _ => k) = k * (k + 2) := by
  have hρ : (typeA 1).rho 0 = 1 := by simp [rho]
  rw [IsKnotValue.scaledCasimir, scaledWeightForm_typeA_one_eq]
  simp [hρ]

/-- The unknot with the framing `f` coloured by the module `V_k` of quantum `sl₂` has the value
`s ^ (f k (k + 2)) [k + 1]`, where `[k + 1] = v ^ (-k) + v ^ (-k + 2) + ⋯ + v ^ k` with
`v = s ^ 2`. -/
theorem isLinkValue_unknot_typeA_one_colour_framing {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (k : ℕ) (f : ℤ) :
    IsLinkValue (typeA 1) s
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => (k : ℤ))
      (((s ^ (f * ((k : ℤ) * (k + 2))) : Kˣ) : K) *
        ∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : Kˣ) : K)) := by
  have h := (isLinkValue_unknot_typeA_one_colour s hs isLongestWord_typeA_one k).update_framing
    0 f
  have hf : Function.update (fun _ : Fin 1 => (0 : ℤ)) 0 (0 + f) = fun _ => f := by
    funext c
    rw [Subsingleton.elim c 0, Function.update_self, zero_add]
  rw [scaledCasimir_typeA_one, ← zpow_mul, mul_comm _ f] at h
  simp only [hf] at h
  exact h

/-- Over `ℚ(X)`, with the variable `X` for `s`, the unknot with the framing `f` coloured by the
module `V_k` of quantum `sl₂` has the value at `T = X` of the Laurent polynomial
`T ^ (f k (k + 2)) (T ^ (-2 k) + T ^ (-2 k + 4) + ⋯ + T ^ (2 k))`. -/
theorem isLinkValue_unknot_typeA_one_eval₂ (k : ℕ) (f : ℤ) :
    IsLinkValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ _ => (k : ℤ))
      (eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (T (f * ((k : ℤ) * (k + 2))) * ∑ j ∈ Finset.range (k + 1), T (2 * (2 * (j : ℤ) - k)))) := by
  have h := isLinkValue_unknot_typeA_one_colour_framing
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) not_isOfFinOrder_ratFuncX k f
  rw [map_mul, map_sum, eval₂_T]
  simp only [eval₂_T]
  exact h

/-- The value at `T = X` of a Laurent polynomial with integer coefficients lies in the ring of
Laurent polynomials inside `ℚ(X)`, and its value at `X = 1` is the value of the Laurent polynomial
at `T = 1`. -/
theorem eval₂_mem_laurentRing_and_eval_one (p : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p ∈
        laurentRing ℚ ∧
      RatFunc.eval (RingHom.id ℚ) 1
          (eval₂ (Int.castRingHom (RatFunc ℚ))
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p) =
        eval₂ (Int.castRingHom ℚ) 1 p := by
  have hX : ∀ n : ℤ, laurentEval (1 : ℚ) one_ne_zero ⟨(RatFunc.X : RatFunc ℚ) ^ n,
      zpow_mem_laurentRing n⟩ = 1 := by
    have h1 : laurentEval (1 : ℚ) one_ne_zero ⟨(RatFunc.X : RatFunc ℚ) ^ (1 : ℤ),
        zpow_mem_laurentRing 1⟩ = 1 := by
      rw [laurentEval_apply]
      simp
    have hnat : ∀ d : ℕ, laurentEval (1 : ℚ) one_ne_zero ⟨(RatFunc.X : RatFunc ℚ) ^ (d : ℤ),
        zpow_mem_laurentRing d⟩ = 1 := fun d => by
      have hd : (⟨(RatFunc.X : RatFunc ℚ) ^ (d : ℤ), zpow_mem_laurentRing d⟩ : laurentRing ℚ) =
          ⟨(RatFunc.X : RatFunc ℚ) ^ (1 : ℤ), zpow_mem_laurentRing 1⟩ ^ d :=
        Subtype.ext (by simp)
      rw [hd, map_pow, h1, one_pow]
    intro n
    obtain ⟨d, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hnat d
    · have hmul : (⟨(RatFunc.X : RatFunc ℚ) ^ (-(d : ℤ)), zpow_mem_laurentRing _⟩ : laurentRing ℚ) *
          ⟨(RatFunc.X : RatFunc ℚ) ^ (d : ℤ), zpow_mem_laurentRing d⟩ = 1 :=
        Subtype.ext (by
          have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
          simp [zpow_neg, hX0])
      have h2 := congrArg (laurentEval (1 : ℚ) one_ne_zero) hmul
      rwa [map_mul, hnat d, mul_one, map_one] at h2
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact Subring.add_mem _ hp.1 hq.1, ?_⟩
    rw [map_add, map_add, RatFunc.eval_add _ _ (eval₂_denom_ne_zero_of_mem_laurentRing hp.1 one_ne_zero)
      (eval₂_denom_ne_zero_of_mem_laurentRing hq.1 one_ne_zero), hp.2, hq.2]
  | C_mul_T n a =>
    have hmem : ((a : ℤ) : RatFunc ℚ) ∈ laurentRing ℚ := intCast_mem _ a
    have h1 : eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (C a * T n) =
        ((a : ℤ) : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ) ^ n := by
      rw [eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      rfl
    refine ⟨by rw [h1]; exact Subring.mul_mem _ hmem (zpow_mem_laurentRing n), ?_⟩
    have h2 := map_mul (laurentEval (1 : ℚ) one_ne_zero) ⟨((a : ℤ) : RatFunc ℚ), hmem⟩
      ⟨(RatFunc.X : RatFunc ℚ) ^ n, zpow_mem_laurentRing n⟩
    rw [hX n, mul_one, laurentEval_apply, laurentEval_apply] at h2
    rw [h1]
    simp only [Subring.coe_mul] at h2
    rw [h2, eval₂_C_mul_T, ← map_intCast (RatFunc.C : ℚ →+* RatFunc ℚ) a, RatFunc.eval_C]
    simp

end QuantumInvariant
