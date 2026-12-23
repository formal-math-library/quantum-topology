/-
The vertices of torus localisation with marked points as integrals over spaces of curves.
-/
import Canon.Lemmas.FurtherNotions.VertexIntegral

/-!
# Vertices with marked points are integrals over the space of stable curves

A component of genus `g` contracted to a fixed point, with `m` nodes or discs of weights `z_j` and
`l` marked points, contributes in torus localisation the integral over `M̄_{g,m+l}` of the Euler
classes `Λ^∨(wᵢ)` of the twisted dual Hodge bundles, of the inverses of the classes `z_j - ψ_j` and
of powers of the cotangent line classes at the marked points.  The number
`markedVertexContribution`, computed by recursions, is this integral.

## Main results

* `Supplements.VertexIntegral.inverse_sub`: the inverse of `z - x` for a nilpotent `x`.
* `Supplements.VertexIntegral.markedVertexContribution_eq_integral`: the integral.
-/

open Finset FurtherTheory FurtherTheory.DeligneMumford GromovWitten StableMappingClass.Moduli
open StableMappingClass.Recon FurtherNotions.VertexIntegral

noncomputable section

namespace Supplements.VertexIntegral

open StableNodalCurve (Moduli IsHodgeClasses)

/-- The inverse of `z - x` is the finite geometric series for a number `z ≠ 0` and nilpotent `x`. -/
theorem inverse_sub {A : Type*} [Ring A] [Algebra ℂ A] {z : ℂ} (hz : z ≠ 0) {x : A} {N : ℕ}
    (hx : x ^ N = 0) :
    Ring.inverse (algebraMap ℂ A z - x) = ∑ k ∈ range N, z⁻¹ ^ (k + 1) • x ^ k := by
  have h : ∀ k, z • z⁻¹ ^ (k + 1) • x ^ k = z⁻¹ ^ k • x ^ k := fun k => by
    rw [smul_smul, pow_succ', mul_inv_cancel_left₀ hz]
  have e : ∑ k ∈ range N, (z⁻¹ ^ k • x ^ k - z⁻¹ ^ (k + 1) • x ^ (k + 1)) = 1 := by
    rw [sum_range_sub' fun k => z⁻¹ ^ k • x ^ k, hx]
    simp
  refine Ring.inverse_unit ⟨algebraMap ℂ A z - x, ∑ k ∈ range N, z⁻¹ ^ (k + 1) • x ^ k, ?_, ?_⟩
  · refine Eq.trans ?_ e
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sub_mul, ← Algebra.smul_def, h, mul_smul_comm, ← pow_succ']
  · refine Eq.trans ?_ e
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, h, smul_mul_assoc, ← pow_succ]

variable {g m l : ℕ}

/-- A sum of Hodge integrals over the exponents at the first `m` points, the others having fixed
exponents, is the integral of a product of sums of powers and of powers. -/
theorem sum_eq_integral (P : MvPolynomial ℕ ℂ) (N : ℕ) (a : Fin m → ℕ → ℂ) (b : Fin l → ℕ) :
    ∑ k : Fin m → Fin N, (∏ j, a j (k j)) *
        hodgeIntegral g ((univ.val.map fun j => (k j : ℕ)) + univ.val.map b) P =
      data.integral g (m + l) (MvPolynomial.aeval (hodgeFamily g (m + l)) P *
        (∏ j, ∑ k ∈ range N, a j k • evenPsi data (Fin.castAdd l j) ^ k) *
          ∏ i, evenPsi data (Fin.natAdd m i) ^ b i : evenRing (data.space g (m + l))) := by
  have e : ∀ j, ∑ k ∈ range N, a j k • evenPsi data (Fin.castAdd l j) ^ k =
      ∑ k : Fin N, a j k • evenPsi data (g := g) (Fin.castAdd l j) ^ (k : ℕ) := fun j =>
    (Fin.sum_univ_eq_sum_range (fun k => a j k • evenPsi data (Fin.castAdd l j) ^ k) N).symm
  simp only [e]
  rw [mul_assoc, mul_comm, prod_univ_sum, Fintype.piFinset_univ, sum_mul, sum_mul,
    AddSubmonoidClass.coe_finsetSum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  have hk : (univ.val.map fun j => (k j : ℕ)) + univ.val.map b =
      univ.val.map (Fin.append (fun j => (k j : ℕ)) b) := by
    rw [Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append]
    rfl
  rw [hk, hodgeIntegral_eq_integral_data, ← smul_eq_mul, ← map_smul, Fin.prod_univ_add]
  congr 1
  simp only [Fin.append_left, Fin.append_right]
  rw [prod_smul, smul_mul_assoc, smul_mul_assoc]
  rfl

/-- A stable vertex with marked points is a sum of Hodge integrals over the exponents at the nodes,
which may be taken as large as one likes. -/
theorem markedVertexContribution_eq_sum (h : 2 < 2 * g + (m + l)) (w : Fin 3 → ℂ) {z : Fin m → ℂ}
    (hz : ∀ j, z j ≠ 0) (b : Fin l → ℕ) : ∃ N, 3 * g + (m + l) ≤ N ∧
      markedVertexContribution g w z (univ.val.map b) = (∏ i, w i) ^ ((m : ℤ) - 1) *
        ∑ k : Fin m → Fin N, (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
          hodgeIntegral g ((univ.val.map fun j => (k j : ℕ)) + univ.val.map b)
            (∏ i, dualHodgePolynomial g (w i)) := by
  have hc : (univ.val.map b).card = l := by simp
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h0 : univ.val.map b = 0 := Multiset.card_eq_zero.1 hc
    refine ⟨3 * g + m + 1, by omega, ?_⟩
    rw [markedVertexContribution, if_pos h0, vertexContribution, if_neg (by omega),
      if_neg (by omega), mul_left_comm, mul_sum, h0]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← prod_mul_distrib, add_zero]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have := hz j
    rw [Nat.cast_one, one_pow, pow_succ _ ((k j : ℕ) + 1), inv_pow]
    field_simp
  · have h0 : univ.val.map b ≠ 0 := fun h => hl.ne' (by rw [← hc, h, Multiset.card_zero])
    refine ⟨3 * g + m + l, by omega, ?_⟩
    rw [markedVertexContribution, if_neg h0, if_neg (by rw [hc]; omega), hc]

/-- **A vertex with marked points is an integral over the space of stable curves.**  For tangent
weights `w`, flags of weights `z_j ≠ 0` and marked points with powers `b_i` of their cotangent line
classes it is `(w₀ w₁ w₂) ^ (m - 1) ∫ ∏ᵢ Λ^∨(wᵢ) ∏ᵢ ψ_(m+i)^(b_i) / ∏ⱼ (z_j - ψ_j)` over `M̄_{g,m+l}`,
with `Λ^∨(w) = ∑ₐ (-1)ᵃ λₐ w^(g-a)` for the Chern classes `λₐ` of the Hodge bundle. -/
theorem markedVertexContribution_eq_integral (h : 2 < 2 * g + (m + l))
    {c : ℕ → ComplexCohomology (Moduli g (m + l))} (hc : IsHodgeClasses c) (w : Fin 3 → ℂ)
    {z : Fin m → ℂ} (hz : ∀ j, z j ≠ 0) (b : Fin l → ℕ) :
    markedVertexContribution g w z (univ.val.map b) = (∏ i, w i) ^ ((m : ℤ) - 1) *
      DeligneMumford.integral g (m + l)
        ((List.ofFn fun i => ∑ a ∈ range (g + 1), ((-1) ^ a * w i ^ (g - a)) • c a).prod *
          (List.ofFn fun j => Ring.inverse
            (algebraMap ℂ _ (z j) - DeligneMumford.psi (Fin.castAdd l j))).prod *
          (List.ofFn fun i => DeligneMumford.psi (Fin.natAdd m i) ^ b i).prod) := by
  obtain rfl := funext ((isHodgeClasses_iff h).1 hc)
  obtain ⟨N, hN, e⟩ := markedVertexContribution_eq_sum h w hz b
  rw [e]
  congr 1
  refine (sum_eq_integral _ N (fun j k => (z j)⁻¹ ^ (k + 1)) b).trans ?_
  refine congrArg (data.integral g (m + l)) ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, map_prod, ← List.prod_ofFn, ← List.prod_ofFn,
    ← List.prod_ofFn, SubmonoidClass.coe_list_prod, SubmonoidClass.coe_list_prod,
    SubmonoidClass.coe_list_prod, List.map_ofFn, List.map_ofFn, List.map_ofFn]
  congr 4
  · funext i
    rw [Function.comp_apply, aeval_dualHodgePolynomial, AddSubmonoidClass.coe_finsetSum]
    rfl
  · funext j
    rw [Function.comp_apply, AddSubmonoidClass.coe_finsetSum,
      inverse_sub (hz j) (DeligneMumford.psi_pow_eq_zero (Fin.castAdd l j) (k := N) (by omega)),
      ← DeligneMumford.psiClass_data]
    rfl
  · funext i
    rw [← DeligneMumford.psiClass_data]
    rfl

end Supplements.VertexIntegral

end
