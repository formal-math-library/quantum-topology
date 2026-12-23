/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.YangianHighestWeight
import Canon.Lemmas.QuantumGroup.GTL.EigenvalueZeros
import Canon.Lemmas.QuantumGroup.GTL.InverseUnit
import Canon.Lemmas.QuantumGroup.GTL.MatrixPoles
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.QuantumGroup.GTL.RaisedEigenvector

/-!
# The poles of a simple Yangian module and the roots of its Drinfeld polynomials

Let `S` be a set of complex numbers with `S ± ħ/2 ⊆ S`.  The currents of a simple module over the
Yangian, and the inverses of the `ξ_i(u)`, have all their poles in `S` exactly when the Drinfeld
polynomials have their roots there.

The vectors on which the `ξ_i(u)` and the `x^-_i(u)` have their poles in `S` form a space that the
lowering elements keep, by the exchange relations.  A highest weight vector `v` belongs to it: the
Drinfeld polynomial `P_i` annihilates the sequence `x^-_{i,r} v`, as the raising elements kill the
result, which has a lower weight.

## Main results

* `QuantumGroup.Yangian.poleSet_subset_of_eigenvalueZerosPoles`: with the zeros and poles of the
  eigenvalues all poles lie in a set.
* `QuantumGroup.Yangian.poleSet_subset_iff_forall_isRoot`: the criterion by Drinfeld polynomials.
-/

noncomputable section

open LinearRecurrence Polynomial

universe v

namespace QuantumGroup

namespace GTL

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The vectors on which a current has its poles in `S`. -/
def regularPart (S : Set ℂ) (A : ℂ[X] →ₗ[ℂ] Module.End ℂ M) : Submodule ℂ M where
  carrier := {v | ∃ g : ℂ[X], g ≠ 0 ∧ (∀ a, g.IsRoot a → a ∈ S) ∧ ∀ f, A (g * f) v = 0}
  zero_mem' := ⟨1, one_ne_zero, by simp, by simp⟩
  add_mem' := by
    rintro v w ⟨g, hg, hgS, hv⟩ ⟨k, hk, hkS, hw⟩
    refine ⟨g * k, mul_ne_zero hg hk, fun a ha => ?_, fun f => ?_⟩
    · exact (root_mul.1 ha).elim (hgS a) (hkS a)
    · rw [map_add, mul_assoc, hv, mul_left_comm, hw, add_zero]
  smul_mem' := by
    rintro c v ⟨g, hg, hgS, hv⟩
    exact ⟨g, hg, hgS, fun f => by rw [map_smul, hv, smul_zero]⟩

/-- A current keeps the vectors on which it and another current have their poles in a stable
set. -/
theorem apply_mem_regularPart {A B : ℂ[X] →ₗ[ℂ] Module.End ℂ M} {e : ℂ} (h : Exchanges e A B)
    {S : Set ℂ} (hS : ∀ z, z + e ∈ S → z ∈ S) {v : M} (hA : v ∈ regularPart S A)
    (hB : v ∈ regularPart S B) (g : ℂ[X]) : B g v ∈ regularPart S A := by
  obtain ⟨f₀, hf₀, hf₀S, hf₀v⟩ := hA
  obtain ⟨k, hk, hkS, hkv⟩ := hB
  refine ⟨k.comp (X + C e) * f₀, mul_ne_zero (fun h0 => hk ?_) hf₀, fun a ha => ?_, fun f => ?_⟩
  · have := congrArg (fun p => p.comp (X - C e)) h0
    simpa [comp_assoc] using this
  · refine (root_mul.1 ha).elim (fun h1 => hS a (hkS _ ?_)) (hf₀S a)
    simpa [IsRoot] using h1
  · have := h.comp_sub_mem (U := ⊥) (f₀ := f₀) (g₀ := 1) (v := v)
      (fun f g => by simp [hf₀v]) k f g
    simpa [hkv, mul_assoc] using this

/-- A polynomial in the coefficients of a current on a vector that they multiply by numbers. -/
theorem evalSeq_apply_of_forall {a : ℕ → Module.End ℂ M} {γ : ℕ → ℂ} {v : M}
    (h : ∀ r, a r v = γ r • v) (f : ℂ[X]) : evalSeq a f v = evalSeq γ f • v := by
  have h1 := map_evalSeq (LinearMap.applyₗ v : Module.End ℂ M →ₗ[ℂ] M) a f
  have h2 := map_evalSeq (LinearMap.toSpanSingleton ℂ M v) γ f
  simp only [LinearMap.applyₗ_apply_apply, LinearMap.toSpanSingleton_apply] at h1 h2
  rw [h1, h2]
  simp only [h]

/-- The sequence without its first terms. -/
theorem evalSeq_add_left (c : ℕ → M) (s : ℕ) (f : ℂ[X]) :
    evalSeq (fun r => c (s + r)) f = evalSeq c (X ^ s * f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, mul_add, map_add, hf, hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, evalSeq_X_pow, evalSeq_X_pow]

end GTL

open GTL

namespace Yangian

/-- A Drinfeld polynomial annihilates the sequence of the eigenvalues. -/
theorem IsDrinfeldPolynomial.evalSeq_mul_eq_zero {ħ d : ℂ} {c : ℕ → ℂ} {P : ℂ[X]}
    (h : IsDrinfeldPolynomial ħ d c P) (hħ : ħ ≠ 0) (f : ℂ[X]) : evalSeq c (P * f) = 0 := by
  rw [mul_comm]
  revert f
  rw [← isGeneratingPoly_iff]
  intro i
  have h1 := congrArg (PowerSeries.coeff (P.natDegree + 1 + i)) h.2
  have h2 : (P.comp (X + C (d * ħ))).reverse.coeff (P.natDegree + 1 + i) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt ?_)
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    omega
  have h3 : evalSeq c (X ^ i * P) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * c (j + i) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← pow_add, ← smul_eq_C_mul, map_smul, evalSeq_X_pow, smul_eq_mul, add_comm i]
  rw [Polynomial.coeff_coe, h2, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_subset
      (Finset.range_subset_range.2 (show P.natDegree + 1 ≤ (P.natDegree + 1 + i).succ by omega))
      fun k _ hk => ?_, ← Finset.sum_range_reflect] at h1
  · rw [← evalSeq_apply, h3]
    refine (mul_right_injective₀ hħ) ?_
    simp only [mul_zero, Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show P.natDegree + 1 - 1 - j = P.natDegree - j by omega, Polynomial.coeff_coe,
      coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj', PowerSeries.coeff_mk,
      show P.natDegree + 1 + i - (P.natDegree - j) = j + i + 1 by omega,
      if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    ring
  · rw [Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt, zero_mul]
    refine (reverse_natDegree_le _).trans_lt ?_
    simpa using hk

/-- A stable set contains a number when it contains its sum with a multiple of `ħ / 2`. -/
theorem mem_of_add_intCast_mul_mem {ħ : ℂ} {S : Set ℂ}
    (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S) {z : ℂ} (n : ℤ) (hz : z + n * (ħ / 2) ∈ S) :
    z ∈ S := by
  induction n using Int.induction_on with
  | zero => simpa using hz
  | succ n ih =>
    refine ih ?_
    convert (hS _ hz).2 using 1
    push_cast
    ring
  | pred n ih =>
    refine ih ?_
    convert (hS _ hz).1 using 1
    push_cast
    ring

/-- If a stable set contains the poles of `P (u + d ħ) / P u`, it contains the roots of `P`: a root
outside it would give infinitely many. -/
theorem IsDrinfeldPolynomial.mem_of_isRoot {ħ : ℂ} (hħ : ħ ≠ 0) {S : Set ℂ}
    (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S) {d : ℕ} (hd : 0 < d) {γ : ℕ → ℂ} {D : ℂ[X]}
    (hD : IsDrinfeldPolynomial ħ d γ D) {P : Finset ℂ} {K : ℕ} (hP : IsAdapted γ P K)
    (hPS : (P : Set ℂ) ⊆ S) {a : ℂ} (ha : D.IsRoot a) : a ∈ S := by
  by_contra haS
  have hnot : ∀ n : ℕ, a + n * (d * ħ) ∉ P := fun n hn => by
    refine haS (mem_of_add_intCast_mul_mem hS (2 * n * d) ?_)
    convert hPS (Finset.mem_coe.2 hn) using 1
    push_cast
    ring
  have hroot : ∀ n : ℕ, D.IsRoot (a + n * (d * ħ)) := fun n => by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [IsRoot, show a + (n + 1 : ℕ) * (d * ħ) = a + n * (d * ħ) + d * ħ by push_cast; ring,
        ← one_add_value_mul_eval hD hP (hnot n), ih.eq_zero, mul_zero]
  refine hD.1.ne_zero (eq_zero_of_infinite_isRoot D (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (f := fun n : ℕ => a + n * (d * ħ)) fun m n hmn => ?_)))
  · rintro _ ⟨n, rfl⟩
    exact hroot n
  · simpa [hħ, hd.ne'] using hmn

variable {I : Type} [Fintype I] {C : CartanDatum I} {ħ : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] {S : Set ℂ}

/-- A set that contains the zeros and poles of the eigenvalues of the `ξ_i(u)` contains the poles
of all `ξ_i(u)`, of their inverses and of the `x^±_i(u)`. -/
theorem poleSet_subset_of_eigenvalueZerosPoles (hħ : ħ ≠ 0)
    (h : eigenvalueZerosPoles C ħ V ⊆ S) : poleSet C ħ V ⊆ S := by
  obtain ⟨P, K, hP, he⟩ := exists_isPoleBound
    (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V)
  have hx : ∀ s i, xPoles C ħ V s i ⊆ S := fun s i z hz => by
    rw [xPoles, RationalSeries.poles_const_smul hħ] at hz
    exact h (eigenSet_subset_eigenvalueZerosPoles hħ i (hP.poles_xSeq_subset_eigenSet hħ s i hz))
  have hxi : ∀ i, xiPoles C ħ V i ⊆ S := fun i z hz => by
    have hz' : z ∈ ComparisonTheorems.YangianSpectrum.eigenvaluePoles C ħ V := by
      rw [eigenvaluePoles_eq_iUnion_xiPoles]
      exact Set.mem_iUnion.2 ⟨i, hz⟩
    obtain ⟨j, γ, v, hv, hγ, hz''⟩ := hz'
    exact h ⟨j, γ, v, hv, hγ, Or.inl hz''⟩
  refine Set.iUnion_subset fun i => Set.union_subset (Set.union_subset (hxi i) fun z hz => ?_)
    (Set.iUnion_subset fun s => hx s i)
  by_contra hzS
  have hzP : z ∉ P i := fun hm => by
    have : z ∈ (P i : Set ℂ) := hm
    rw [he i, Set.mem_iUnion] at this
    obtain ⟨s, hs⟩ := this
    exact hzS (hx s i (by rw [xPoles, RationalSeries.poles_const_smul hħ]; exact hs))
  have hnot : ¬ IsUnit (xiField C ħ V i z) := fun hu =>
    (isUnit_xiField_iff_notMem_poles hħ i fun hm => hzS (hxi i hm)).1 hu hz
  set R := GTL.resolvent (P i) K z
  have hval : RationalSeries.value (xiOp C ħ V i) z = evalSeq (xiOp C ħ V i) R :=
    (hP.xiSeq_adapted i).value_eq hzP
  have hcomm : ∀ r s, Commute (xiOp C ħ V i r) (xiOp C ħ V i s) := fun r s =>
    xiSeq_commute (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) i i r s
  -- where `ξ_i(u)` is not invertible, an eigenvalue vanishes
  obtain ⟨v, hv, hv0, hev⟩ := exists_jointEigenvector (xiOp C ħ V i) hcomm
    (LinearMap.ker (xiField C ħ V i z))
    (fun hb => hnot ((LinearMap.isUnit_iff_ker_eq_bot _).2 hb))
    (fun r w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      have hc : Commute (xiField C ħ V i z) (xiOp C ħ V i r) := by
        rw [xiField, hval]
        refine (Commute.one_left _).add_left (Commute.smul_left ?_ ħ)
        have h1 := map_evalSeq (LinearMap.mulRight ℂ (xiOp C ħ V i r)) (xiOp C ħ V i) R
        have h2 := map_evalSeq (LinearMap.mulLeft ℂ (xiOp C ħ V i r)) (xiOp C ħ V i) R
        simp only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at h1 h2
        rw [Commute, SemiconjBy, h1, h2]
        simp only [(hcomm _ r).eq]
      rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, hw, map_zero])
  choose γ hγ using hev
  have had : IsAdapted γ (P i) K := fun g => smul_left_injective ℂ hv0 (by
    change evalSeq γ _ • v = (0 : ℂ) • v
    rw [← evalSeq_apply_of_forall hγ,
      show evalSeq (xiOp C ħ V i) (g * polesPoly (P i) K) = 0 from hP.xiSeq_adapted i g,
      LinearMap.zero_apply, zero_smul])
  refine hzS (h ⟨i, γ, v, hv0, hγ, Or.inr (smul_left_injective ℂ hv0 ?_)⟩)
  have hv' : xiField C ħ V i z v = 0 := hv
  rw [xiField, hval, LinearMap.add_apply, LinearMap.smul_apply, evalSeq_apply_of_forall hγ] at hv'
  change (1 + ħ * _) • v = (0 : ℂ) • v
  rw [had.value_eq hzP, zero_smul, add_smul, one_smul, mul_smul]
  exact hv'

variable [IsSimpleModule (Yangian C ħ) V]

/-- In a simple module a vector of another weight that the raising elements kill is zero. -/
theorem IsHighestWeightVector.eq_zero_of_raise (hC : C.IsFiniteType) {c : I → ℕ → ℂ} {v : V}
    (hv : IsHighestWeightVector C ħ c v) {i : I} {μ : ℂ} (hμ : μ ≠ c i 0) {w : V}
    (hw : ∀ j s, x C ħ true j s • w = 0) (hwμ : xi C ħ i 0 • w = μ • w) : w = 0 := by
  classical
  by_contra hw0
  set ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  set K : Submodule ℂ V := (⨅ j, ⨅ s, LinearMap.ker (xOp C ħ V true j s)) ⊓
    (xiOp C ħ V i 0).eigenspace μ
  have hK : ∀ u, u ∈ K ↔ (∀ j s, xOp C ħ V true j s u = 0) ∧ xiOp C ħ V i 0 u = μ • u := by
    intro u
    simp [K, Submodule.mem_iInf]
  obtain ⟨u, hu, hu0, hev⟩ := exists_jointEigenvector (fun p : I × ℕ => xiOp C ħ V p.1 p.2)
    (fun p p' => xiSeq_commute ρ p.1 p'.1 p.2 p'.2) K
    ((Submodule.ne_bot_iff _).2 ⟨w, (hK w).2 ⟨hw, hwμ⟩, hw0⟩) (fun ⟨k, r⟩ u hu => by
      rw [hK] at hu ⊢
      have hx : ∀ j s, xSeq ρ true j s u = 0 := hu.1
      refine ⟨fun j s => ?_, ?_⟩
      · change xSeq ρ true j s (xiSeq ρ k r u) = 0
        induction r generalizing s with
        | zero => simpa [hx] using (LinearMap.congr_fun (xiSeq_zero_mul_xSeq ρ true k j s) u).symm
        | succ r ih =>
          simpa [hx, ih] using (LinearMap.congr_fun (xiSeq_exchange ρ true k j r s) u).symm
      · refine (LinearMap.congr_fun (xiSeq_commute ρ i k 0 r).eq u).trans ?_
        rw [Module.End.mul_apply, show xiSeq ρ i 0 u = μ • u from hu.2, map_smul]
        rfl)
  choose c' hc' using hev
  have hu' : IsHighestWeightVector C ħ (fun k r => c' (k, r)) u :=
    ⟨hu0, ((hK u).1 hu).1, fun k r => hc' (k, r), IsSimpleModule.span_singleton_eq_top _ hu0⟩
  refine hμ (smul_left_injective ℂ hu0 (((hK u).1 hu).2.symm.trans ?_))
  rw [← (Checks.YangianHighestWeight.eq_smul_of_isHighestWeightVector hC hv hu').2]
  exact hc' (i, 0)

/-- If the Drinfeld polynomials of a simple module have their roots in a stable set, the eigenvalues
of the `ξ_i(u)` have their poles there. -/
theorem HasDrinfeldPolynomials.eigenvaluePoles_subset (hC : C.IsFiniteType) {D : I → ℂ[X]}
    (hD : HasDrinfeldPolynomials C ħ V D) (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S)
    (hDS : ∀ i a, (D i).IsRoot a → a ∈ S) :
    ComparisonTheorems.YangianSpectrum.eigenvaluePoles C ħ V ⊆ S := by
  classical
  obtain ⟨hħ, c, v, hv, hP⟩ := hD
  set ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  have hv1 : ∀ i, v ∈ regularPart S (evalSeq (xiOp C ħ V i)) := fun i =>
    ⟨D i, (hP i).1.ne_zero, hDS i, fun f => by
      rw [evalSeq_apply_of_forall (hv.2.2.1 i), (hP i).evalSeq_mul_eq_zero hħ, zero_smul]⟩
  have hap : ∀ i (f : ℂ[X]), evalSeq (xOp C ħ V false i) f v =
      evalSeq (fun r => x C ħ false i r • v) f := fun i f =>
    map_evalSeq (LinearMap.applyₗ v : Module.End ℂ V →ₗ[ℂ] V) (xOp C ħ V false i) f
  have hv2 : ∀ i, v ∈ regularPart S (evalSeq (xOp C ħ V false i)) := fun i =>
    ⟨D i, (hP i).1.ne_zero, hDS i, fun f => by
      refine hv.eq_zero_of_raise hC (i := i) (μ := c i 0 - C.pairing i i) ?_ (fun j s => ?_) ?_
      · have : (C.pairing i i : ℂ) ≠ 0 := by
          rw [CartanDatum.pairing, C.cartan_diag]
          exact_mod_cast (Nat.mul_pos (C.d_pos i) two_pos).ne'
        simpa using this
      · rw [hap]
        refine (map_evalSeq (xOp C ħ V true j s) _ _).trans ?_
        have h1 : (fun r => xOp C ħ V true j s (x C ħ false i r • v)) =
            fun r => (if j = i then c i (s + r) else 0) • v := funext fun r => by
          refine (Checks.YangianHighestWeight.raise_smul j i s r v).trans ?_
          rw [hv.2.1, smul_zero, zero_add]
          split_ifs with hji
          · rw [hv.2.2.1, hji]
          · rw [zero_smul]
        have h2 := map_evalSeq (LinearMap.toSpanSingleton ℂ V v)
          (fun r => if j = i then c i (s + r) else 0) (D i * f)
        simp only [LinearMap.toSpanSingleton_apply] at h2
        rw [h1, ← h2]
        by_cases hji : j = i
        · simp only [hji, if_true]
          rw [evalSeq_add_left, mul_left_comm, (hP i).evalSeq_mul_eq_zero hħ, zero_smul]
        · simp only [hji, if_false]
          rw [show evalSeq (fun _ => (0 : ℂ)) (D i * f) = 0 from
            ((map_evalSeq (0 : ℂ →ₗ[ℂ] ℂ) (fun _ => 0) _).symm), zero_smul]
      · rw [hap]
        refine (map_evalSeq (xiOp C ħ V i 0) _ _).trans ?_
        have h1 : (fun r => xiOp C ħ V i 0 (x C ħ false i r • v)) =
            fun r => (c i 0 - C.pairing i i) • x C ħ false i r • v := funext fun r => by
          refine (Checks.YangianHighestWeight.xi_zero_smul i i r v).trans ?_
          rw [hv.2.2.1, smul_comm, sub_smul]
        rw [h1]
        exact (map_evalSeq ((c i 0 - C.pairing i i : ℂ) • (LinearMap.id : V →ₗ[ℂ] V)) _ _).symm⟩
  have hsh : ∀ (i j : I) z, z + -(sgn false * shift C ħ i j) ∈ S → z ∈ S := fun i j z hz => by
    refine mem_of_add_intCast_mul_mem hS (C.pairing i j) ?_
    convert hz using 2
    simp [sgn, shift]
    ring
  set N : Submodule ℂ V := ⨅ i, regularPart S (evalSeq (xOp C ħ V false i)) ⊓
    regularPart S (evalSeq (xiOp C ħ V i)) with hNdef
  have hN : ∀ j s, ∀ u ∈ N, x C ħ false j s • u ∈ N := fun j s u hu => by
    rw [hNdef, Submodule.mem_iInf] at hu ⊢
    have hs : x C ħ false j s • u = evalSeq (xOp C ħ V false j) (X ^ s) u := by
      rw [evalSeq_X_pow]
      rfl
    rw [hs]
    exact fun i => ⟨apply_mem_regularPart
        (exchanges_evalSeq fun r s => xSeq_exchange ρ false i j r s) (hsh i j) (hu i).1 (hu j).1 _,
      apply_mem_regularPart
        (exchanges_evalSeq fun r s => xiSeq_exchange ρ false i j r s) (hsh i j) (hu i).2 (hu j).1 _⟩
  have htop : N = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← Checks.YangianHighestWeight.span_word_eq_top hv, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil =>
      simp only [Checks.YangianHighestWeight.word, List.map_nil, List.prod_nil, one_smul]
      exact (Submodule.mem_iInf _).2 fun i => ⟨hv2 i, hv1 i⟩
    | cons a w ih =>
      simp only [Checks.YangianHighestWeight.word_cons_smul]
      exact hN _ _ _ ih
  rintro z ⟨i, γ, u, hu, hγ, hz⟩
  have huN : u ∈ N := htop ▸ Submodule.mem_top
  obtain ⟨-, g, -, hgS, hg⟩ := (Submodule.mem_iInf _).1 huN i
  refine hgS z (hz g (isGeneratingPoly_iff.2 fun f => ?_))
  have h1 := hg f
  rw [evalSeq_apply_of_forall hγ, smul_eq_zero_iff_left hu] at h1
  have h2 := map_evalSeq (ħ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) γ (g * f)
  rw [h1, map_zero] at h2
  rw [mul_comm]
  exact h2.symm

/-- **The poles of a simple module and the roots of its Drinfeld polynomials.**  Let `S` be a set
with `S ± ħ/2 ⊆ S`.  The poles of all `ξ_i(u)^{±1}` and `x^±_i(u)` on a finite-dimensional simple
module lie in `S` exactly when the roots of its Drinfeld polynomials do. -/
theorem poleSet_subset_iff_forall_isRoot (hC : C.IsFiniteType) {D : I → ℂ[X]}
    (hD : HasDrinfeldPolynomials C ħ V D) (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S) :
    poleSet C ħ V ⊆ S ↔ ∀ i a, (D i).IsRoot a → a ∈ S := by
  refine ⟨fun h i a ha => ?_, fun h => poleSet_subset_of_eigenvalueZerosPoles hD.1 ?_⟩
  · obtain ⟨hħ, c, v, hv, hP⟩ := hD
    obtain ⟨P, K, hPK, he⟩ := exists_isAdapted_eigenvalue hv.1 (hv.2.2.1 i)
    refine (hP i).mem_of_isRoot hħ hS (C.d_pos i) hPK (fun z hz => h ?_) ha
    have hz' : z ∈ ComparisonTheorems.YangianSpectrum.eigenvaluePoles C ħ V := by
      refine ⟨i, c i, v, hv.1, hv.2.2.1 i, ?_⟩
      rwa [show (fun r => ħ * c i r) = fun r => ħ • c i r from rfl,
        RationalSeries.poles_const_smul hħ, ← he]
    rw [eigenvaluePoles_eq_iUnion_xiPoles, Set.mem_iUnion] at hz'
    obtain ⟨j, hj⟩ := hz'
    exact Set.mem_iUnion.2 ⟨j, Or.inl (Or.inl hj)⟩
  · have hp := hD.eigenvaluePoles_subset hC hS h
    rintro z ⟨i, γ, v, hv, hγ, hz | hz⟩
    · exact hp ⟨i, γ, v, hv, hγ, hz⟩
    · exact zero_mem_of_poles_subset hD.1 hS hv hγ (fun w hw => hp ⟨i, γ, v, hv, hγ, hw⟩) hz

end Yangian

end QuantumGroup

end
