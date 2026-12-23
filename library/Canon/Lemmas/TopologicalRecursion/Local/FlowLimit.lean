/-
Limits of the flows of the Chern characters.
-/
import Canon.Lemmas.TopologicalRecursion.Local.Correlators
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Limits along rescaled flows

The flow of the Chern characters with coefficients `a` determines the correlators of degree
`M + 1` in `u` from those of lower degree, and a rescaling `a l ↦ ε ^ l a l` multiplies them by
`ε ^ M`.  So if `ε ^ l a l` tends to `b l` then `ε ^ M` times the correlators tends to those of the
flow of `b`.  With weights `1, 1 / τ, -1 / (1 + τ)` and `ε = τ` this is the single Hodge class at
the end: a triple amplitude that is regular at `τ = 0` after the factor `τ ^ g` has no classes of
degree above `g` there.

## Main definitions

* `TopologicalRecursion.Local.genValue C g M l K`: the generator of degree `l` on correlators.

## Main results

* `TopologicalRecursion.Local.correlator_succ`: the recursion of a flow.
* `TopologicalRecursion.Local.tendsto_pow_mul_correlator`: the limit.
* `TopologicalRecursion.Local.correlator_eq_zero_of_isBigO`: vanishing above the order of the pole.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp Filter Asymptotics
open scoped Topology

/-- The generator of degree `l` at the labels `K`, in terms of correlators `C`. -/
def genValue (C : ℕ → ℕ → Multiset ℕ → ℂ) (g M l : ℕ) {n : ℕ} (K : Fin n → ℕ) : ℂ :=
  C g M ((1 + l) ::ₘ labels K Finset.univ) -
      ∑ i, C g M ((K i + l) ::ₘ labels K (Finset.univ.erase i)) +
    (1 / 2) * ∑ i ∈ Finset.range l, (-1) ^ i *
      ((if g = 0 then 0 else C (g - 1) M (i ::ₘ (l - 1 - i) ::ₘ labels K Finset.univ)) +
        ∑ p ∈ Finset.range (g + 1), ∑ q ∈ Finset.range (M + 1), ∑ J : Finset (Fin n),
          C p q (i ::ₘ labels K J) * C (g - p) (M - q) ((l - 1 - i) ::ₘ labels K Jᶜ))

/-- Every multiset is a multiset of labels. -/
theorem exists_labels_eq (m : Multiset ℕ) :
    ∃ (n : ℕ) (K : Fin n → ℕ), labels K Finset.univ = m := by
  refine ⟨m.toList.length, m.toList.get, ?_⟩
  rw [labels, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

variable {S : Series}

/-- The generator at time zero. -/
theorem coeffAt_gen_one (g M l : ℕ) {n : ℕ} (K : Fin n → ℕ) :
    coeffAt g M (dTimes (labels K Finset.univ) (gen S l 1)) =
      genValue (correlator S) g M l K := by
  have h := coeffAt_qSum_twist (S := S) K g M (fun _ => 1) fun d => d + l
  simp only [one_smul, one_mul] at h
  rw [gen, genValue, dTimes_add, coeffAt_add, ← neg_one_smul ℂ (qSum _), dTimes_smul, coeffAt_smul,
    h, dTimes_smul, coeffAt_smul, dTimes_sum, coeffAt_sum]
  simp only [dTimes_smul, coeffAt_smul, coeffAt_twist_twist]
  ring

/-- The derivative in `u` commutes with the time derivatives. -/
theorem dTimes_dU (m : Multiset ℕ) (F : Series) : dTimes m (dU F) = dU (dTimes m F) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons k m ih => rw [dTimes_cons, dTimes_cons, ih]; exact pderiv_comm _ _ _

/-- The coefficients at time zero of the derivative in `u`. -/
theorem coeffAt_dU (g M : ℕ) (F : Series) :
    coeffAt g M (dU F) = ((M : ℂ) + 1) * coeffAt g (M + 1) F := by
  rw [coeffAt, coeffAt, coeff_pderiv, add_assoc, ← Finsupp.single_add, mul_comm]
  simp

/-- The recursion of a flow in the degree. -/
theorem correlator_succ {a : ℕ → ℂ} (hS : dU S = flowGen S a 1) (g M : ℕ) {n : ℕ}
    (K : Fin n → ℕ) :
    ((M : ℂ) + 1) * correlator S g (M + 1) (labels K Finset.univ) =
      ∑ p ∈ Finset.range (M + 1),
        ((p : ℂ) + 1) * a (p + 1) * genValue (correlator S) g (M - p) (p + 1) K := by
  rw [correlator, ← coeffAt_dU, ← dTimes_dU, hS, flowGen, dTimes_uSum, coeffAt_uSum]
  simp only [dTimes_smul, coeffAt_smul, coeffAt_gen_one]

/-- The generator is homogeneous in the degree. -/
theorem pow_mul_genValue (C : ℕ → ℕ → Multiset ℕ → ℂ) (ε : ℂ) (g M l : ℕ) {n : ℕ}
    (K : Fin n → ℕ) :
    ε ^ M * genValue C g M l K = genValue (fun p q m => ε ^ q * C p q m) g M l K := by
  simp only [genValue, mul_add, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg₂ _ (by split_ifs <;> ring) ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq =>
    Finset.sum_congr rfl fun J _ => ?_
  have e : ε ^ M = ε ^ q * ε ^ (M - q) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq))]
  rw [e]
  ring

variable {ι : Type*} {f : Filter ι}

/-- The generator is continuous in the correlators of at most its degree. -/
theorem tendsto_genValue {C : ι → ℕ → ℕ → Multiset ℕ → ℂ} {D : ℕ → ℕ → Multiset ℕ → ℂ}
    (g M l : ℕ) {n : ℕ} (K : Fin n → ℕ)
    (h : ∀ p q m, q ≤ M → Tendsto (fun i => C i p q m) f (𝓝 (D p q m))) :
    Tendsto (fun i => genValue (C i) g M l K) f (𝓝 (genValue D g M l K)) := by
  refine ((h _ _ _ le_rfl).sub (tendsto_finsetSum _ fun i _ => h _ _ _ le_rfl)).add
    (Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ (Tendsto.add ?_
      (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q hq => tendsto_finsetSum _
        fun J _ => (h _ _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq))).mul
          (h _ _ _ (Nat.sub_le M q))))))
  split_ifs
  · exact tendsto_const_nhds
  · exact h _ _ _ le_rfl

/-- **The limit of rescaled flows.** -/
theorem tendsto_pow_mul_correlator {S : ι → Series} {a : ι → ℕ → ℂ} {T : Series} {b : ℕ → ℂ}
    {ε : ι → ℂ} (hS : ∀ i, dU (S i) = flowGen (S i) (a i) 1) (hT : dU T = flowGen T b 1)
    (h0 : ∀ i g m, correlator (S i) g 0 m = correlator T g 0 m)
    (ha : ∀ l, Tendsto (fun i => ε i ^ l * a i l) f (𝓝 (b l))) (g M : ℕ) (m : Multiset ℕ) :
    Tendsto (fun i => ε i ^ M * correlator (S i) g M m) f (𝓝 (correlator T g M m)) := by
  induction M using Nat.strong_induction_on generalizing g m with
  | _ M ih =>
    cases M with
    | zero =>
      simp only [pow_zero, one_mul, h0]
      exact tendsto_const_nhds
    | succ M =>
      obtain ⟨n, K, rfl⟩ := exists_labels_eq m
      have hM : ((M : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero M
      have key : ∀ (U : Series) (c : ℕ → ℂ), dU U = flowGen U c 1 → ∀ e : ℂ,
          e ^ (M + 1) * correlator U g (M + 1) (labels K Finset.univ) =
            ((M : ℂ) + 1)⁻¹ * ∑ p ∈ Finset.range (M + 1), ((p : ℂ) + 1) *
              (e ^ (p + 1) * c (p + 1)) *
              genValue (fun p' q m => e ^ q * correlator U p' q m) g (M - p) (p + 1) K := by
        intro U c hU e
        rw [eq_inv_mul_iff_mul_eq₀ hM, mul_left_comm, correlator_succ hU, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← pow_mul_genValue]
        have e' : e ^ (M + 1) = e ^ (p + 1) * e ^ (M - p) := by
          rw [← pow_add]
          congr 1
          have := Finset.mem_range.1 hp
          omega
        rw [e']
        ring
      have hlim := key T b hT 1
      simp only [one_pow, one_mul] at hlim
      simp only [fun i => key (S i) (a i) (hS i) (ε i)]
      rw [hlim]
      exact Tendsto.const_mul _ (tendsto_finsetSum _ fun p _ =>
        ((ha (p + 1)).const_mul _).mul (tendsto_genValue _ _ _ _ fun p' q m hq =>
          ih q (by omega) p' m))

/-- **Vanishing above the order of the pole.**  If `ε` tends to `0` and `ε ^ d` times a correlator
of degree `M > d` stays bounded, the correlator of the limit vanishes. -/
theorem correlator_eq_zero_of_isBigO [f.NeBot] {S : ι → Series} {a : ι → ℕ → ℂ} {T : Series}
    {b : ℕ → ℂ} {ε : ι → ℂ} (hS : ∀ i, dU (S i) = flowGen (S i) (a i) 1)
    (hT : dU T = flowGen T b 1) (h0 : ∀ i g m, correlator (S i) g 0 m = correlator T g 0 m)
    (ha : ∀ l, Tendsto (fun i => ε i ^ l * a i l) f (𝓝 (b l))) (hε : Tendsto ε f (𝓝 0))
    {g M d : ℕ} (hd : d < M) (m : Multiset ℕ)
    (hb : (fun i => ε i ^ d * correlator (S i) g M m) =O[f] fun _ => (1 : ℂ)) :
    correlator T g M m = 0 := by
  refine tendsto_nhds_unique (tendsto_pow_mul_correlator hS hT h0 ha g M m) ?_
  have hp : Tendsto (fun i => ε i ^ (M - d)) f (𝓝 0) := by
    simpa [zero_pow (show M - d ≠ 0 by omega)] using hε.pow (M - d)
  have h := ((isLittleO_one_iff ℂ).2 hp).mul_isBigO hb
  simp only [mul_one] at h
  refine ((isLittleO_one_iff ℂ).1 h).congr fun i => ?_
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hd.le]

end TopologicalRecursion.Local
