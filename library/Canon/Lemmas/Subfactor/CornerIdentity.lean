import Canon.Lemmas.VonNeumann.TracialGNS
import Canon.Subfactor.PimsnerPopa

/-!
# Corners cut out by a conditional expectation

An idempotent `p` of `M` has its corner cut out by a map `E` of `M` when
`E (y * p) * p = c • (p * y * p)` for every `y` in `M`, with a scalar `c ≠ 0`.

* `Subfactor.IsQuasiBasis.sum_mul_mul_star_mul_of_corner`: for a Pimsner–Popa basis `b` of `M`
  for `E`, the sum `∑ i, b i * p * star (b i)` then acts on the range of `p` as `c⁻¹`.
* `TracialData.eq_zero_of_forall_rep_eq_zero`: extension by continuity at the cyclic vector of
  the Gelfand–Naimark–Segal construction of a tracial state.
* `TracialData.traceExpectation_mul_mul_eq_smul_of_forall_mem`: for the trace-preserving
  conditional expectation onto the von Neumann algebra of a `*`-subalgebra, the identity
  `E (y * p) * p = c • (p * y * p)` passes from a `*`-subalgebra to its von Neumann algebra.
-/

open scoped InnerProductSpace ComplexOrder

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- For a Pimsner–Popa basis `b` of `M` for `E` and an idempotent `p` of `M` whose corner is cut
out by `E`, in the sense that `E (y * p) * p = c • (p * y * p)` for every `y` in `M` with a
scalar `c ≠ 0`, the sum `∑ i, b i * p * star (b i)` acts on the range of `p` as `c⁻¹`. -/
theorem IsQuasiBasis.sum_mul_mul_star_mul_of_corner {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) {p : H →L[ℂ] H} (hp : p ∈ M)
    (hpp : p * p = p) {c : ℂ} (hc : c ≠ 0)
    (hcorner : ∀ y ∈ M, E (y * p) * p = c • (p * y * p)) :
    (∑ i, b i * p * star (b i)) * p = c⁻¹ • p := by
  have h1 : ∀ i, b i * p * star (b i) * p = c⁻¹ • (b i * E (star (b i) * p) * p) := by
    intro i
    rw [mul_assoc (b i) (E _) p, hcorner _ (star_mem (hb.1 i)), mul_smul_comm, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
    simp only [mul_assoc]
  rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum, ← Finset.sum_mul,
    hb.2 p hp, hpp]

end Subfactor

namespace TracialData

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

/-- **Extension by continuity at the cyclic vector.** A map of the von Neumann algebra into
itself that respects differences, is bounded at `Ω` and vanishes on the operators of a
`*`-subalgebra `B` vanishes on the von Neumann algebra of `B`. -/
theorem eq_zero_of_forall_rep_eq_zero {B : StarSubalgebra ℂ D.alg}
    {L : (D.Space →L[ℂ] D.Space) → (D.Space →L[ℂ] D.Space)}
    (hmem : ∀ y ∈ D.vnAlg, L y ∈ D.vnAlg)
    (hsub : ∀ y ∈ D.vnAlg, ∀ y' ∈ D.vnAlg, L (y - y') = L y - L y')
    {K : ℝ} (hbound : ∀ y ∈ D.vnAlg, ‖L y D.Ω‖ ≤ K * ‖y D.Ω‖)
    (hrep : ∀ a ∈ B, L (D.rep a) = 0) {x : D.Space →L[ℂ] D.Space} (hx : x ∈ D.subAlg B) :
    L x = 0 := by
  have hxV : x ∈ D.vnAlg := subAlg_le_vnAlg B hx
  refine D.eq_zero_of_apply_Ω_eq_zero (hmem x hxV) ?_
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_lt_add (fun δ hδ => ?_)
  rw [zero_add]
  have hK : 0 < |K| + 1 := by positivity
  obtain ⟨a, ha, hlt⟩ := exists_mem_norm_apply_Ω_sub_lt hx (div_pos hδ hK)
  have hxa : (x - D.rep a) D.Ω = x D.Ω - D.vec a := by
    rw [sub_apply, rep_Ω]
  have hL : L x = L (x - D.rep a) := by
    rw [hsub x hxV _ (D.rep_mem_vnAlg a), hrep a ha, sub_zero]
  rw [hL]
  calc ‖L (x - D.rep a) D.Ω‖ ≤ K * ‖(x - D.rep a) D.Ω‖ :=
        hbound _ (sub_mem hxV (D.rep_mem_vnAlg a))
    _ ≤ (|K| + 1) * ‖x D.Ω - D.vec a‖ := by
        rw [hxa]
        exact mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) (norm_nonneg _)
    _ < (|K| + 1) * (δ / (|K| + 1)) := mul_lt_mul_of_pos_left hlt hK
    _ = δ := by field_simp

/-- **A corner identity passes to the von Neumann algebra.** If the trace-preserving conditional
expectation `E` onto the von Neumann algebra of `B_N` satisfies `E (a p) p = c p a p` for the
operators `a` of a `*`-subalgebra `B_M`, with `p` an element of the algebra, then it does so for
every operator of the von Neumann algebra of `B_M`. -/
theorem traceExpectation_mul_mul_eq_smul_of_forall_mem {B_N B_M : StarSubalgebra ℂ D.alg}
    (p : D.alg) (c : ℂ)
    (h : ∀ a ∈ B_M, VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
        (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (D.rep a * D.rep p) * D.rep p =
      c • (D.rep p * D.rep a * D.rep p))
    {y : D.Space →L[ℂ] D.Space} (hy : y ∈ D.subAlg B_M) :
    VonNeumannAlgebra.traceExpectation (D.subAlg B_N) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
        (y * D.rep p) * D.rep p = c • (D.rep p * y * D.rep p) := by
  have hNV := subAlg_le_vnAlg (D := D) B_N
  have hτV := D.isTrace_vnAlg
  have hE := hτV.isExpectation_traceExpectation hNV
  have hP := D.rep_mem_vnAlg p
  have hEmem : ∀ z ∈ D.vnAlg, VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (z * D.rep p) ∈ D.vnAlg :=
    fun z hz => hNV (hτV.traceExpectation_mem hNV (mul_mem hz hP))
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_rep_eq_zero (B := B_M)
    (L := fun y => VonNeumannAlgebra.traceExpectation (D.subAlg B_N) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
      (y * D.rep p) * D.rep p - c • (D.rep p * y * D.rep p))
    (K := ‖D.rep p‖ * ‖D.rep p‖ + ‖c‖ * (‖D.rep p‖ * ‖D.rep p‖))
    (fun z hz => ?_) (fun z hz z' hz' => ?_) (fun z hz => ?_) (fun a ha => ?_) hy
  · exact sub_mem (mul_mem (hEmem z hz) hP) (D.vnAlg.smul_mem c (mul_mem (mul_mem hP hz) hP))
  · rw [sub_mul, hE.map_sub (mul_mem hz hP) (mul_mem hz' hP), sub_mul, mul_sub, sub_mul,
      smul_sub]
    abel
  · have h1 : ‖(VonNeumannAlgebra.traceExpectation (D.subAlg B_N) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
        (z * D.rep p) * D.rep p) D.Ω‖ ≤ ‖D.rep p‖ * ‖D.rep p‖ * ‖z D.Ω‖ :=
      calc _ ≤ ‖D.rep p‖ * ‖VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
              (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (z * D.rep p) D.Ω‖ :=
            D.norm_mul_apply_Ω_le (hEmem z hz) hP
        _ ≤ ‖D.rep p‖ * ‖(z * D.rep p) D.Ω‖ :=
            mul_le_mul_of_nonneg_left (norm_traceExpectation_apply_Ω_le B_N (mul_mem hz hP))
              (norm_nonneg _)
        _ ≤ ‖D.rep p‖ * (‖D.rep p‖ * ‖z D.Ω‖) :=
            mul_le_mul_of_nonneg_left (D.norm_mul_apply_Ω_le hz hP) (norm_nonneg _)
        _ = ‖D.rep p‖ * ‖D.rep p‖ * ‖z D.Ω‖ := by ring
    have h2 : ‖(D.rep p * z * D.rep p) D.Ω‖ ≤ ‖D.rep p‖ * ‖D.rep p‖ * ‖z D.Ω‖ :=
      calc _ ≤ ‖D.rep p‖ * ‖(D.rep p * z) D.Ω‖ := D.norm_mul_apply_Ω_le (mul_mem hP hz) hP
        _ ≤ ‖D.rep p‖ * (‖D.rep p‖ * ‖z D.Ω‖) :=
            mul_le_mul_of_nonneg_left ((D.rep p).le_opNorm _) (norm_nonneg _)
        _ = ‖D.rep p‖ * ‖D.rep p‖ * ‖z D.Ω‖ := by ring
    rw [sub_apply, smul_apply]
    calc _ ≤ ‖(VonNeumannAlgebra.traceExpectation (D.subAlg B_N) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
            (z * D.rep p) * D.rep p) D.Ω‖ + ‖c • (D.rep p * z * D.rep p) D.Ω‖ := norm_sub_le _ _
      _ ≤ ‖D.rep p‖ * ‖D.rep p‖ * ‖z D.Ω‖ + ‖c‖ * (‖D.rep p‖ * ‖D.rep p‖ * ‖z D.Ω‖) := by
          rw [norm_smul]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = _ := by ring
  · rw [h a ha, sub_self]

end TracialData
