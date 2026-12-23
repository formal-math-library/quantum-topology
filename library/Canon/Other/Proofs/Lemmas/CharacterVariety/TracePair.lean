import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Traces determine a representation near an irreducible pair

When two matrices in `SL(2, ℂ)` have no common eigenvector, a conjugation puts them in a normal
form fixed by an eigenvalue of the first and two traces, and then every matrix is a continuous
function of its four traces against the pair. So representations whose traces are close to those of
a representation with parabolic first element of such a pair are, after conjugation, close to it.

## Main results

* `Canon.CharacterVariety.exists_conj_pairForm`
* `Canon.CharacterVariety.exists_conj_near_of_trace_near`
-/

noncomputable section

open Matrix Topology Filter
open scoped MatrixGroups

namespace Canon.CharacterVariety

/-- The determinant of the traces against the normal pair of eigenvalue `p.1` and traces `p.2`. -/
def pairDisc (p : ℂ × ℂ × ℂ) : ℂ :=
  (p.1 - p.1⁻¹) * ((p.2.2 - p.2.1 / p.1) * p.2.1 - (p.1 - p.1⁻¹)) -
    (p.2.2 - p.2.1 / p.1) ^ 2

/-- The matrix with the traces `x` against `1` and the normal pair of parameters `p`. -/
def pairEntries (p : ℂ × ℂ × ℂ) (x : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let t := p.2.2 - p.2.1 / p.1
  let d := p.1 - p.1⁻¹
  let u := x 1 - x 0 / p.1
  let w := x 3 - x 2 / p.1
  let a := (u * (t * p.2.1 - d) - t * w) / pairDisc p
  let c := (d * w - t * u) / pairDisc p
  !![a, x 2 + c - (x 0 - a) * p.2.1; c, x 0 - a]

/-- The trace of a matrix of determinant one with an eigenvalue `k`. -/
theorem mul_trace_eq_of_eigenvector (M : SL(2, ℂ)) {k : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (h : M.1 *ᵥ v = k • v) : k * M.1.trace = k * k + 1 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hM := M.2
  rw [det_fin_two] at hM
  rw [trace_fin_two]
  by_contra hne
  have hne' : k * (M.1 0 0 + M.1 1 1) - (k * k + 1) ≠ 0 := sub_ne_zero.2 hne
  have e0 : (k * (M.1 0 0 + M.1 1 1) - (k * k + 1)) * v 0 = 0 := by
    linear_combination (v 0) * hM - (M.1 1 1 - k) * h0 + (M.1 0 1) * h1
  have e1 : (k * (M.1 0 0 + M.1 1 1) - (k * k + 1)) * v 1 = 0 := by
    linear_combination (v 1) * hM - (M.1 0 0 - k) * h1 + (M.1 1 0) * h0
  exact hv (funext (Fin.forall_fin_two.2
    ⟨(mul_eq_zero.1 e0).resolve_left hne', (mul_eq_zero.1 e1).resolve_left hne'⟩))

/-- A pair without degenerate traces is conjugate to its normal form. -/
theorem exists_conj_pairForm (A B : SL(2, ℂ)) {r : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (hr : A.1 *ᵥ v = r • v) (hD : pairDisc (r, B.1.trace, (A * B).1.trace) ≠ 0) :
    ∃ C : SL(2, ℂ), (C * A * C⁻¹).1 = !![r, (A * B).1.trace - B.1.trace / r; 0, r⁻¹] ∧
      (C * B * C⁻¹).1 = !![0, -1; 1, B.1.trace] := by
  have h0 := congrFun hr 0
  have h1 := congrFun hr 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hA := A.2
  have hB := B.2
  rw [det_fin_two] at hA hB
  have hr0 : r ≠ 0 := by
    rintro rfl
    have e0 : v 0 = 0 := by linear_combination A.1 1 1 * h0 - A.1 0 1 * h1 - v 0 * hA
    have e1 : v 1 = 0 := by linear_combination A.1 0 0 * h1 - A.1 1 0 * h0 - v 1 * hA
    exact hv (funext (Fin.forall_fin_two.2 ⟨e0, e1⟩))
  set d := v 0 * (B.1 1 0 * v 0 + B.1 1 1 * v 1) - v 1 * (B.1 0 0 * v 0 + B.1 0 1 * v 1)
    with hd
  have hd0 : d ≠ 0 := by
    intro hzero
    refine hD ?_
    -- a common eigenvector makes the discriminant vanish
    obtain ⟨k, k0, k1⟩ : ∃ k, B.1 0 0 * v 0 + B.1 0 1 * v 1 = k * v 0 ∧
        B.1 1 0 * v 0 + B.1 1 1 * v 1 = k * v 1 := by
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h => hv (funext (Fin.forall_fin_two.2 ⟨hv0, h⟩))
        refine ⟨(B.1 1 0 * v 0 + B.1 1 1 * v 1) / v 1, ?_, (div_mul_cancel₀ _ hv1).symm⟩
        refine mul_right_cancel₀ hv1 ?_
        rw [hv0] at hd ⊢
        linear_combination hd - hzero
      · refine ⟨(B.1 0 0 * v 0 + B.1 0 1 * v 1) / v 0, (div_mul_cancel₀ _ hv0).symm, ?_⟩
        field_simp
        linear_combination hzero - hd
    have hBv : B.1 *ᵥ v = k • v := funext (Fin.forall_fin_two.2
      ⟨by simpa [mulVec, dotProduct, Fin.sum_univ_two] using k0,
        by simpa [mulVec, dotProduct, Fin.sum_univ_two] using k1⟩)
    have hy := mul_trace_eq_of_eigenvector B hv hBv
    have hz := mul_trace_eq_of_eigenvector (A * B) (k := r * k) hv (by
      rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hBv, mulVec_smul, hr, smul_smul,
        mul_comm])
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hy
    have hy' : B.1.trace = (k * k + 1) / k := by
      rw [eq_div_iff hk0]; linear_combination hy
    have hz' : (A * B).1.trace = (r * k * (r * k) + 1) / (r * k) := by
      rw [eq_div_iff (mul_ne_zero hr0 hk0)]; linear_combination hz
    show pairDisc _ = 0
    simp only [pairDisc, hy', hz']
    field_simp
    ring
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq d⁻¹ (n := 2) (by norm_num)
  let P : SL(2, ℂ) := ⟨!![s * v 0, s * (B.1 0 0 * v 0 + B.1 0 1 * v 1);
      s * v 1, s * (B.1 1 0 * v 0 + B.1 1 1 * v 1)], by
    rw [det_fin_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    rw [show s * v 0 * (s * (B.1 1 0 * v 0 + B.1 1 1 * v 1)) -
      s * (B.1 0 0 * v 0 + B.1 0 1 * v 1) * (s * v 1) = s ^ 2 * d by rw [hd]; ring, hs,
      inv_mul_cancel₀ hd0]⟩
  have htr : ∀ M : SL(2, ℂ), (P⁻¹ * M * P).1.trace = M.1.trace := fun M => by
    rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
      mul_inv_cancel_left]
  set A' := P⁻¹ * A * P with hA'
  set B' := P⁻¹ * B * P with hB'
  have colA : A'.1 0 0 = r ∧ A'.1 1 0 = 0 := by
    have e : (A * P).1 *ᵥ ![1, 0] = r • (P.1 *ᵥ ![1, 0]) := by
      rw [SpecialLinearGroup.coe_mul]
      funext i
      simp only [P, mulVec, dotProduct, mul_apply, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> simp
      · linear_combination s * h0
      · linear_combination s * h1
    have e' : A'.1 *ᵥ ![1, 0] = r • ![1, 0] := by
      rw [hA', mul_assoc, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, e, mulVec_smul,
        mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, one_mulVec]
    have e0 := congrFun e' 0
    have e1 := congrFun e' 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    exact ⟨e0, e1⟩
  have colB : B'.1 0 0 = 0 ∧ B'.1 1 0 = 1 := by
    have e : (B * P).1 *ᵥ ![1, 0] = P.1 *ᵥ ![0, 1] := by
      rw [SpecialLinearGroup.coe_mul]
      funext i
      simp only [P, mulVec, dotProduct, mul_apply, Fin.sum_univ_two]
      fin_cases i <;> simp <;> ring
    have e' : B'.1 *ᵥ ![1, 0] = ![0, 1] := by
      rw [hB', mul_assoc, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, e,
        mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, one_mulVec]
    have e0 := congrFun e' 0
    have e1 := congrFun e' 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    exact ⟨e0, e1⟩
  have dA := A'.2
  have dB := B'.2
  rw [det_fin_two, colA.1, colA.2] at dA
  rw [det_fin_two, colB.1, colB.2] at dB
  have hA11 : A'.1 1 1 = r⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination dA)
  have hB01 : B'.1 0 1 = -1 := by linear_combination -dB
  have hB11 : B'.1 1 1 = B.1.trace := by
    have h := htr B
    rw [← hB', trace_fin_two, colB.1, zero_add] at h
    exact h
  have hA01 : A'.1 0 1 = (A * B).1.trace - B.1.trace / r := by
    have h := htr (A * B)
    rw [show P⁻¹ * (A * B) * P = A' * B' by rw [hA', hB']; group,
      SpecialLinearGroup.coe_mul A' B', trace_fin_two] at h
    simp only [mul_apply, Fin.sum_univ_two, colA.1, colA.2, hA11, colB.1, colB.2, hB01, hB11] at h
    linear_combination h
  refine ⟨P⁻¹, ?_, ?_⟩ <;> rw [inv_inv]
  · rw [eta_fin_two (P⁻¹ * A * P).1, ← hA', colA.1, colA.2, hA11, hA01]
  · rw [eta_fin_two (P⁻¹ * B * P).1, ← hB', colB.1, colB.2, hB01, hB11]

/-- Against a pair in normal form a matrix is the function `pairEntries` of its traces. -/
theorem eq_pairEntries {r y z : ℂ} (hr : r ≠ 0) (hD : pairDisc (r, y, z) ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = pairEntries (r, y, z)
      ![X.trace, (X * !![r, z - y / r; 0, r⁻¹]).trace, (X * !![0, -1; 1, y]).trace,
        (X * (!![r, z - y / r; 0, r⁻¹] * !![0, -1; 1, y])).trace] := by
  set t := z - y / r with ht
  set d := r - r⁻¹ with hd
  have hD' : pairDisc (r, y, z) = d * (t * y - d) - t ^ 2 := rfl
  have ha : X 0 0 = (((X * !![r, t; 0, r⁻¹]).trace - X.trace / r) * (t * y - d) -
      t * ((X * (!![r, t; 0, r⁻¹] * !![0, -1; 1, y])).trace -
        (X * !![0, -1; 1, y]).trace / r)) / pairDisc (r, y, z) := by
    rw [eq_div_iff hD, hD']
    simp [trace_fin_two, mul_apply, Fin.sum_univ_two, hd]
    field_simp
    ring
  have hc : X 1 0 = (d * ((X * (!![r, t; 0, r⁻¹] * !![0, -1; 1, y])).trace -
        (X * !![0, -1; 1, y]).trace / r) -
      t * ((X * !![r, t; 0, r⁻¹]).trace - X.trace / r)) / pairDisc (r, y, z) := by
    rw [eq_div_iff hD, hD']
    simp [trace_fin_two, mul_apply, Fin.sum_univ_two, hd]
    field_simp
    ring
  ext i j
  simp only [pairEntries, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← ht, ← hd, ← ha, ← hc]
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two, mul_apply, Fin.sum_univ_two] <;> ring

variable {G : Type*} [Group G]

/-- The matrix of a group element in the normal form of a pair. -/
theorem conj_eq_pairEntries {ρ : G →* SL(2, ℂ)} {a b : G} {r : ℂ} (hr : r ≠ 0) {C : SL(2, ℂ)}
    (hD : pairDisc (r, (ρ b).1.trace, (ρ (a * b)).1.trace) ≠ 0)
    (hA : (C * ρ a * C⁻¹).1 =
      !![r, (ρ (a * b)).1.trace - (ρ b).1.trace / r; 0, r⁻¹])
    (hB : (C * ρ b * C⁻¹).1 = !![0, -1; 1, (ρ b).1.trace]) (g : G) :
    (C * ρ g * C⁻¹).1 = pairEntries (r, (ρ b).1.trace, (ρ (a * b)).1.trace)
      ![(ρ g).1.trace, (ρ (g * a)).1.trace, (ρ (g * b)).1.trace,
        (ρ (g * (a * b))).1.trace] := by
  refine (eq_pairEntries hr hD _).trans ?_
  have htr : ∀ M : SL(2, ℂ), (C * M * C⁻¹).1.trace = M.1.trace := fun M => by
    rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel_left]
  have hmul : ∀ M N : SL(2, ℂ), (C * M * C⁻¹) * (C * N * C⁻¹) = C * (M * N) * C⁻¹ :=
    fun M N => by group
  rw [← hA, ← hB]
  simp only [← SpecialLinearGroup.coe_mul, hmul, htr, ← map_mul]

/-- An eigenvalue is close to one when the trace is close to two. -/
theorem exists_eigenvalue_near {A : SL(2, ℂ)} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h : ‖A.1.trace - 2‖ < η ^ 2 / 4) :
    ∃ r : ℂ, ‖r - 1‖ < η ∧ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.1 *ᵥ v = r • v := by
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (A.1.trace ^ 2 - 4) (n := 2) (by norm_num)
  set r := (A.1.trace + q) / 2 with hrdef
  have hrr : r * r - A.1.trace * r + 1 = 0 := by
    rw [hrdef]
    linear_combination hq / 4
  refine ⟨r, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have h1 : ‖r - 1‖ ^ 2 = ‖A.1.trace - 2‖ * ‖r‖ := by
      rw [← norm_pow, ← norm_mul]
      congr 1
      linear_combination hrr
    have h2 : ‖r‖ ≤ ‖r - 1‖ + 1 := by
      calc ‖r‖ = ‖(r - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖r - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = _ := by rw [norm_one]
    have h3 : ‖r - 1‖ ^ 2 ≤ η ^ 2 / 4 * (‖r - 1‖ + 1) :=
      h1.le.trans (mul_le_mul h.le h2 (norm_nonneg _) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg (r - 1)),
      mul_nonneg (mul_nonneg hη.le (sub_nonneg.2 hη1)) (norm_nonneg (r - 1)),
      mul_le_mul hle hle hη.le (norm_nonneg (r - 1))]
  · have hA := A.2
    rw [det_fin_two] at hA
    rw [trace_fin_two] at hrr
    have hdet : (A.1 - r • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
      rw [det_fin_two]
      simp
      linear_combination hA + hrr
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 hdet
    refine ⟨v, hv, ?_⟩
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h

/-- Representations with traces close to those of a representation in which `a` is the unit
translation and `b` moves its fixed direction are, after conjugation, close to it on a finite
set. -/
theorem exists_conj_near_of_trace_near {ρ₀ : G →* SL(2, ℂ)} {a b : G}
    (ha : (ρ₀ a).1 = !![1, 1; 0, 1]) (hb : (ρ₀ b).1 1 0 ≠ 0) (S : Finset G) :
    ∃ T : Finset G, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ρ : G →* SL(2, ℂ),
      (∀ g ∈ T, ‖(ρ g).1.trace - (ρ₀ g).1.trace‖ < δ) →
      ∃ C : SL(2, ℂ), ∀ g ∈ S, ∀ i j, ‖(C * ρ g * C⁻¹).1 i j - (ρ₀ g).1 i j‖ < ε := by
  classical
  refine ⟨{a, b, a * b} ∪ S.biUnion fun g => {g, g * a, g * b, g * (a * b)}, fun ε hε => ?_⟩
  set p₀ : ℂ × ℂ × ℂ := (1, (ρ₀ b).1.trace, (ρ₀ (a * b)).1.trace)
  have hD₀ : pairDisc p₀ ≠ 0 := by
    simp [pairDisc, p₀, trace_fin_two, ha, Fin.sum_univ_two, vecMul, dotProduct]
    ring_nf
    simpa using hb
  have he : (ρ₀ a).1 *ᵥ ![1, 0] = (1 : ℂ) • ![1, 0] := by
    funext i; fin_cases i <;> simp [ha, mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨C₀, hA₀, hB₀⟩ := exists_conj_pairForm (ρ₀ a) (ρ₀ b) (v := ![1, 0]) (by simp) he
    (by rw [← map_mul]; exact hD₀)
  rw [← map_mul] at hA₀
  let tr : (G →* SL(2, ℂ)) → G → Fin 4 → ℂ := fun ρ g =>
    ![(ρ g).1.trace, (ρ (g * a)).1.trace, (ρ (g * b)).1.trace, (ρ (g * (a * b))).1.trace]
  let φ : (ℂ × ℂ × ℂ) × (Fin 4 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
    (C₀⁻¹).1 * pairEntries q.1 q.2 * C₀.1
  have hφ : ∀ g, φ (p₀, tr ρ₀ g) = (ρ₀ g).1 := fun g => by
    simp only [φ, tr, p₀, ← conj_eq_pairEntries one_ne_zero hD₀ hA₀ hB₀ g,
      ← SpecialLinearGroup.coe_mul]
    congr 1
    simp [mul_assoc]
    rfl
  have hcont : ∀ g, ContinuousAt φ (p₀, tr ρ₀ g) := fun g => by
    have h1 : ContinuousAt (fun q : (ℂ × ℂ × ℂ) × (Fin 4 → ℂ) => pairDisc q.1) (p₀, tr ρ₀ g) := by
      unfold pairDisc
      fun_prop (disch := simp [p₀])
    have h2 : ContinuousAt (fun q : (ℂ × ℂ × ℂ) × (Fin 4 → ℂ) => pairEntries q.1 q.2)
        (p₀, tr ρ₀ g) := by
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j <;>
        simp only [pairEntries, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
          cons_val_one, empty_val', cons_val_fin_one] <;>
        fun_prop (disch := first | simpa using hD₀ | simp [p₀])
    exact (continuousAt_const.mul h2).mul continuousAt_const
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ g ∈ S, ∀ i j, ∀ q : (ℂ × ℂ × ℂ) × (Fin 4 → ℂ),
      dist q (p₀, tr ρ₀ g) < r → ‖φ q i j - (ρ₀ g).1 i j‖ < ε := by
    rw [S.eventually_all]
    intro g _
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have h := ((continuous_apply_apply i j).continuousAt.comp (hcont g)).tendsto.eventually
      (Metric.ball_mem_nhds _ hε)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
    filter_upwards [Ioo_mem_nhdsGT hr] with r' hr' q hq
    have := hball (hq.trans hr'.2)
    simpa [hφ g, dist_eq_norm, Function.comp] using this
  have hD : ∀ᶠ p in 𝓝 p₀, pairDisc p ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ hD₀
    unfold pairDisc
    fun_prop (disch := simp [p₀])
  obtain ⟨r₁, hr₁, hD⟩ := Metric.eventually_nhds_iff.1 hD
  obtain ⟨η, ⟨hη, hη0⟩, hηr⟩ := ((hev.and self_mem_nhdsWithin).and
    (Ioo_mem_nhdsGT (lt_min (lt_min hr₁ one_pos) hε))).exists
  simp only [lt_min_iff] at hηr
  refine ⟨η ^ 2 / 4, by have := hηr.1; positivity, fun ρ hρ => ?_⟩
  have hη4 : η ^ 2 / 4 < η := by nlinarith [hηr.1, hηr.2.1.2]
  have hclose : ∀ g, g ∈ ({a, b, a * b} : Finset G) ∨ (∃ s ∈ S, g ∈ ({s, s * a, s * b,
      s * (a * b)} : Finset G)) → dist (ρ g).1.trace (ρ₀ g).1.trace < η := fun g hg => by
    rw [dist_eq_norm]
    exact (hρ g (by simpa [Finset.mem_union, Finset.mem_biUnion, or_assoc] using hg)).trans hη4
  have hax : ‖(ρ a).1.trace - 2‖ < η ^ 2 / 4 := by
    have := hρ a (by simp)
    rwa [show (ρ₀ a).1.trace = 2 by simp [trace_fin_two, ha]; norm_num] at this
  obtain ⟨r, hr, v, hv, hAv⟩ := exists_eigenvalue_near hηr.1 hηr.2.1.2.le hax
  have hp : dist ((r, (ρ b).1.trace, (ρ (a * b)).1.trace) : ℂ × ℂ × ℂ) p₀ < η := by
    simp only [Prod.dist_eq, p₀, max_lt_iff]
    exact ⟨by rwa [dist_eq_norm], hclose b (Or.inl (by simp)), hclose _ (Or.inl (by simp))⟩
  have hDρ := hD (hp.trans hηr.2.1.1)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, norm_one] at hr
    linarith [hηr.2.1.2]
  obtain ⟨C, hA, hB⟩ := exists_conj_pairForm (ρ a) (ρ b) hv hAv (by rw [← map_mul]; exact hDρ)
  rw [← map_mul] at hA
  refine ⟨C₀⁻¹ * C, fun g hg i j => ?_⟩
  have he' : (C₀⁻¹ * C * ρ g * (C₀⁻¹ * C)⁻¹).1 =
      φ ((r, (ρ b).1.trace, (ρ (a * b)).1.trace), tr ρ g) := by
    simp only [φ, tr, ← conj_eq_pairEntries hr0 hDρ hA hB g, ← SpecialLinearGroup.coe_mul]
    congr 1
    simp [mul_assoc]
    rfl
  rw [he']
  refine hη g hg i j _ ?_
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨hp, (dist_pi_lt_iff hηr.1).2 fun k => ?_⟩
  fin_cases k <;> exact hclose _ (Or.inr ⟨g, hg, by simp⟩)

end Canon.CharacterVariety

end
