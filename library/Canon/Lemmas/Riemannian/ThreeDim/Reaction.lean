/-
The algebra of Hamilton's pinching estimates in dimension three.
-/
import Canon.Lemmas.Riemannian.ThreeDim.Diagonalization
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Reaction terms of Ricci flow in dimension three

In dimension three the Ricci tensor with eigenvalues `a, b, c` with respect to the metric evolves
by the reaction `a' = a (b + c) + (b - c)²` and cyclically. This file proves the two inequalities
of Hamilton's pinching estimates for this reaction, for numbers and for a pair of matrices
`G` (metric) and `S` (Ricci tensor).

* `Riemannian.ThreeDim.least_reaction`: the least eigenvalue over the sum does not decrease.
* `Riemannian.ThreeDim.quartic_ge`: Hamilton's quartic is at least
  `(3/2) ε² |Ric|² |Ric°|²` on the cone `Ric ≥ ε R`.
* `Riemannian.ThreeDim.null_vector_reaction`: the null vector condition for `Ric ≥ ε R g`.
* `Riemannian.ThreeDim.traceless_reaction`: the reaction of `|Ric°|² / R ^ γ` is not positive for
  `γ = 2 - δ`, `δ ≤ 3 ε²`, in traces of powers of `G⁻¹ * S`.
-/

open Matrix

namespace Riemannian

namespace ThreeDim

/-- The reaction does not decrease the ratio of the least eigenvalue to the sum. -/
theorem least_reaction {a b c : ℝ} (hab : a ≤ b) (hac : a ≤ c) (hbc : 0 ≤ b + c) :
    2 * a * (a ^ 2 + b ^ 2 + c ^ 2) ≤ (a + b + c) * (a * (b + c) + (b - c) ^ 2) := by
  nlinarith [mul_nonneg (sq_nonneg a) (add_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hac)),
    mul_nonneg hbc (sq_nonneg (b - c))]

/-- Hamilton's quartic in three numbers. -/
def quartic (a b c : ℝ) : ℝ :=
  a ^ 2 * (a - b) * (a - c) + b ^ 2 * (b - a) * (b - c) + c ^ 2 * (c - a) * (c - b)

/-- The bound of the quartic for three numbers in decreasing order. -/
theorem quartic_ge_of_le {a b c m : ℝ} (hba : b ≤ a) (hcb : c ≤ b) (hm : 0 ≤ m) (hmc : m ≤ c) :
    m ^ 2 * ((a - b) ^ 2 + (a - c) * (b - c)) ≤ quartic a b c := by
  have hc : 0 ≤ c := hm.trans hmc
  have h1 : m ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hm (by linarith) 2
  have h2 : m ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hm hmc 2
  have he : quartic a b c = (a - b) ^ 2 * (a ^ 2 + (a + b) * (b - c)) +
      c ^ 2 * ((a - c) * (b - c)) := by
    unfold quartic
    ring
  have h3 : m ^ 2 ≤ a ^ 2 + (a + b) * (b - c) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ a + b) (sub_nonneg.2 hcb)]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (a - b)),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith : 0 ≤ a - c) (sub_nonneg.2 hcb))]

/-- The bound of the quartic for three numbers in any order. -/
theorem quartic_ge_aux {a b c m : ℝ} (hm : 0 ≤ m) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) :
    m ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) ≤ quartic a b c := by
  have key : ∀ x y z : ℝ, y ≤ x → z ≤ y → m ≤ z →
      m ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) ≤ quartic x y z :=
    fun x y z hxy hyz hz => by linear_combination quartic_ge_of_le hxy hyz hm hz
  rcases le_total b a with hba | hab <;> rcases le_total c b with hcb | hbc <;>
    rcases le_total c a with hca | hac
  all_goals first
    | exact key a b c (by linarith) (by linarith) hc
    | (have h := key a c b (by linarith) (by linarith) hb; unfold quartic at *; linarith)
    | (have h := key b a c (by linarith) (by linarith) hc; unfold quartic at *; linarith)
    | (have h := key b c a (by linarith) (by linarith) ha; unfold quartic at *; linarith)
    | (have h := key c a b (by linarith) (by linarith) hb; unfold quartic at *; linarith)
    | (have h := key c b a (by linarith) (by linarith) ha; unfold quartic at *; linarith)

/-- Hamilton's bound of the quartic on the cone where every number is at least `ε` times the
sum. -/
theorem quartic_ge {a b c ε : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ a + b + c)
    (ha : ε * (a + b + c) ≤ a) (hb : ε * (a + b + c) ≤ b) (hc : ε * (a + b + c) ≤ c) :
    3 / 2 * ε ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) *
      (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3) ≤ quartic a b c := by
  have h0 := mul_nonneg hε hR
  have hN : ε ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ (ε * (a + b + c)) ^ 2 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
    nlinarith [mul_nonneg (h0.trans ha) (h0.trans hb), mul_nonneg (h0.trans hb) (h0.trans hc),
      mul_nonneg (h0.trans hc) (h0.trans ha)]
  have hP : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  calc _ = ε ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) *
        (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by ring
    _ ≤ (ε * (a + b + c)) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) :=
        mul_le_mul_of_nonneg_right hN hP
    _ ≤ _ := quartic_ge_aux h0 ha hb hc

/-- The reaction of `|Ric°|²` in three numbers is governed by the quartic. -/
theorem traceless_reaction_eq (a b c : ℝ) :
    let R := a + b + c
    let N := a ^ 2 + b ^ 2 + c ^ 2
    let Q := a ^ 3 + b ^ 3 + c ^ 3
    R * (26 / 3 * R * N - 8 * Q - 2 * R ^ 3) = 4 * N * (N - R ^ 2 / 3) - 4 * quartic a b c := by
  simp only [quartic]
  ring

variable {G S : Matrix (Fin 3) (Fin 3) ℝ}

/-- **The reaction of `|Ric°|² / R ^ (2 - δ)`** in dimension three, in the traces of the powers
of `G⁻¹ * S`: if `S ≥ ε R G` and `δ ≤ 3 ε²`, then `R (|Ric°|²)' ≤ (2 - δ) R' |Ric°|²`, where
`R' = 2 N` and `(|Ric°|²)' = (26/3) R N - 8 Q - 2 R³`. -/
theorem traceless_reaction (hG : G.PosDef) (hS : S.IsSymm) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hR : 0 ≤ (G⁻¹ * S).trace) (hp : (S - (ε * (G⁻¹ * S).trace) • G).PosSemidef)
    (hδ : δ ≤ 3 * ε ^ 2) :
    let R := (G⁻¹ * S).trace
    let N := ((G⁻¹ * S) ^ 2).trace
    let Q := ((G⁻¹ * S) ^ 3).trace
    R * (26 / 3 * R * N - 8 * Q - 2 * R ^ 3) ≤ (2 - δ) * (2 * N) * (N - R ^ 2 / 3) := by
  intro R N Q
  obtain ⟨P, d, hP, hd⟩ := exists_congr_one_diagonal hG hS
  have hR' : R = d 0 + d 1 + d 2 := by
    simpa [R, Fin.sum_univ_three] using trace_pow_inv_mul hP hd 1
  have hN' : N = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    simpa [N, Fin.sum_univ_three] using trace_pow_inv_mul hP hd 2
  have hQ' : Q = d 0 ^ 3 + d 1 ^ 3 + d 2 ^ 3 := by
    simpa [Q, Fin.sum_univ_three] using trace_pow_inv_mul hP hd 3
  have hlo : ∀ i, ε * (d 0 + d 1 + d 2) ≤ d i := fun i =>
    hR' ▸ le_of_posSemidef_sub hP hd hp i
  have hR0 : 0 ≤ d 0 + d 1 + d 2 := hR' ▸ hR
  have hq := quartic_ge hε hR0 (hlo 0) (hlo 1) (hlo 2)
  rw [hR', hN', hQ', traceless_reaction_eq]
  have hP0 : 0 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 - (d 0 + d 1 + d 2) ^ 2 / 3 := by
    nlinarith [sq_nonneg (d 0 - d 1), sq_nonneg (d 1 - d 2), sq_nonneg (d 2 - d 0)]
  have hNP : 0 ≤ (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) *
      (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 - (d 0 + d 1 + d 2) ^ 2 / 3) :=
    mul_nonneg (by positivity) hP0
  nlinarith [mul_le_mul_of_nonneg_right hδ hNP]

/-- The traces satisfy `R² / 3 ≤ N`, with no condition of positivity. -/
theorem sq_trace_le (hG : G.PosDef) (hS : S.IsSymm) :
    (G⁻¹ * S).trace ^ 2 / 3 ≤ ((G⁻¹ * S) ^ 2).trace := by
  obtain ⟨P, d, hP, hd⟩ := exists_congr_one_diagonal hG hS
  have h1 : (G⁻¹ * S).trace = d 0 + d 1 + d 2 := by
    simpa [Fin.sum_univ_three] using trace_pow_inv_mul hP hd 1
  rw [h1, trace_pow_inv_mul hP hd 2, Fin.sum_univ_three]
  nlinarith [sq_nonneg (d 0 - d 1), sq_nonneg (d 1 - d 2), sq_nonneg (d 2 - d 0)]

/-- On the cone `S ≥ 0` the trace dominates the norm: `N ≤ R²`. -/
theorem trace_sq_le (hG : G.PosDef) (hS : S.PosSemidef) :
    ((G⁻¹ * S) ^ 2).trace ≤ (G⁻¹ * S).trace ^ 2 := by
  have hS' : S.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
      hS.isHermitian
  obtain ⟨P, d, hP, hd⟩ := exists_congr_one_diagonal hG hS'
  have h0 : ∀ i, 0 ≤ d i := fun i => le_of_posSemidef_sub hP hd (c := 0) (by simpa using hS) i
  have h1 : (G⁻¹ * S).trace = d 0 + d 1 + d 2 := by
    simpa [Fin.sum_univ_three] using trace_pow_inv_mul hP hd 1
  rw [h1, trace_pow_inv_mul hP hd 2, Fin.sum_univ_three]
  nlinarith [mul_nonneg (h0 0) (h0 1), mul_nonneg (h0 1) (h0 2), mul_nonneg (h0 2) (h0 0)]

/-- **The null vector condition of pinching** in dimension three. On a null vector of
`S - ε R G ≥ 0` the time derivative `S' - ε R' G + 2 ε R S` of that form is not negative, where
`S' = (2 N - R²) G + 3 R S - 6 S G⁻¹ S` is the reaction of the Ricci tensor in coordinates,
`R' = 2 N` and `G' = -2 S`. -/
theorem null_vector_reaction (hG : G.PosDef) (hS : S.IsSymm) {ε : ℝ} (hε : 0 ≤ ε)
    (hR : 0 < (G⁻¹ * S).trace) (hp : (S - (ε * (G⁻¹ * S).trace) • G).PosSemidef)
    {v : Fin 3 → ℝ} (hv : v ⬝ᵥ ((S - (ε * (G⁻¹ * S).trace) • G) *ᵥ v) = 0) :
    let R := (G⁻¹ * S).trace
    let N := ((G⁻¹ * S) ^ 2).trace
    0 ≤ v ⬝ᵥ (((2 * N - R ^ 2 - 2 * ε * N) • G + ((3 + 2 * ε) * R) • S - (6 : ℝ) • (S * G⁻¹ * S)) *ᵥ
      v) := by
  intro R N
  obtain ⟨P, d, hP, hd⟩ := exists_congr_one_diagonal hG hS
  have hR' : R = d 0 + d 1 + d 2 := by
    simpa [R, Fin.sum_univ_three] using trace_pow_inv_mul hP hd 1
  have hN' : N = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    simpa [N, Fin.sum_univ_three] using trace_pow_inv_mul hP hd 2
  have hlo : ∀ i, ε * R ≤ d i := le_of_posSemidef_sub hP hd hp
  obtain ⟨w, rfl⟩ : ∃ w, v = P *ᵥ w :=
    ⟨(Pᵀ * G) *ᵥ v, by rw [mulVec_mulVec, mul_eq_one_comm.1 hP, one_mulVec]⟩
  have hform : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ),
      (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) = w ⬝ᵥ ((Pᵀ * A * P) *ᵥ w) := fun A => by
    rw [← mulVec_mulVec w (Pᵀ * A) P, ← mulVec_mulVec (P *ᵥ w) Pᵀ A,
      dotProduct_mulVec w Pᵀ, vecMul_transpose]
  have hSGS : Pᵀ * (S * G⁻¹ * S) * P = diagonal (fun i => d i * d i) := by
    rw [inv_eq_mul_transpose hP, ← diagonal_mul_diagonal, ← hd]
    simp [mul_assoc]
  have e1 : Pᵀ * (S - (ε * R) • G) * P = diagonal (fun i => d i - ε * R) := by
    rw [show Pᵀ * (S - (ε * R) • G) * P = Pᵀ * S * P - (ε * R) • (Pᵀ * G * P) by
      simp [mul_sub, sub_mul], hP, hd]
    ext i j
    rcases eq_or_ne i j with rfl | h <;> simp [diagonal, *]
  have e2 : Pᵀ * ((2 * N - R ^ 2 - 2 * ε * N) • G + ((3 + 2 * ε) * R) • S
      - (6 : ℝ) • (S * G⁻¹ * S)) * P =
      diagonal (fun i => 2 * N - R ^ 2 - 2 * ε * N + (3 + 2 * ε) * R * d i - 6 * (d i * d i)) := by
    rw [show Pᵀ * ((2 * N - R ^ 2 - 2 * ε * N) • G + ((3 + 2 * ε) * R) • S
        - (6 : ℝ) • (S * G⁻¹ * S)) * P = (2 * N - R ^ 2 - 2 * ε * N) • (Pᵀ * G * P) +
        ((3 + 2 * ε) * R) • (Pᵀ * S * P) - (6 : ℝ) • (Pᵀ * (S * G⁻¹ * S) * P) by
      simp [mul_add, add_mul, mul_sub, sub_mul], hP, hd, hSGS]
    ext i j
    rcases eq_or_ne i j with rfl | h <;> simp [diagonal, *]
  rw [hform, e1] at hv
  rw [hform, e2]
  simp only [mulVec_diagonal, dotProduct] at hv ⊢
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun i _ => by
    nlinarith [sq_nonneg (w i), sub_nonneg.2 (hlo i)]).1 hv
  refine Finset.sum_nonneg fun i hi => ?_
  rcases eq_or_ne (w i) 0 with h | h
  · simp [h]
  have hdi : d i = ε * R := by
    have := hz i hi
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' h
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right h)
  have hd0 : ∀ j, 0 ≤ d j := fun j => (mul_nonneg hε hR.le).trans (hlo j)
  have key : 0 ≤ R * (2 * N - R ^ 2 - 2 * ε * N + (3 + 2 * ε) * R * d i - 6 * (d i * d i)) := by
    have hmin : ∀ j, d i ≤ d j := fun j => hdi ▸ hlo j
    have h0 : R * (2 * N - R ^ 2 - 2 * ε * N + (3 + 2 * ε) * R * d i - 6 * (d i * d i)) =
        R * (2 * N - R ^ 2 + 3 * R * d i - 4 * (d i * d i)) - 2 * d i * N := by
      rw [hdi]
      ring
    rw [h0, hR', hN']
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · linear_combination least_reaction (hmin 1) (hmin 2) (add_nonneg (hd0 1) (hd0 2))
    · linear_combination least_reaction (hmin 0) (hmin 2) (add_nonneg (hd0 0) (hd0 2))
    · linear_combination least_reaction (hmin 0) (hmin 1) (add_nonneg (hd0 0) (hd0 1))
  nlinarith [mul_nonneg (nonneg_of_mul_nonneg_right key hR) (sq_nonneg (w i))]

end ThreeDim

end Riemannian
