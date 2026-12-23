/-
The Seiberg-Witten equations near a vortex along a closed orbit on small fields.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Framed
import Canon.Lemmas.SeibergWitten.VortexLine.OperatorBound
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator

/-!
# The equations on small fields

Near a vortex along a line the equations for a small field are at most as large as the field and its
derivatives.

## Main result

* `SeibergWitten.VortexLine.IsFramed.exists_norm_line_le`: the bound.
-/

open Complex SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ A B K : ℝ} {m : ℕ} {q α : ℂ → ℂ} {z : ℂ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

private theorem norm_pair_le (a b : ℂ) : ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖a‖ + ‖b‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

/-- The components of a small field. -/
private theorem norm_component_le (hx : DifferentiableAt ℝ x z) (h0 : ‖x z‖ ≤ K)
    (h1 : ‖fderiv ℝ x z‖ ≤ K) (i : Fin 2) : ‖x z i‖ ≤ K ∧
      (∀ v, ‖fderiv ℝ (fun w => x w i) z v‖ ≤ K * ‖v‖) ∧
        ‖wirtinger (fun w => x w i) z‖ ≤ K ∧ ‖wirtingerBar (fun w => x w i) z‖ ≤ K := by
  have h2 (v : ℂ) : ‖fderiv ℝ (fun w => x w i) z v‖ ≤ K * ‖v‖ := by
    rw [fderiv_coordinate hx]
    exact (PiLp.norm_apply_le _ i).trans
      (((fderiv ℝ x z).le_opNorm v).trans (by gcongr))
  refine ⟨(PiLp.norm_apply_le _ i).trans h0, h2, ?_, ?_⟩
  all_goals
    have h3 := h2 1
    have h4 := h2 I
    rw [norm_one, mul_one] at h3
    rw [norm_I, mul_one] at h4
  · rw [wirtinger, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    linarith
  · rw [wirtingerBar, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    linarith

section

variable (hx : DifferentiableAt ℝ x z) (h0 : ‖x z‖ ≤ K) (h1 : ‖fderiv ℝ x z‖ ≤ K) (hq : ‖q z‖ ≤ A)
include hx h0 h1 hq

private theorem norm_del_le (i : Fin 2) :
    ‖del q (fun w => x w i) z‖ ≤ (2 + A) * K ∧ ‖dbar q (fun w => x w i) z‖ ≤ (2 + A) * K := by
  obtain ⟨h2, -, h3, h4⟩ := norm_component_le hx h0 h1 i
  have h5 : ‖q z‖ * ‖x z i‖ ≤ A * K := mul_le_mul hq h2 (norm_nonneg _) ((norm_nonneg _).trans hq)
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, RCLike.norm_conj, Complex.norm_ofNat]
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_ofNat]
    linarith

private theorem norm_transport_le {ν : ℝ} {μ : ℂ} (hν : |ν| ≤ B) (hμ : ‖μ‖ ≤ B) :
    ‖transport q ν μ x z‖ ≤ 2 * B * (3 + A) * (1 + ‖z‖) * K ∧
      ‖cotransport q ν μ x z‖ ≤ 2 * B * (3 + A) * (1 + ‖z‖) * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans h0
  have hA : 0 ≤ A := (norm_nonneg _).trans hq
  have hB : 0 ≤ B := (norm_nonneg _).trans hμ
  have hv := norm_flow_le hν hμ le_rfl (z := z)
  set v := flow ν μ z
  have h2 := (norm_component_le hx h0 h1 0).1
  have h2' := (norm_component_le hx h0 h1 1).1
  have h3 := ((norm_component_le hx h0 h1 0).2.1 v).trans (mul_le_mul_of_nonneg_left hv hK)
  have h4 : ‖along q (fun w => x w 1) v z‖ ≤ 2 * B * ‖z‖ * ((2 + A) * K) := by
    obtain ⟨h5, h6⟩ := norm_del_le hx h0 h1 hq 1
    rw [along, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have h7 := mul_le_mul hv h5 (norm_nonneg _) (by positivity)
    have h8 := mul_le_mul hv h6 (norm_nonneg _) (by positivity)
    linarith
  have h5 : ‖I * ν * x z 0‖ ≤ B * K := by
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul hν h2 (norm_nonneg _) hB
  have h6 : ‖I * ν * x z 1‖ ≤ B * K := by
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul hν h2' (norm_nonneg _) hB
  have h7 : ‖μ * conj (x z 0)‖ ≤ B * K := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul hμ h2 (norm_nonneg _) hB
  have h8 : 0 ≤ B * A * K := by positivity
  have h9 : 0 ≤ B * K := by positivity
  constructor
  · refine (norm_pair_le _ _).trans ?_
    have h10 := norm_add_le (fderiv ℝ (fun w => x w 0) z v - I * ν * x z 0) (μ * conj (x z 0))
    have h11 := norm_sub_le (fderiv ℝ (fun w => x w 0) z v) (I * ν * x z 0)
    linarith
  · refine (norm_pair_le _ _).trans ?_
    have h10 := norm_sub_le (along q (fun w => x w 1) v z) (I * ν * x z 1)
    linarith

/-- A bound for the linearised vortex equation and its formal adjoint. -/
theorem norm_linearised_le (hα : ‖α z‖ ≤ 1) :
    ‖linearised κ q α x z‖ ≤ (4 + A + 2 * √(2 * κ)) * K ∧
      ‖adjointLinearised κ q α x z‖ ≤ (4 + A + 2 * √(2 * κ)) * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans h0
  have h2 (i : Fin 2) : ‖I * √(2 * κ) * conj (α z) * x z i‖ ≤ √(2 * κ) * K ∧
      ‖I * √(2 * κ) * α z * x z i‖ ≤ √(2 * κ) * K := by
    have h3 : √(2 * κ) * ‖α z‖ * ‖x z i‖ ≤ √(2 * κ) * K := by
      rw [mul_assoc]
      gcongr
      exact (mul_le_of_le_one_left (norm_nonneg _) hα).trans (norm_component_le hx h0 h1 i).1
    simpa only [norm_mul, norm_I, one_mul, RCLike.norm_conj, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), and_self] using h3
  obtain ⟨-, -, h3, h4⟩ := norm_component_le hx h0 h1 0
  obtain ⟨h5, h6⟩ := norm_del_le hx h0 h1 hq 1
  constructor
  · refine (norm_pair_le _ _).trans ?_
    have h7 := norm_add_le (2 * wirtinger (fun w => x w 0) z) (I * √(2 * κ) * conj (α z) * x z 1)
    have h8 := norm_sub_le (dbar q (fun w => x w 1) z) (I * √(2 * κ) * α z * x z 0)
    rw [norm_mul 2, Complex.norm_ofNat] at h7
    linarith [(h2 1).1, (h2 0).2]
  · refine (norm_pair_le _ _).trans ?_
    have h7 := norm_add_le (-(2 * wirtingerBar (fun w => x w 0) z))
      (I * √(2 * κ) * conj (α z) * x z 1)
    have h8 := norm_sub_le (-del q (fun w => x w 1) z) (I * √(2 * κ) * α z * x z 0)
    rw [norm_neg, norm_mul 2, Complex.norm_ofNat] at h7
    rw [norm_neg] at h8
    linarith [(h2 1).1, (h2 0).2]

end

private theorem norm_bracket_le {x y : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K)
    (hK : K ≤ 1) : ‖bracketFirst κ x y‖ ≤ 3 * √(2 * κ) * K ∧
      ‖bracketSecond κ x y x y‖ ≤ 3 * √(2 * κ) * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hx
  have h1 {a b : ℂ} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) : ‖a‖ * ‖b‖ ≤ K :=
    (mul_le_mul ha hb (norm_nonneg _) hK0).trans (mul_le_of_le_one_left hK0 hK)
  have hx' (i : Fin 2) := (PiLp.norm_apply_le x i).trans hx
  have hy' (i : Fin 2) := (PiLp.norm_apply_le y i).trans hy
  have h2 {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ ≤ 3 * K) :
      ‖(√(2 * κ) : ℂ) • v‖ ≤ 3 * √(2 * κ) * K := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans_eq (by ring)
  refine ⟨h2 ((norm_pair_le _ _).trans ?_), h2 ((norm_pair_le _ _).trans ?_)⟩
  · have h3 := norm_sub_le (I * conj (x 0) * y 1) (I * y 0 * x 1)
    simp only [norm_mul, norm_I, one_mul, RCLike.norm_conj] at h3 ⊢
    linarith [h1 (hx' 1) (hy' 1), h1 (hx' 0) (hy' 1), h1 (hy' 0) (hx' 1)]
  · have h3 := norm_sub_le (x 1 * conj (x 1)) (y 1 * conj (y 1))
    have h4 := norm_sub_le (-(I * x 0 * x 1)) (I * conj (y 0) * y 1)
    simp only [norm_neg, norm_mul, norm_div, norm_I, one_mul, RCLike.norm_conj,
      Complex.norm_ofNat] at h3 h4 ⊢
    linarith [h1 (hx' 1) (hx' 1), h1 (hy' 1) (hy' 1), h1 (hx' 0) (hx' 1), h1 (hy' 0) (hy' 1)]

/-- **The equations on small fields.** -/
theorem IsFramed.exists_norm_line_le (h : IsFramed κ m q α) {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν : ∀ t, |ν t| ≤ B) (hμ : ∀ t, ‖μ t‖ ≤ B) :
    ∃ C : ℝ, ∀ ρ, 1 ≤ ρ → ∀ (x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (p : ℝ × ℂ) (K : ℝ), K ≤ 1 →
      DifferentiableAt ℝ (fun p : ℝ × ℂ => x p.1 p.2) p →
      DifferentiableAt ℝ (fun p : ℝ × ℂ => y p.1 p.2) p → ‖x p.1 p.2‖ ≤ K → ‖y p.1 p.2‖ ≤ K →
      ‖fderiv ℝ (fun p : ℝ × ℂ => x p.1 p.2) p‖ ≤ K →
      ‖fderiv ℝ (fun p : ℝ × ℂ => y p.1 p.2) p‖ ≤ K →
      ‖lineFirst κ q α ρ ν μ x y p.1 p.2‖ ≤
          C * ((1 + ‖p.2‖) * (ρ * K + ‖translationMode κ q α p.2‖)) ∧
        ‖lineSecond κ q α ρ ν μ x y p.1 p.2‖ ≤ C * ((1 + ‖p.2‖) * (ρ * K)) := by
  obtain ⟨A, hA⟩ := h.exists_connection_le 0
  have hq (z : ℂ) : ‖q z‖ ≤ A := by simpa using (hA z).1
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hq 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hμ 0)
  set σ := √(2 * κ)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hslice {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {p : ℝ × ℂ} {K : ℝ}
      (hx : DifferentiableAt ℝ (fun p : ℝ × ℂ => x p.1 p.2) p)
      (h1 : ‖fderiv ℝ (fun p : ℝ × ℂ => x p.1 p.2) p‖ ≤ K) :
      ‖deriv (fun s => x s p.2) p.1‖ ≤ K ∧ DifferentiableAt ℝ (x p.1) p.2 ∧
        ‖fderiv ℝ (x p.1) p.2‖ ≤ K := by
    have h2 := hx.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h3 := HasFDerivAt.comp (g := fun p : ℝ × ℂ => x p.1 p.2) p.2 hx.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    refine ⟨?_, h3.differentiableAt, ?_⟩
    · refine (congrArg norm h2.deriv).trans_le ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      simpa using h1
    · refine (congrArg norm h3.fderiv).trans_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp)).trans h1
  refine ⟨1 + 2 * B * (3 + A) + 2 * B + (4 + A + 5 * σ),
    fun ρ hρ x y p K hK hx hy hx0 hy0 hx1 hy1 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hslice hx hx1
  obtain ⟨b1, b2, b3⟩ := hslice hy hy1
  have hα := h.isVortex.norm_le_one p.2
  have c1 := (norm_transport_le a2 hx0 a3 (hq p.2) (hν p.1) (hμ p.1)).1
  have c2 := (norm_transport_le b2 hy0 b3 (hq p.2) (hν p.1) (hμ p.1)).2
  have c3 := (norm_linearised_le (κ := κ) a2 hx0 a3 (hq p.2) hα).1
  have c4 := (norm_linearised_le (κ := κ) b2 hy0 b3 (hq p.2) hα).2
  obtain ⟨c5, c6⟩ := norm_bracket_le (κ := κ) hx0 hy0 hK
  have c7 := norm_flow_le (hν p.1) (hμ p.1) le_rfl (z := p.2)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hx0
  set M := 1 + ‖p.2‖ with hM
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (norm_nonneg _)
  have d1 : K ≤ ρ * K := le_mul_of_one_le_left hK0 hρ
  have d2 : ρ * K ≤ M * (ρ * K) := le_mul_of_one_le_left (hK0.trans d1) hM1
  have d3 : M * K ≤ M * (ρ * K) := by gcongr
  have d4 := mul_le_mul_of_nonneg_left d3 (by positivity : 0 ≤ 2 * B * (3 + A))
  have d5 := mul_le_mul_of_nonneg_left d2 (by positivity : 0 ≤ 4 + A + 5 * σ)
  constructor
  · set m := ‖translationMode κ q α p.2‖ with hm
    have e1 := norm_add_le (I • (deriv (fun s => x s p.2) p.1 +
      transport q (ν p.1) (μ p.1) (x p.1) p.2 +
        flow (ν p.1) (μ p.1) p.2 • translationMode κ q α p.2))
      ((ρ : ℂ) • (adjointLinearised κ q α (y p.1) p.2 + bracketFirst κ (x p.1 p.2) (y p.1 p.2)))
    rw [norm_smul, norm_I, one_mul, norm_smul, norm_real, Real.norm_of_nonneg (by positivity)] at e1
    have e2 := norm_add₃_le (a := deriv (fun s => x s p.2) p.1)
      (b := transport q (ν p.1) (μ p.1) (x p.1) p.2)
      (c := flow (ν p.1) (μ p.1) p.2 • translationMode κ q α p.2)
    rw [norm_smul, ← hm] at e2
    have e3 : ‖flow (ν p.1) (μ p.1) p.2‖ * m ≤ 2 * B * (M * m) := by
      rw [← mul_assoc]
      gcongr
      refine c7.trans ?_
      gcongr
      linarith
    have e4 := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add c4 c5))
      (by positivity : 0 ≤ ρ)
    have e5 : 0 ≤ (1 + 2 * B * (3 + A) + (4 + A + 5 * σ)) * (M * m) := by positivity
    have e6 : 0 ≤ 2 * B * (M * (ρ * K)) := by positivity
    refine e1.trans ?_
    linarith
  · have e1 := norm_sub_le ((ρ : ℂ) • (linearised κ q α (x p.1) p.2 +
      bracketSecond κ (x p.1 p.2) (y p.1 p.2) (x p.1 p.2) (y p.1 p.2)))
      (I • (deriv (fun s => y s p.2) p.1 + cotransport q (ν p.1) (μ p.1) (y p.1) p.2))
    rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity), norm_smul, norm_I, one_mul] at e1
    have e4 := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add c3 c6))
      (by positivity : 0 ≤ ρ)
    have e6 : 0 ≤ 2 * B * (M * (ρ * K)) := by positivity
    have e7 := norm_add_le (deriv (fun s => y s p.2) p.1)
      (cotransport q (ν p.1) (μ p.1) (y p.1) p.2)
    refine e1.trans ?_
    linarith

end SeibergWitten.VortexLine
