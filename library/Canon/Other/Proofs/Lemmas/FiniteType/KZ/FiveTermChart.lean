import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Phi
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Rectangle
import Mathlib.Tactic.Module

/-!
# The KZ flows in the five charts of a pentagon

Five elements `a, b, c, d, e` of a nilpotent space, cyclically neighbouring ones commuting and
with `[a, c] + [b, d] + [c, e] + [d, a] + [e, b] = 0`, define the form `Σ aᵢ dlog uᵢ` on the
open pentagon with dihedral coordinates `1 - uᵢ = uᵢ₋₂ uᵢ₊₂`. In the chart `(x, y) = (u₀, u₁)`,
the open unit square, it consists of two commuting flows. The next chart is reached by
`fiveTermTransition`, which has period five.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- Five elements as they occur in a five-term relation: neighbours commute and the commutators of
the others, taken cyclically, add to zero. -/
structure IsFiveTermFamily (I : Submodule ℂ 𝔸) (a b c d e : 𝔸) : Prop where
  mem_a : a ∈ I
  mem_b : b ∈ I
  mem_c : c ∈ I
  mem_d : d ∈ I
  mem_e : e ∈ I
  comm_ab : Commute a b
  comm_bc : Commute b c
  comm_cd : Commute c d
  comm_de : Commute d e
  comm_ea : Commute e a
  cyclic : (a * c - c * a) + (b * d - d * b) + (c * e - e * c) + (d * a - a * d) +
    (e * b - b * e) = 0

/-- The unit square. -/
def unitSquare : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- The part of a flow of the chart that is regular at zero; `w` is the other coordinate. -/
def chartRegular (B S : 𝔸) (w t : ℝ) : 𝔸 := kzRegular B t + ((w : ℂ) / (1 - t * w)) • S

/-- The flow in the first coordinate of the chart. -/
def chartFlowFst (a c S : 𝔸) (p : ℝ × ℝ) : 𝔸 := poleCoeff a (chartRegular c S p.2) p.1

/-- The flow in the second coordinate of the chart. -/
def chartFlowSnd (b e S : 𝔸) (p : ℝ × ℝ) : 𝔸 := poleCoeff b (chartRegular e S p.1) p.2

/-- The form of the chart. -/
def chartForm (a b c d e : 𝔸) : ℝ × ℝ → ℝ × ℝ →L[ℝ] 𝔸 :=
  planeForm (chartFlowFst a c (c - d + e)) (chartFlowSnd b e (c - d + e))

/-- The change from the chart `(u₁, u₂)` to the chart `(u₀, u₁)`. -/
def fiveTermTransition (p : ℝ × ℝ) : ℝ × ℝ := ((1 - p.2) / (1 - p.1 * p.2), p.1)

variable {I : Submodule ℂ 𝔸} {a b c d e : 𝔸}

namespace IsFiveTermFamily

variable (h : IsFiveTermFamily I a b c d e)
include h

theorem rotate : IsFiveTermFamily I b c d e a :=
  ⟨h.mem_b, h.mem_c, h.mem_d, h.mem_e, h.mem_a, h.comm_bc, h.comm_cd, h.comm_de, h.comm_ea,
    h.comm_ab, by rw [← h.cyclic]; abel⟩

theorem sub_add_mem : c - d + e ∈ I := I.add_mem (I.sub_mem h.mem_c h.mem_d) h.mem_e

end IsFiveTermFamily

theorem mul_lt_one_of_mem_unitSquare {p : ℝ × ℝ} (hp : p ∈ unitSquare) : p.1 * p.2 < 1 :=
  mul_lt_one_of_nonneg_of_lt_one_left hp.1.1.le hp.1.2 hp.2.2.le

theorem fiveTermTransition_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    fiveTermTransition p ∈ unitSquare := by
  have h1 : 0 < 1 - p.1 * p.2 := sub_pos.2 (mul_lt_one_of_mem_unitSquare hp)
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hp
  exact ⟨⟨div_pos (sub_pos.2 hy') h1, (div_lt_one h1).2 (by nlinarith)⟩, hx, hx'⟩

theorem fiveTermTransition_iterate_five {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    fiveTermTransition (fiveTermTransition (fiveTermTransition (fiveTermTransition
      (fiveTermTransition p)))) = p := by
  have h1 : 1 - p.1 * p.2 ≠ 0 := (sub_pos.2 (mul_lt_one_of_mem_unitSquare hp)).ne'
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hp
  obtain ⟨x, y⟩ := p
  dsimp only at *
  have h1' : 1 - y * x ≠ 0 := by rwa [mul_comm]
  have h2 : fiveTermTransition (fiveTermTransition (x, y)) =
      (1 - x * y, (1 - y) / (1 - x * y)) := by
    have : 1 - x ≠ 0 := (sub_pos.2 hx').ne'
    have h : 1 - (1 - y) / (1 - x * y) * x = (1 - x) / (1 - x * y) := by field_simp; ring
    simp only [fiveTermTransition, h]
    congr 1
    field_simp
  have h3 : fiveTermTransition (1 - x * y, (1 - y) / (1 - x * y)) =
      ((1 - x) / (1 - x * y), 1 - x * y) := by
    have : y ≠ 0 := hy.ne'
    have h : 1 - (1 - x * y) * ((1 - y) / (1 - x * y)) = y := by field_simp; ring
    simp only [fiveTermTransition, h]
    congr 1
    field_simp
    ring
  have h4 : fiveTermTransition ((1 - x) / (1 - x * y), 1 - x * y) = (y, (1 - x) / (1 - x * y)) := by
    have : x ≠ 0 := hx.ne'
    have h : 1 - (1 - x) / (1 - x * y) * (1 - x * y) = x := by field_simp; ring
    simp only [fiveTermTransition, h]
    congr 1
    field_simp
    ring
  have h5 : fiveTermTransition (y, (1 - x) / (1 - x * y)) = (x, y) := by
    have : 1 - y ≠ 0 := (sub_pos.2 hy').ne'
    have h : 1 - y * ((1 - x) / (1 - x * y)) = (1 - y) / (1 - x * y) := by field_simp; ring
    simp only [fiveTermTransition, h]
    congr 1
    field_simp
    ring
  rw [h2, h3, h4, h5]

section Coefficients

variable {x y : ℝ}

theorem ofReal_ne_zero_of_mem (hp : (x, y) ∈ unitSquare) :
    (x : ℂ) ≠ 0 ∧ (x : ℂ) - 1 ≠ 0 ∧ (y : ℂ) ≠ 0 ∧ (y : ℂ) - 1 ≠ 0 ∧ 1 - (x : ℂ) * y ≠ 0 := by
  have h1 : x * y < 1 := mul_lt_one_of_mem_unitSquare hp
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_cast <;>
    first | exact ne_of_gt (by linarith) | exact ne_of_lt (by linarith)

end Coefficients

theorem chartRegular_mem {B S : 𝔸} (hB : B ∈ I) (hS : S ∈ I) (w t : ℝ) :
    chartRegular B S w t ∈ I := I.add_mem (kzRegular_mem hB t) (I.smul_mem _ hS)

theorem continuousOn_chartRegular (B S : 𝔸) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (chartRegular B S w) (Ico 0 1) := by
  refine (continuousOn_kzRegular B).add ((continuousOn_const.div (by fun_prop) fun t ht => ?_).smul
    continuousOn_const)
  have : t * w < 1 := mul_lt_one_of_nonneg_of_lt_one_left ht.1 ht.2 hw.2
  norm_cast
  exact (sub_pos.2 this).ne'

theorem differentiableOn_chartFlowFst (a c S : 𝔸) :
    DifferentiableOn ℝ (chartFlowFst a c S) unitSquare := by
  intro p hp
  obtain ⟨h1, h2, -, -, h5⟩ := ofReal_ne_zero_of_mem (x := p.1) (y := p.2) hp
  unfold chartFlowFst poleCoeff chartRegular kzRegular
  simp only [div_eq_mul_inv]
  exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))

theorem differentiableOn_chartFlowSnd (b e S : 𝔸) :
    DifferentiableOn ℝ (chartFlowSnd b e S) unitSquare := by
  intro p hp
  obtain ⟨-, -, h3, h4, h5⟩ := ofReal_ne_zero_of_mem (x := p.1) (y := p.2) hp
  have h5' : 1 - (p.2 : ℂ) * p.1 ≠ 0 := by rwa [mul_comm]
  unfold chartFlowSnd poleCoeff chartRegular kzRegular
  simp only [div_eq_mul_inv]
  exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))

theorem hasDerivAt_div_one_sub_mul {u w : ℝ} (h : 1 - (u : ℂ) * w ≠ 0) :
    HasDerivAt (fun r : ℝ => (r : ℂ) / (1 - u * r)) (1 / (1 - u * w) ^ 2) w := by
  have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 w := by simpa using (hasDerivAt_id' w).ofReal_comp
  exact (hr.div ((hr.const_mul (u : ℂ)).const_sub 1) h).congr_deriv (by ring)

theorem fderiv_chartFlow_closed (a b c e S : 𝔸) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    fderiv ℝ (chartFlowFst a c S) p (0, 1) = fderiv ℝ (chartFlowSnd b e S) p (1, 0) := by
  obtain ⟨x, y⟩ := p
  have hU := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp
  obtain ⟨-, -, -, -, h5⟩ := ofReal_ne_zero_of_mem hp
  have h5' : 1 - (y : ℂ) * x ≠ 0 := by rwa [mul_comm]
  have h1 : HasDerivAt (fun r => chartFlowFst a c S (x, r))
      ((1 / (1 - (x : ℂ) * y) ^ 2) • S) y := by
    have := (((hasDerivAt_div_one_sub_mul h5).smul_const S).const_add (kzRegular c x)).const_add
      ((x : ℂ)⁻¹ • a)
    simpa [chartFlowFst, poleCoeff, chartRegular] using this
  have h2 : HasDerivAt (fun r => chartFlowSnd b e S (r, y))
      ((1 / (1 - (x : ℂ) * y) ^ 2) • S) x := by
    have := (((hasDerivAt_div_one_sub_mul h5').smul_const S).const_add (kzRegular e y)).const_add
      ((y : ℂ)⁻¹ • b)
    simpa [chartFlowSnd, poleCoeff, chartRegular, mul_comm (y : ℂ)] using this
  have e1 :=
    ((differentiableOn_chartFlowFst a c S).differentiableAt hU).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have e2 :=
    ((differentiableOn_chartFlowSnd b e S).differentiableAt hU).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact (e1.unique h1).trans (e2.unique h2).symm

namespace IsFiveTermFamily

variable (h : IsFiveTermFamily I a b c d e)
include h

theorem commute_chartFlow {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    Commute (chartFlowFst a c (c - d + e) p) (chartFlowSnd b e (c - d + e) p) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2, h3, h4, h5⟩ := ofReal_ne_zero_of_mem hp
  have h5' : 1 - (y : ℂ) * x ≠ 0 := by rwa [mul_comm]
  have hcyc : e * b = b * e - (a * c - c * a) - (b * d - d * b) - (c * e - e * c)
      - (d * a - a * d) := by
    linear_combination (norm := abel) h.cyclic
  simp only [Commute, SemiconjBy, chartFlowFst, chartFlowSnd, poleCoeff, chartRegular, kzRegular]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_smul_comm,
    h.comm_ab.eq, h.comm_bc.eq, h.comm_cd.eq, h.comm_de.eq, h.comm_ea.eq, hcyc]
  match_scalars <;> field_simp <;> ring

theorem exists_chartSolution [CompleteSpace 𝔸] {n : ℕ} (hI : I ^ n = ⊥) :
    ∃ Z, IsJointSolutionOn (chartForm a b c d e) Z unitSquare ∧ Z (1 / 2, 1 / 2) = 1 :=
  exists_rectangle_jointSolution hI (differentiableOn_chartFlowFst _ _ _)
    (differentiableOn_chartFlowSnd _ _ _) (fun _ hp => fderiv_chartFlow_closed a b c e _ hp)
    (fun _ hp => h.commute_chartFlow hp)
    (fun _ _ => ⟨poleCoeff_mem h.mem_a (chartRegular_mem h.mem_c h.sub_add_mem _ _),
      poleCoeff_mem h.mem_b (chartRegular_mem h.mem_e h.sub_add_mem _ _)⟩)
    (by norm_num [Set.mem_prod]) 1

end IsFiveTermFamily

/-- A solution in one chart gives, by the change of chart, a solution in the next one. -/
theorem IsJointSolutionOn.comp_fiveTermTransition {Z : ℝ × ℝ → 𝔸}
    (hZ : IsJointSolutionOn (chartForm a b c d e) Z unitSquare) :
    IsJointSolutionOn (chartForm b c d e a) (fun p => Z (fiveTermTransition p)) unitSquare := by
  intro p hp
  obtain ⟨x, y⟩ := p
  have hq := mul_lt_one_of_mem_unitSquare hp
  have hne : 1 - x * y ≠ 0 := (sub_pos.2 hq).ne'
  have hψ : HasFDerivAt (fun q : ℝ × ℝ => (1 - q.2) / (1 - q.1 * q.2))
      (fderiv ℝ (fun q : ℝ × ℝ => (1 - q.2) / (1 - q.1 * q.2)) (x, y)) (x, y) := by
    refine DifferentiableAt.hasFDerivAt ?_
    simp only [div_eq_mul_inv]
    fun_prop (disch := assumption)
  have hval : ∀ v : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => (1 - q.2) / (1 - q.1 * q.2)) (x, y) v =
      v.1 * ((1 - y) * y / (1 - x * y) ^ 2) + v.2 * ((x - 1) / (1 - x * y) ^ 2) := by
    intro v
    have d1 : HasDerivAt (fun r : ℝ => (1 - y) / (1 - r * y))
        ((1 - y) * y / (1 - x * y) ^ 2) x :=
      ((hasDerivAt_const x (1 - y)).div (((hasDerivAt_id' x).mul_const y).const_sub 1)
          hne).congr_deriv
        (by ring)
    have d2 : HasDerivAt (fun r : ℝ => (1 - r) / (1 - x * r)) ((x - 1) / (1 - x * y) ^ 2) y :=
      (((hasDerivAt_id' y).const_sub 1).div (((hasDerivAt_id' y).const_mul x).const_sub 1)
        hne).congr_deriv (by ring)
    have c1 : HasDerivAt (fun r : ℝ => (r, y)) ((1, 0) : ℝ × ℝ) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    have c2 : HasDerivAt (fun r : ℝ => (x, r)) ((0, 1) : ℝ × ℝ) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    have t1 := hψ.comp_hasDerivAt x c1
    have t2 := hψ.comp_hasDerivAt y c2
    have e1 := t1.unique d1
    have e2 := t2.unique d2
    conv_lhs => rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) by simp]
    simp only [map_add, map_smul, e1, e2, smul_eq_mul]
  refine ((hZ _ (fiveTermTransition_mem hp)).comp (x, y)
    (hψ.prodMk hasFDerivAt_fst)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  show chartForm a b c d e (fiveTermTransition (x, y))
      (fderiv ℝ (fun q : ℝ × ℝ => (1 - q.2) / (1 - q.1 * q.2)) (x, y) v, v.1) *
        Z (fiveTermTransition (x, y)) = chartForm b c d e a (x, y) v * Z (fiveTermTransition (x, y))
  rw [hval]
  refine congrArg (· * Z (fiveTermTransition (x, y))) ?_
  simp only [chartForm, planeForm_apply, fiveTermTransition, chartFlowFst, chartFlowSnd, poleCoeff,
    chartRegular, kzRegular]
  obtain ⟨h1, h2, h3, h4, h5⟩ := ofReal_ne_zero_of_mem hp
  have hx' : (1 - (x : ℂ)) ≠ 0 := fun h => h2 (by linear_combination -h)
  have hy' : (1 - (y : ℂ)) ≠ 0 := fun h => h4 (by linear_combination -h)
  have h5' : 1 - (y : ℂ) * x ≠ 0 := by rwa [mul_comm]
  simp only [← Complex.coe_smul]
  push_cast
  have eX : (1 - (y : ℂ)) / (1 - x * y) - 1 = y * (x - 1) / (1 - x * y) := by field_simp; ring
  have eW : 1 - (1 - (y : ℂ)) / (1 - x * y) * x = (1 - x) / (1 - x * y) := by field_simp; ring
  have eW' : 1 - (x : ℂ) * ((1 - y) / (1 - x * y)) = (1 - x) / (1 - x * y) := by
    rw [← eW]; ring
  rw [eX, eW, eW']
  match_scalars <;> field_simp <;> ring

end Canon.NilpotentODE
