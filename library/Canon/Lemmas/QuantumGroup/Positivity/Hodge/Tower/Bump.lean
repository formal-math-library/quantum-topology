/-
The cut-off functions of the pivots of a projective bundle.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.Coordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cut-off functions of the pivots

The coefficients of a line in a frame are determined up to a common scalar.  The weight of the
pivot `j` is a smooth function of the share of the coefficient `j` in the square norm, zero where
this share is small; the weights add up to one, and where the weight of `j` is not zero the fibre
coordinates of the chart with pivot `j` are bounded.

* `HodgeRiemann.ChartAtlas.pivotWeight`: the weights.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.stepBump`: the partition of unity of the bundle.
-/

open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann.ChartAtlas

variable {r : ℕ}

/-- The share of the coefficient `j` in the square norm of a vector of coefficients. -/
def share (c : Fin (r + 1) → ℂ) (j : Fin (r + 1)) : ℝ :=
  ‖c j‖ ^ 2 / ∑ k, ‖c k‖ ^ 2

/-- The cut-off of a share, zero up to `1 / (r + 2)`. -/
def shareCut (c : Fin (r + 1) → ℂ) (j : Fin (r + 1)) : ℝ :=
  expNegInvGlue (share c j - ((r : ℝ) + 2)⁻¹)

/-- The weight of the pivot `j` at a line with coefficients `c`. -/
def pivotWeight (c : Fin (r + 1) → ℂ) (j : Fin (r + 1)) : ℝ :=
  shareCut c j / ∑ k, shareCut c k

theorem sum_normSq_pos {c : Fin (r + 1) → ℂ} (hc : c ≠ 0) : 0 < ∑ k, ‖c k‖ ^ 2 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
  exact Finset.sum_pos' (fun k _ => sq_nonneg _)
    ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.2 hk) 2⟩

theorem sum_share {c : Fin (r + 1) → ℂ} (hc : c ≠ 0) : ∑ k, share c k = 1 := by
  simp only [share, ← Finset.sum_div]
  exact div_self (sum_normSq_pos hc).ne'

theorem sum_shareCut_pos {c : Fin (r + 1) → ℂ} (hc : c ≠ 0) : 0 < ∑ k, shareCut c k := by
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := (Finset.univ : Finset (Fin (r + 1))))
    (f := fun _ => ((r : ℝ) + 2)⁻¹) (g := share c) <| by
      rw [sum_share hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← div_eq_mul_inv, div_lt_one (by positivity)]
      push_cast
      linarith
  exact Finset.sum_pos' (fun k _ => expNegInvGlue.nonneg _)
    ⟨k, Finset.mem_univ k, expNegInvGlue.pos_of_pos (sub_pos.2 hk)⟩

theorem pivotWeight_nonneg (c : Fin (r + 1) → ℂ) (j : Fin (r + 1)) : 0 ≤ pivotWeight c j :=
  div_nonneg (expNegInvGlue.nonneg _) (Finset.sum_nonneg fun _ _ => expNegInvGlue.nonneg _)

theorem sum_pivotWeight {c : Fin (r + 1) → ℂ} (hc : c ≠ 0) : ∑ j, pivotWeight c j = 1 := by
  simp only [pivotWeight, ← Finset.sum_div]
  exact div_self (sum_shareCut_pos hc).ne'

/-- The weights depend only on the line. -/
theorem pivotWeight_smul {a : ℂ} (ha : a ≠ 0) (c : Fin (r + 1) → ℂ) :
    pivotWeight (a • c) = pivotWeight c := by
  have h : share (a • c) = share c := funext fun j => by
    simp only [share, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 ha))
  funext j
  simp only [pivotWeight, shareCut, h]

/-- Where the weight of `j` is not zero the share of `j` is bounded below. -/
theorem le_share {c : Fin (r + 1) → ℂ} {j : Fin (r + 1)} (h : pivotWeight c j ≠ 0) :
    ((r : ℝ) + 2)⁻¹ ≤ share c j := by
  by_contra hlt
  exact h (by rw [pivotWeight, shareCut,
    expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_le.1 hlt).le), zero_div])

theorem contDiffAt_share {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Fin (r + 1) → ℂ} {x : E} (hc : ContDiffAt ℝ ∞ c x) (hx : c x ≠ 0)
    (j : Fin (r + 1)) : ContDiffAt ℝ ∞ (fun y => share (c y) j) x := by
  have h : ∀ k, ContDiffAt ℝ ∞ (fun y => ‖c y k‖ ^ 2) x := fun k =>
    (contDiff_norm_sq ℝ).contDiffAt.comp x (contDiffAt_pi.1 hc k)
  exact (h j).div (ContDiffAt.sum fun k _ => h k) (sum_normSq_pos hx).ne'

theorem contDiffAt_pivotWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Fin (r + 1) → ℂ} {x : E} (hc : ContDiffAt ℝ ∞ c x) (hx : c x ≠ 0)
    (j : Fin (r + 1)) : ContDiffAt ℝ ∞ (fun y => pivotWeight (c y) j) x := by
  have h : ∀ k, ContDiffAt ℝ ∞ (fun y => shareCut (c y) k) x := fun k =>
    expNegInvGlue.contDiff.contDiffAt.comp x
      ((contDiffAt_share hc hx k).sub contDiffAt_const)
  exact (h j).div (ContDiffAt.sum fun k _ => h k) (sum_shareCut_pos hx).ne'

namespace ProjectiveFrame

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m]
  (F : ProjectiveFrame X m r)

/-- The bump function of the chart `p` of the bundle, read in the chart `q`. -/
def stepBump (p q : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) : ℝ :=
  X.bump p.1 q.1 (baseProj d r w) * pivotWeight (F.lineCoeff q p.1 w) p.2

theorem stepBump_eq_zero {p q : ι × Fin (r + 1)} {w : Fin (d + r) → ℂ}
    (h : baseProj d r w ∉ tsupport (X.bump p.1 q.1)) : F.stepBump p q w = 0 := by
  rw [stepBump, image_eq_zero_of_notMem_tsupport h, zero_mul]

theorem stepBump_nonneg (p q : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    0 ≤ F.stepBump p q w :=
  mul_nonneg (X.bump_nonneg _ _ _) (pivotWeight_nonneg _ _)

theorem contDiff_stepBump (p q : ι × Fin (r + 1)) : ContDiff ℝ ∞ (F.stepBump p q) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : baseProj d r w ∈ tsupport (X.bump p.1 q.1)
  · have hd := X.tsupport_bump p.1 q.1 hw
    exact ((X.bump_smooth p.1 q.1).contDiffAt.comp w
      ((baseProj d r).contDiff.restrict_scalars ℝ).contDiffAt).mul
      (contDiffAt_pivotWeight ((F.contDiffAt_lineCoeff hd).restrict_scalars ℝ)
        (F.lineCoeff_ne_zero hd) p.2)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((isClosed_tsupport _).preimage
      (baseProj d r).continuous).isOpen_compl.mem_nhds hw] with y hy
    exact F.stepBump_eq_zero hy

theorem sum_stepBump (q : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    ∑ p, F.stepBump p q w = 1 := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun σ _ => ?_).trans (X.sum_bump q.1 (baseProj d r w))
  simp only [stepBump, ← Finset.mul_sum]
  by_cases hw : baseProj d r w ∈ tsupport (X.bump σ q.1)
  · rw [sum_pivotWeight (F.lineCoeff_ne_zero (X.tsupport_bump σ q.1 hw)), mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]

theorem tsupport_stepBump_subset (p q : ι × Fin (r + 1)) :
    tsupport (F.stepBump p q) ⊆ F.stepDom q p := by
  intro w hw
  have hb : baseProj d r w ∈ tsupport (X.bump p.1 q.1) := by
    by_contra h
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hw
    filter_upwards [((isClosed_tsupport _).preimage
      (baseProj d r).continuous).isOpen_compl.mem_nhds h] with y hy
    exact F.stepBump_eq_zero hy
  have hd := X.tsupport_bump p.1 q.1 hb
  refine ⟨hd, fun h0 => ?_⟩
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hw
  have hc := (contDiffAt_share ((F.contDiffAt_lineCoeff hd).restrict_scalars ℝ)
    (F.lineCoeff_ne_zero hd) p.2).continuousAt
  have hlt : share (F.lineCoeff q p.1 w) p.2 < ((r : ℝ) + 2)⁻¹ := by
    simp only [share, h0, norm_zero, zero_pow two_ne_zero, zero_div]
    positivity
  filter_upwards [hc.eventually_lt continuousAt_const hlt] with y hy
  show F.stepBump p q y = 0
  rw [stepBump, mul_eq_zero]
  exact Or.inr (by_contra fun h => (le_share h).not_gt hy)

theorem hasCompactSupport_stepBump (p : ι × Fin (r + 1)) : HasCompactSupport (F.stepBump p p) := by
  have hcont : Continuous fun x : (Fin d → ℂ) × (Fin r → ℂ) => Fin.append x.1 x.2 := by
    refine continuous_pi fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using (continuous_apply i).comp' continuous_fst
    · simpa only [Fin.append_right] using (continuous_apply i).comp' continuous_snd
  refine HasCompactSupport.intro (((X.bump_compact p.1).isCompact.prod
    (isCompact_closedBall (0 : Fin r → ℂ) ((r : ℝ) + 2))).image hcont) fun w hw => ?_
  by_contra h
  refine hw ⟨(baseProj d r w, fibreProj d r w), ⟨?_, ?_⟩, append_baseProj_fibreProj w⟩
  · by_contra hb
    exact h (F.stepBump_eq_zero hb)
  · rw [stepBump, lineCoeff_self] at h
    have hs := le_share (right_ne_zero_of_mul h)
    rw [share, pivotCoeff_pivot, norm_one, one_pow, le_div_iff₀ (sum_normSq_pos
      fun h0 => one_ne_zero ((pivotCoeff_pivot p.2 w).symm.trans (congrFun h0 p.2))),
      inv_mul_le_iff₀ (by positivity), mul_one] at hs
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    have h1 : ‖fibreProj d r w i‖ ^ 2 ≤ ∑ k, ‖pivotCoeff p.2 w k‖ ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => sq_nonneg
        ‖pivotCoeff p.2 w k‖) (Finset.mem_univ (p.2.succAbove i)))
      simp only [pivotCoeff, Fin.insertNth_apply_succAbove]
    nlinarith [norm_nonneg (fibreProj d r w i),
      sq_nonneg (‖fibreProj d r w i‖ - 1), Nat.cast_nonneg (α := ℝ) r]

end ProjectiveFrame

end HodgeRiemann.ChartAtlas
