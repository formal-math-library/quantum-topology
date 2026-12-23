import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Functional calculus of an operator between `0` and `2`

The bounded operator approach to modular theory replaces the modular operator by a self-adjoint
operator `R` with `0 ≤ R ≤ 2` such that `R` and `2 - R` are injective. This file sets up the
continuous functional calculus of such an operator for functions of a real variable on the
interval `[0, 2]`, and shows that operators cut off away from the two end points converge
strongly to the identity.

## Main results

* `TomitaTakesaki.fc`: the operator `f(R)` of a function `f : ℝ → ℂ`.
* `TomitaTakesaki.IsGapOperator.denseRange_of_injective`: a real function whose operator is
  injective gives an operator with dense range.
* `TomitaTakesaki.IsGapOperator.tendsto_cutoff`: the cut-offs tend strongly to the identity.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator `f(R)` of a complex function of a real variable. -/
noncomputable def fc (R : H →L[ℂ] H) (f : ℝ → ℂ) : H →L[ℂ] H :=
  cfc (fun z : ℂ => f z.re) R

/-- A gap operator is a bounded operator `R` with `0 ≤ R ≤ 2` such that neither `R` nor `2 - R`
kills a nonzero vector. -/
structure IsGapOperator (R : H →L[ℂ] H) : Prop where
  nonneg : 0 ≤ R
  le_two : R ≤ algebraMap ℝ (H →L[ℂ] H) 2
  eq_zero_of_apply : ∀ v, R v = 0 → v = 0
  eq_zero_of_apply_eq_smul : ∀ v, R v = (2 : ℂ) • v → v = 0

namespace IsGapOperator

variable {R : H →L[ℂ] H} (hR : IsGapOperator R)
include hR

/-- A gap operator is self-adjoint. -/
theorem isSelfAdjoint : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg hR.nonneg

/-- A gap operator is normal. -/
theorem isStarNormal : IsStarNormal R := hR.isSelfAdjoint.isStarNormal

/-- The spectrum of a gap operator is real. -/
theorem ofReal_re_of_mem_spectrum {z : ℂ} (hz : z ∈ spectrum ℂ R) : (z.re : ℂ) = z :=
  (hR.isSelfAdjoint.mem_spectrum_eq_re hz).symm

/-- The spectrum of a gap operator lies in `[0, 2]`. -/
theorem re_mem_Icc {z : ℂ} (hz : z ∈ spectrum ℂ R) : z.re ∈ Set.Icc (0 : ℝ) 2 := by
  have h : z.re ∈ spectrum ℝ R := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    show ((z.re : ℝ) : ℂ) ∈ spectrum ℂ R
    rwa [hR.ofReal_re_of_mem_spectrum hz]
  exact ⟨spectrum_nonneg_of_nonneg hR.nonneg h,
    (le_algebraMap_iff_spectrum_le hR.isSelfAdjoint).1 hR.le_two _ h⟩

/-- The real part carries the spectrum into `[0, 2]`. -/
theorem mapsTo_re : Set.MapsTo Complex.re (spectrum ℂ R) (Set.Icc 0 2) :=
  fun _ hz => hR.re_mem_Icc hz

/-- A function continuous on `[0, 2]` gives one continuous on the spectrum. -/
theorem continuousOn_comp_re {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 2)) :
    ContinuousOn (fun z : ℂ => f z.re) (spectrum ℂ R) :=
  hf.comp Complex.continuous_re.continuousOn hR.mapsTo_re

/-- The operator `f(R)` only depends on the values of `f` on `[0, 2]`. -/
theorem fc_congr {f g : ℝ → ℂ} (h : Set.EqOn f g (Set.Icc 0 2)) : fc R f = fc R g :=
  cfc_congr fun _ hz => h (hR.re_mem_Icc hz)

/-- The identity function gives `R`. -/
theorem fc_id : fc R (fun r => (r : ℂ)) = R := by
  have := hR.isStarNormal
  rw [fc, cfc_congr (g := fun z => z) fun z hz => hR.ofReal_re_of_mem_spectrum hz, cfc_id' ℂ R]

/-- A constant function gives a scalar. -/
theorem fc_const (c : ℂ) : fc R (fun _ => c) = c • 1 := by
  have := hR.isStarNormal
  rw [fc, cfc_const c R, Algebra.algebraMap_eq_smul_one]

/-- The calculus is additive. -/
theorem fc_add {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 2))
    (hg : ContinuousOn g (Set.Icc 0 2)) : fc R (fun r => f r + g r) = fc R f + fc R g :=
  cfc_add R _ _ (hR.continuousOn_comp_re hf) (hR.continuousOn_comp_re hg)

/-- The calculus respects differences. -/
theorem fc_sub {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 2))
    (hg : ContinuousOn g (Set.Icc 0 2)) : fc R (fun r => f r - g r) = fc R f - fc R g :=
  cfc_sub _ _ R (hR.continuousOn_comp_re hf) (hR.continuousOn_comp_re hg)

/-- The calculus respects scalar multiples. -/
theorem fc_smul (c : ℂ) {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 2)) :
    fc R (fun r => c * f r) = c • fc R f :=
  cfc_smul c _ R (hR.continuousOn_comp_re hf)

/-- The calculus is multiplicative. -/
theorem fc_mul {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 2))
    (hg : ContinuousOn g (Set.Icc 0 2)) : fc R (fun r => f r * g r) = fc R f * fc R g :=
  cfc_mul _ _ R (hR.continuousOn_comp_re hf) (hR.continuousOn_comp_re hg)

/-- A product, evaluated at a vector. -/
theorem fc_mul_apply {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 2))
    (hg : ContinuousOn g (Set.Icc 0 2)) (v : H) :
    fc R (fun r => f r * g r) v = fc R f (fc R g v) := by
  rw [hR.fc_mul hf hg, mul_apply_eq_comp]

omit hR in
/-- Conjugating the function takes the adjoint. -/
theorem fc_star (f : ℝ → ℂ) : fc R (fun r => star (f r)) = star (fc R f) :=
  cfc_star _ _

/-- A bound of the function on `[0, 2]` bounds the operator. -/
theorem norm_fc_le {f : ℝ → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ r ∈ Set.Icc (0 : ℝ) 2, ‖f r‖ ≤ c) :
    ‖fc R f‖ ≤ c :=
  norm_cfc_le hc fun _ hz => h _ (hR.re_mem_Icc hz)

/-- A nonnegative function gives a positive operator. -/
theorem fc_nonneg {f : ℝ → ℂ} (h : ∀ r ∈ Set.Icc (0 : ℝ) 2, 0 ≤ f r) : 0 ≤ fc R f :=
  cfc_nonneg fun _ hz => h _ (hR.re_mem_Icc hz)

omit hR in
/-- A real function gives a symmetric operator. -/
theorem inner_fc_left {f : ℝ → ℂ} (hf : ∀ r, star (f r) = f r) (u v : H) :
    ⟪fc R f u, v⟫_ℂ = ⟪u, fc R f v⟫_ℂ := by
  have h : star (fc R f) = fc R f := by
    rw [← fc_star]; exact congrArg (fc R) (funext hf)
  conv_lhs => rw [← h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit hR in
/-- Passing `f(R)` across an inner product conjugates the function. -/
theorem inner_fc_right (f : ℝ → ℂ) (u v : H) :
    ⟪u, fc R f v⟫_ℂ = ⟪fc R (fun r => star (f r)) u, v⟫_ℂ := by
  rw [fc_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit hR in
/-- Two operators of the calculus commute. -/
theorem fc_comm (f g : ℝ → ℂ) (v : H) : fc R f (fc R g v) = fc R g (fc R f v) := by
  have h := cfc_commute_cfc (fun z : ℂ => f z.re) (fun z : ℂ => g z.re) R
  exact congrArg (fun A : H →L[ℂ] H => A v) h.eq

/-- The product `r (2 - r)` gives the operator `R (2 - R)`. -/
theorem fc_gap (v : H) :
    fc R (fun r => (r : ℂ) * (2 - r)) v = R ((2 : ℂ) • v - R v) := by
  rw [hR.fc_mul_apply (by fun_prop) (by fun_prop), hR.fc_id,
    hR.fc_sub (by fun_prop) (by fun_prop), hR.fc_id, hR.fc_const]
  simp

/-- The operator `R (2 - R)` is injective. -/
theorem eq_zero_of_fc_gap {v : H} (h : fc R (fun r => (r : ℂ) * (2 - r)) v = 0) : v = 0 := by
  rw [hR.fc_gap] at h
  exact hR.eq_zero_of_apply_eq_smul v (sub_eq_zero.1 (hR.eq_zero_of_apply _ h)).symm

omit hR in
/-- A real function whose operator is injective gives an operator with dense range. -/
theorem denseRange_of_injective {f : ℝ → ℂ} (hf : ∀ r, star (f r) = f r)
    (h : ∀ v, fc R f v = 0 → v = 0) : DenseRange (fc R f) := by
  have key : (fc R f).range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    refine h v (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
    rw [inner_fc_left hf]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) hv
  rw [DenseRange, dense_iff_closure_eq]
  have := congrArg (fun S : Submodule ℂ H => (S : Set H)) key
  simpa [Submodule.topologicalClosure_coe, LinearMap.coe_range] using this

/-- The operator `R (2 - R)` has dense range. -/
theorem denseRange_fc_gap : DenseRange (fc R fun r => (r : ℂ) * (2 - r)) :=
  denseRange_of_injective (fun r => by simp) fun _ h => hR.eq_zero_of_fc_gap h

end IsGapOperator

/-- The cut-off function: `1` where `r (2 - r)` is large, `0` near the end points. -/
noncomputable def cutoff (n : ℕ) (r : ℝ) : ℝ :=
  max 0 (min 1 ((n + 1) * (r * (2 - r)) - 1))

/-- The cut-off is continuous. -/
@[fun_prop]
theorem continuous_cutoff (n : ℕ) : Continuous (cutoff n) := by unfold cutoff; fun_prop

/-- The cut-off is nonnegative. -/
theorem cutoff_nonneg (n : ℕ) (r : ℝ) : 0 ≤ cutoff n r := le_max_left _ _

/-- The cut-off is at most one. -/
theorem cutoff_le_one (n : ℕ) (r : ℝ) : cutoff n r ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- The cut-off vanishes where `r (2 - r)` is at most `1 / (n + 1)`. -/
theorem cutoff_eq_zero {n : ℕ} {r : ℝ} (h : (n + 1) * (r * (2 - r)) ≤ 1) : cutoff n r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The cut-off differs from one only where `r (2 - r)` is at most `2 / (n + 1)`. -/
theorem one_sub_cutoff_mul_le (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 2) :
    (1 - cutoff n r) * (r * (2 - r)) ≤ 2 / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hg : 0 ≤ r * (2 - r) := mul_nonneg hr.1 (by linarith [hr.2])
  by_cases h : (n + 1) * (r * (2 - r)) ≤ 2
  · refine le_trans ?_ ((le_div_iff₀' hn).2 h)
    nlinarith [cutoff_nonneg n r]
  · have : cutoff n r = 1 := by
      rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [this, sub_self, zero_mul]; positivity

namespace IsGapOperator

variable {R : H →L[ℂ] H} (hR : IsGapOperator R)
include hR

/-- The cut-off operators are contractions. -/
theorem norm_fc_cutoff_le (n : ℕ) : ‖fc R fun r => (cutoff n r : ℂ)‖ ≤ 1 :=
  hR.norm_fc_le zero_le_one fun r _ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg n r)]; exact cutoff_le_one n r

/-- The cut-off operators tend strongly to the identity. -/
theorem tendsto_cutoff (v : H) :
    Tendsto (fun n => fc R (fun r => (cutoff n r : ℂ)) v) atTop (𝓝 v) := by
  set C : ℕ → H →L[ℂ] H := fun n => fc R fun r => (cutoff n r : ℂ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, hw⟩ := Metric.denseRange_iff.1 hR.denseRange_fc_gap v (ε / 4) (by linarith)
  have hb : ∀ n : ℕ, ‖C n (fc R (fun r => (r : ℂ) * (2 - r)) w) -
      fc R (fun r => (r : ℂ) * (2 - r)) w‖ ≤ 2 / (n + 1) * ‖w‖ := by
    intro n
    rw [← hR.fc_mul_apply (by fun_prop) (by fun_prop), ← sub_apply,
      ← hR.fc_sub (by fun_prop) (by fun_prop)]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hR.norm_fc_le (by positivity) fun r hr => ?_) (norm_nonneg w))
    have e : (cutoff n r : ℂ) * ((r : ℂ) * (2 - r)) - (r : ℂ) * (2 - r) =
        ((-((1 - cutoff n r) * (r * (2 - r))) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, norm_neg, Real.norm_of_nonneg (mul_nonneg
      (sub_nonneg.2 (cutoff_le_one n r)) (mul_nonneg hr.1 (by linarith [hr.2])))]
    exact one_sub_cutoff_mul_le n hr
  have hlim : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1) * ‖w‖) atTop (𝓝 0) := by
    have h2 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).mul_const ‖w‖
    simpa [mul_one_div, div_eq_mul_inv] using h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith)))
  refine ⟨N, fun n hn => ?_⟩
  set x := fc R (fun r => (r : ℂ) * (2 - r)) w
  have h1 : ‖C n (v - x)‖ ≤ ε / 4 := by
    refine ((C n).le_of_opNorm_le (hR.norm_fc_cutoff_le n) _).trans ?_
    rw [one_mul, ← dist_eq_norm]; exact hw.le
  have h2 : ‖C n x - x‖ < ε / 2 := (hb n).trans_lt (hN n hn)
  have h3 : ‖x - v‖ < ε / 4 := by rw [← dist_eq_norm, dist_comm]; exact hw
  rw [dist_eq_norm]
  calc ‖C n v - v‖ = ‖C n (v - x) + (C n x - x) + (x - v)‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖C n (v - x)‖ + ‖C n x - x‖ + ‖x - v‖ := norm_add₃_le
    _ < ε := by linarith

end IsGapOperator

end TomitaTakesaki
