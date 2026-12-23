/-
The combinations of curvature quantities used in the Bernstein estimates, at a spatial maximum.
-/
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bernstein combinations at a maximum

* `Riemannian.Coord.sq_gradInner_le`: Cauchy–Schwarz for the inner product of differentials.
* `Riemannian.Coord.combination_rate_le`: where the Laplacian of `f + N (r + K) h - A r ^ p` is
  nonpositive, as at a local maximum, the rate of change of this combination is bounded by the same combination of the heat operators of
  `f`, `h` and `r`, corrected by the gradient terms of the product and of the power.
-/

open scoped ContDiff Topology
open Set Filter

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {f h r : Space n → ℝ}

/-- Cauchy–Schwarz for the inner product of differentials. -/
theorem sq_gradInner_le (hg : IsMetricOn g U) (hy : y ∈ U) (f h : Space n → ℝ) :
    gradInner g f h y ^ 2 ≤ gradInner g f f y * gradInner g h h y := by
  have hf := compSq_nonneg hg hy (fun a : Fin 1 → Fin n => pd (a 0) f)
  have hh := compSq_nonneg hg hy (fun a : Fin 1 → Fin n => pd (a 0) h)
  have := abs_compInner_le hg hy (fun a : Fin 1 → Fin n => pd (a 0) f) fun a => pd (a 0) h
  rw [compSq, compInner_pd] at hf hh
  rw [compSq, compSq, compInner_pd, compInner_pd, compInner_pd] at this
  nlinarith [sq_abs (gradInner g f h y), abs_nonneg (gradInner g f h y), Real.sq_sqrt hf,
    Real.sq_sqrt hh, mul_nonneg (Real.sqrt_nonneg (gradInner g f f y))
      (Real.sqrt_nonneg (gradInner g h h y))]

/-- Where the Laplacian of `f + N (r + K) h - A r ^ p` is nonpositive, the rate of this combination is at most the
combination of the heat operators, with the gradient terms of the product and of the power. -/
theorem combination_rate_le (hg : IsMetricOn g U) (hy : y ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ContDiffOn ℝ ∞ h U) (hr : ContDiffOn ℝ ∞ r U) (hpos : 0 < r y) (N A K p : ℝ)
    (hlap : lap g (fun z => f z + N * ((r z + K) * h z) - A * r z ^ p) y ≤ 0) (f' h' r' : ℝ) :
    f' + N * (r' * h y + (r y + K) * h') - A * (p * r y ^ (p - 1) * r') ≤
      (f' - lap g f y) + N * ((r y + K) * (h' - lap g h y) + h y * (r' - lap g r y)
          - 2 * gradInner g r h y)
        - A * (p * r y ^ (p - 1) * (r' - lap g r y)
          - p * (p - 1) * r y ^ (p - 2) * gradInner g r r y) := by
  set V := U ∩ r ⁻¹' Ioi 0 with hV
  have hVo : IsOpen V := hr.continuousOn.isOpen_inter_preimage hg.isOpen isOpen_Ioi
  have hgV : IsMetricOn g V :=
    ⟨hVo, hg.contDiffOn.mono inter_subset_left, hg.symm, fun z hz => hg.pos z hz.1⟩
  have hyV : y ∈ V := ⟨hy, hpos⟩
  replace hf := hf.mono (inter_subset_left : V ⊆ U)
  replace hh := hh.mono (inter_subset_left : V ⊆ U)
  replace hr := hr.mono (inter_subset_left : V ⊆ U)
  set rK : Space n → ℝ := r + fun _ => K with hrK
  set P : Space n → ℝ := (fun s : ℝ => s ^ p) ∘ r with hP
  have hrKs : ContDiffOn ℝ ∞ rK V := hr.add contDiffOn_const
  have hPs : ContDiffOn ℝ ∞ P V := hr.rpow_const_of_ne fun z hz => (show 0 < r z from hz.2).ne'
  have hmul : ContDiffOn ℝ ∞ (rK * h) V := hrKs.mul hh
  have hsm : ContDiffOn ℝ ∞ (N • (rK * h)) V := hmul.const_smul N
  have h1 : ContDiffOn ℝ ∞ (f + N • (rK * h)) V := hf.add hsm
  have h2 : ContDiffOn ℝ ∞ (A • P) V := hPs.const_smul A
  have hle : lap g (f + N • (rK * h) - A • P) y ≤ 0 := by
    have e : (f + N • (rK * h) - A • P) =
        fun z => f z + N * ((r z + K) * h z) - A * r z ^ p := by
      funext z
      simp [rK, P]
    rwa [e]
  have hdr := differentiableAt_of_contDiffOn hVo hr hyV
  have e3 : gradInner g rK h y = gradInner g r h y := by
    rw [gradInner_comm hgV, gradInner_add_right hdr (differentiableAt_const K),
      gradInner_const_right, add_zero, gradInner_comm hgV]
  have e4 : lap g rK y = lap g r y := by
    rw [hrK, lap_add hVo hr contDiffOn_const hyV, lap_const, add_zero]
  have e5 : lap g P y = p * r y ^ (p - 1) * lap g r y +
      p * ((p - 1) * r y ^ (p - 2)) * gradInner g r r y := by
    refine lap_comp (φ' := fun s => p * s ^ (p - 1)) hVo hr hyV ?_ ?_
    · filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
      exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs))
    · have := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hpos.ne')).const_mul p
      rwa [show p - 1 - 1 = p - 2 by ring] at this
  rw [lap_sub hVo h1 h2 hyV, lap_add hVo hf hsm hyV,
    lap_const_smul hVo hmul hyV, lap_const_smul hVo hPs hyV, lap_mul hgV hrKs hh hyV, e3, e4,
    e5, show rK y = r y + K from rfl] at hle
  linarith

end Coord

end Riemannian
